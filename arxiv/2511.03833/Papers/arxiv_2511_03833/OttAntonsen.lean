module

/-
Source paper attribution (adapted work):
- Title: "The Mean-Field Ott-Antonsen Manifold is an Unstable Manifold in the Continuum Limit"
- Authors / Creators: Christian Kuehn, Giacomo Landi
- Source: arXiv:2511.03833v1 (https://arxiv.org/abs/2511.03833)
- Copyright: Copyright © 2025 Christian Kuehn, Giacomo Landi (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  preprint; any statement discrepancies are documented in `README.md#formalization-notes`.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensors.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Ott–Antonsen Manifold, Circular Distribution, and Closed-Form Inverse

Formalizes the Ott–Antonsen Poisson-kernel density family, its normalized Fourier series and
homogeneous Kuramoto PDE evolution, the circular cumulative distribution $F_{\alpha,\beta}$ and its
partial derivatives and log-sine series, its global inverse $F_{\alpha,\beta}^{-1}$ and closed-form
tangent/arctangent representation, the continuum-limit Kuramoto integral identity on
$F_{\alpha,\beta}^{-1}$, and the shifted parameter-curve time-derivative formula. All declarations
live in `namespace Papers.«arxiv-2511.03833»`.

## Main declarations

- `ottAntonsenDenom`, `ottAntonsenDensity`, `ottAntonsenManifold`: Poisson-kernel denominator,
  normalized density $f_{\alpha,\beta}$, and manifold $\mathcal{M}_{OA}$.
- `hasSum_ottAntonsenDensity_fourier`, `ottAntonsenDensity_eq_fourier_tsum`,
  `ottAntonsenDensity_literal_series_ne`: normalized Fourier cosine series and counterexample to
  the unnormalized series at $(0, 1/2, 0)$.
- `integral_ottAntonsenDensity_mul_sin_sub`, `ottAntonsenBeta`,
  `ottAntonsenDensity_solves_homKuramotoMFL`, `tendstoUniformly_ottAntonsenDensity_atBot`:
  sinusoidal mean-field integral, radial trajectory $\beta(t)$, exact homogeneous Kuramoto PDE
  solution, and backward uniform limit.
- `ottAntonsenPhaseTerm`, `ottAntonsenCdf`, `hasDerivAt_ottAntonsenCdf_theta`,
  `hasDerivAt_ottAntonsenCdf_alpha`, `hasDerivAt_ottAntonsenCdf_beta`,
  `hasSum_ottAntonsenPhaseTerm`, `hasSum_ottAntonsenCdf_fourier`,
  `ottAntonsenCdf_literal_series_ne`: closed-form CCDF $F_{\alpha,\beta}$, partial derivatives,
  log-sine and Fourier series, and counterexample to the unnormalized series at $(0, 1/2, \pi/2)$.
- `ottAntonsenInvCdf`, `ottAntonsenAuxG`, `ottAntonsenJumpPoint`,
  `ottAntonsenPhaseTerm_half_angle`, `ottAntonsenInvCdf_closed_form`: global inverse
  $F_{\alpha,\beta}^{-1}$, half-angle identity, and piecewise closed-form formula.
- `integral_sin_ottAntonsenInvCdf_sub_shift`, `integral_sin_ottAntonsenInvCdf_sub`,
  `ottAntonsenInvCdf_sub_phaseTerm_eq`, `abs_ottAntonsenInvCdf_sub_phaseTerm_le`,
  `hasDerivAt_ottAntonsenInvCdf_shifted`: continuum-limit Kuramoto integral identity on
  $F_{\alpha,\beta}^{-1}$, phase-deviation bound, and shifted time-derivative formula.

## Source correspondence

Anchored to Christian Kuehn and Giacomo Landi, *"The Mean-Field Ott-Antonsen Manifold is an
Unstable Manifold in the Continuum Limit"*, `arXiv:2511.03833v1`:
- `\label{hom-MFL-Kura}` (`main_result.tex`, lines 144–161): `ottAntonsenDensity`,
  `ottAntonsenManifold`, `hasSum_ottAntonsenDensity_fourier`, `ottAntonsenBeta`,
  `ottAntonsenDensity_solves_homKuramotoMFL`, `tendstoUniformly_ottAntonsenDensity_atBot`.
- Closed-form CCDF (`main_result.tex`, lines 176–184, 331–333): `ottAntonsenPhaseTerm`,
  `ottAntonsenCdf`, `hasDerivAt_ottAntonsenCdf_theta`, `hasDerivAt_ottAntonsenCdf_alpha`,
  `hasDerivAt_ottAntonsenCdf_beta`, `hasSum_ottAntonsenPhaseTerm`,
  `hasSum_ottAntonsenCdf_fourier`.
- Closed-form inverse (`main_result.tex`, lines 185–192; `appendix.tex`, lines 1–34):
  `ottAntonsenInvCdf`, `ottAntonsenAuxG`, `ottAntonsenJumpPoint`,
  `ottAntonsenPhaseTerm_half_angle`, `ottAntonsenInvCdf_closed_form`.
- `\label{lemma}` (`main_result.tex`, lines 195–222) and shifted derivative (lines 323–342):
  `integral_sin_ottAntonsenInvCdf_sub_shift`, `integral_sin_ottAntonsenInvCdf_sub`,
  `ottAntonsenInvCdf_sub_phaseTerm_eq`, `hasDerivAt_ottAntonsenInvCdf_shifted`.
-/

public section

namespace Papers.arxiv_2511_03833

open Filter MeasureTheory
open scoped Topology

/-! ### Ott–Antonsen Poisson-kernel density and Fourier expansion -/

private lemma abs_mul_cos_le (β x : ℝ) : |β * Real.cos x| ≤ |β| :=
  (abs_mul β _).trans_le (mul_le_of_le_one_right (abs_nonneg β) (Real.abs_cos_le_one x))

/-- The Poisson-kernel denominator $1 - 2\beta\cos(\alpha + \theta) + \beta^2$. -/
noncomputable def ottAntonsenDenom (α β θ : ℝ) : ℝ := 1 - 2 * β * Real.cos (α + θ) + β ^ 2

/-- Explicit formula for `ottAntonsenDenom`. -/
theorem ottAntonsenDenom_def (α β θ : ℝ) :
    ottAntonsenDenom α β θ = 1 - 2 * β * Real.cos (α + θ) + β ^ 2 := by rfl

@[simp, grind =] theorem ottAntonsenDenom_zero_beta (α θ : ℝ) : ottAntonsenDenom α 0 θ = 1 := by
  simp [ottAntonsenDenom]

/-- Lower quadratic bound $(1 - |\beta|)^2 \le 1 - 2\beta\cos(\alpha + \theta) + \beta^2$. -/
theorem one_sub_abs_sq_le_ottAntonsenDenom (α β θ : ℝ) :
    (1 - |β|) ^ 2 ≤ ottAntonsenDenom α β θ := by
  linarith [ottAntonsenDenom_def α β θ, sq_abs β,
    (le_abs_self (β * Real.cos (α + θ))).trans (abs_mul_cos_le β (α + θ))]

/-- Upper quadratic bound $1 - 2\beta\cos(\alpha + \theta) + \beta^2 \le (1 + |\beta|)^2$. -/
theorem ottAntonsenDenom_le_one_add_abs_sq (α β θ : ℝ) :
    ottAntonsenDenom α β θ ≤ (1 + |β|) ^ 2 := by
  linarith [ottAntonsenDenom_def α β θ, sq_abs β,
    neg_abs_le (β * Real.cos (α + θ)), abs_mul_cos_le β (α + θ)]

/-- For $|\beta| < 1$, the Ott–Antonsen denominator is strictly positive everywhere. -/
theorem ottAntonsenDenom_pos {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) : 0 < ottAntonsenDenom α β θ :=
  (sq_pos_of_pos (sub_pos.mpr hβ)).trans_le (one_sub_abs_sq_le_ottAntonsenDenom α β θ)

/-- For $\beta \in [0, 1)$, the Ott–Antonsen denominator is strictly positive everywhere. -/
theorem ottAntonsenDenom_pos_of_mem_Ico {β : ℝ} (hβ : β ∈ Set.Ico 0 1) (α θ : ℝ) :
    0 < ottAntonsenDenom α β θ :=
  ottAntonsenDenom_pos (by rw [abs_of_nonneg hβ.1]; exact hβ.2) α θ

/-- The Ott–Antonsen denominator is $2\pi$-periodic in $\theta$. -/
theorem ottAntonsenDenom_periodic_theta (α β : ℝ) :
    Function.Periodic (ottAntonsenDenom α β) (2 * Real.pi) := fun θ ↦ by
  simp only [ottAntonsenDenom, ← add_assoc, Real.cos_add_two_pi]

/-- The Ott–Antonsen denominator is $2\pi$-periodic in $\alpha$. -/
theorem ottAntonsenDenom_periodic_alpha (β θ : ℝ) :
    Function.Periodic (fun α ↦ ottAntonsenDenom α β θ) (2 * Real.pi) := fun α ↦ by
  simp only [ottAntonsenDenom, show α + 2 * Real.pi + θ = α + θ + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- The normalized Ott–Antonsen Poisson-kernel probability density
$f_{\alpha,\beta}(\theta) = (2\pi)^{-1}(1 - \beta^2) /
(1 - 2\beta\cos(\alpha+\theta) + \beta^2)$. -/
noncomputable def ottAntonsenDensity (α β θ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ((1 - β ^ 2) / ottAntonsenDenom α β θ)

/-- Explicit formula for `ottAntonsenDensity`. -/
theorem ottAntonsenDensity_def (α β θ : ℝ) :
    ottAntonsenDensity α β θ = (2 * Real.pi)⁻¹ * ((1 - β ^ 2) / ottAntonsenDenom α β θ) := by rfl

@[simp, grind =] theorem ottAntonsenDensity_zero_beta (α θ : ℝ) :
    ottAntonsenDensity α 0 θ = (2 * Real.pi)⁻¹ := by simp [ottAntonsenDensity]

/-- For $|\beta| < 1$, the Ott–Antonsen density $f_{\alpha,\beta}(\theta)$ is strictly positive. -/
theorem ottAntonsenDensity_pos {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) : 0 < ottAntonsenDensity α β θ := by
  rw [ottAntonsenDensity_def]
  have h1 : 0 < 1 - β ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β]
  exact mul_pos (inv_pos.mpr Real.two_pi_pos) (div_pos h1 (ottAntonsenDenom_pos hβ α θ))

/-- The Ott–Antonsen density is $2\pi$-periodic in $\theta$. -/
theorem ottAntonsenDensity_periodic_theta (α β : ℝ) :
    Function.Periodic (ottAntonsenDensity α β) (2 * Real.pi) := fun θ ↦ by
  simp only [ottAntonsenDensity, ottAntonsenDenom_periodic_theta α β θ]

/-- The Ott–Antonsen density is $2\pi$-periodic in $\alpha$. -/
theorem ottAntonsenDensity_periodic_alpha (β θ : ℝ) :
    Function.Periodic (fun α ↦ ottAntonsenDensity α β θ) (2 * Real.pi) := fun α ↦ by
  simp only [ottAntonsenDensity, ottAntonsenDenom_periodic_alpha β θ α]

/-- Continuity of `ottAntonsenDensity α β` for $|\beta| < 1$. -/
theorem continuous_ottAntonsenDensity {β : ℝ} (hβ : |β| < 1) (α : ℝ) :
    Continuous (ottAntonsenDensity α β) := by
  have hden : Continuous (ottAntonsenDenom α β) := by
    rw [show ottAntonsenDenom α β = fun θ ↦ 1 - 2 * β * Real.cos (α + θ) + β ^ 2 by
      funext θ; exact ottAntonsenDenom_def α β θ]
    fun_prop
  rw [show ottAntonsenDensity α β =
      fun θ ↦ (2 * Real.pi)⁻¹ * ((1 - β ^ 2) / ottAntonsenDenom α β θ) by
    funext θ; exact ottAntonsenDensity_def α β θ]
  exact continuous_const.mul
    (continuous_const.div hden fun θ ↦ (ottAntonsenDenom_pos hβ α θ).ne')

/-- The mean-field Ott–Antonsen manifold
$\mathcal{M}_{OA} = \{f_{\alpha,\beta} \mid \beta \in [0, 1),\, \alpha \in [-\pi, \pi]\}$. -/
def ottAntonsenManifold : Set (ℝ → ℝ) :=
  {f | ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α ∈ Set.Icc (-Real.pi) Real.pi, f = ottAntonsenDensity α β}

/-- Explicit characterization of `ottAntonsenManifold`. -/
theorem ottAntonsenManifold_def :
    ottAntonsenManifold =
      {f | ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α ∈ Set.Icc (-Real.pi) Real.pi,
        f = ottAntonsenDensity α β} := by rfl

@[simp, grind =] theorem mem_ottAntonsenManifold_iff {f : ℝ → ℝ} : f ∈ ottAntonsenManifold ↔
    ∃ β ∈ Set.Ico (0 : ℝ) 1, ∃ α ∈ Set.Icc (-Real.pi) Real.pi, f = ottAntonsenDensity α β := by rfl

/-- The incoherent uniform density $(2\pi)^{-1}$ lies in `ottAntonsenManifold`. -/
theorem incoherent_mem_ottAntonsenManifold :
    (fun _ : ℝ ↦ (2 * Real.pi)⁻¹) ∈ ottAntonsenManifold :=
  ⟨0, ⟨le_rfl, zero_lt_one⟩, 0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, by ext; simp⟩

/-- Normalized Fourier cosine series of the Ott–Antonsen density for $|\beta| < 1$. -/
theorem hasSum_ottAntonsenDensity_fourier {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    HasSum (fun n : ℕ ↦ Real.pi⁻¹ * β ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * (θ + α)))
      (ottAntonsenDensity α β θ - (2 * Real.pi)⁻¹) := by
  let φ : ℝ := θ + α
  let z : ℂ := (β : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by simpa [z, Complex.norm_exp_ofReal_mul_I] using hβ
  have hz_ne : 1 - z ≠ 0 := fun h0 ↦ hz_norm.ne (by simp [(sub_eq_zero.mp h0).symm])
  have hgeom : HasSum (fun n : ℕ ↦ 2 * z ^ (n + 1)) (2 * z * (1 - z)⁻¹) := by
    simpa [pow_succ', mul_assoc] using (hasSum_geometric_of_norm_lt_one hz_norm).mul_left (2 * z)
  have hre := (Complex.reCLM.hasSum hgeom).mul_left (2 * Real.pi)⁻¹
  have hterm : ∀ n : ℕ, Real.pi⁻¹ * β ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * (θ + α)) =
      (2 * Real.pi)⁻¹ * (2 * z ^ (n + 1)).re := fun n ↦ by
    have hpow : z ^ (n + 1) = ((β ^ (n + 1) : ℝ) : ℂ) *
        Complex.exp (((((n + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I) := by
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
    have hre_pow : (2 * z ^ (n + 1)).re = 2 * (β ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * φ)) := by
      rw [hpow, ← mul_assoc]; norm_cast
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
    rw [hre_pow]; dsimp [φ]; have := Real.pi_pos.ne'; field_simp
  let w : ℂ := 2 * z * (1 - z)⁻¹
  have hw_eq : w * (1 - z) = 2 * z := by dsimp [w]; rw [mul_assoc, inv_mul_cancel₀ hz_ne, mul_one]
  have hz_re : z.re = β * Real.cos φ := by simp [z, Complex.exp_ofReal_mul_I_re]
  have hz_im : z.im = β * Real.sin φ := by simp [z, Complex.exp_ofReal_mul_I_im]
  have hsum_re : w.re = (1 - β ^ 2) / ottAntonsenDenom α β θ - 1 := by
    have hre_eq := congrArg Complex.re hw_eq; have him_eq := congrArg Complex.im hw_eq
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, hz_re, hz_im, zero_sub,
      zero_mul, add_zero] at hre_eq him_eq
    have hD_ne : ottAntonsenDenom α β θ ≠ 0 := (ottAntonsenDenom_pos hβ α θ).ne'
    have hD_eq : ottAntonsenDenom α β θ = 1 - 2 * β * Real.cos φ + β ^ 2 := by
      rw [ottAntonsenDenom_def]; dsimp [φ]; ring_nf
    have hlin : w.re * ottAntonsenDenom α β θ = (1 - β ^ 2) - ottAntonsenDenom α β θ := by
      rw [hD_eq]
      calc w.re * (1 - 2 * β * Real.cos φ + β ^ 2)
        _ = w.re * ((1 - β * Real.cos φ) ^ 2 + β ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) -
              β ^ 2 * Real.cos φ ^ 2) := by rw [Real.cos_sq_add_sin_sq]; ring
        _ = (w.re * (1 - β * Real.cos φ) - w.im * -(β * Real.sin φ)) * (1 - β * Real.cos φ) -
              (w.re * -(β * Real.sin φ) + w.im * (1 - β * Real.cos φ)) * (β * Real.sin φ) := by ring
        _ = 2 * (β * Real.cos φ) * (1 - β * Real.cos φ) -
              2 * (β * Real.sin φ) * (β * Real.sin φ) := by rw [hre_eq, sub_zero, him_eq]
        _ = 2 * β * Real.cos φ - 2 * β ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = (1 - β ^ 2) - (1 - 2 * β * Real.cos φ + β ^ 2) := by rw [Real.cos_sq_add_sin_sq]; ring
    field_simp; linarith
  have hgoal_eq : ottAntonsenDensity α β θ - (2 * Real.pi)⁻¹ =
      (2 * Real.pi)⁻¹ * Complex.reCLM (2 * z * (1 - z)⁻¹) := by
    rw [Complex.reCLM_apply]; change _ = (2 * Real.pi)⁻¹ * w.re
    rw [hsum_re, ottAntonsenDensity_def]; ring
  rw [hgoal_eq]; exact hre.congr_fun hterm

/-- Normalized `tsum` expansion of the Ott–Antonsen density for $|\beta| < 1$. -/
theorem ottAntonsenDensity_eq_fourier_tsum {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    ottAntonsenDensity α β θ = (2 * Real.pi)⁻¹ +
      Real.pi⁻¹ * ∑' n : ℕ, β ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * (θ + α)) := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hraw : HasSum (fun n : ℕ ↦ β ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * (θ + α)))
      (Real.pi * (ottAntonsenDensity α β θ - (2 * Real.pi)⁻¹)) := by
    convert (hasSum_ottAntonsenDensity_fourier hβ α θ).mul_left Real.pi using 1; ext n; field_simp
  rw [hraw.tsum_eq]; field_simp; ring

/-- At $\alpha = 0 \in [-\pi, \pi]$, $\beta = 1/2 \in [0, 1)$, and $\theta = 0$, neither the
unnormalized $n \ge 0$ series nor the unnormalized $n \ge 1$ series equals
`ottAntonsenDensity 0 (1 / 2) 0`. -/
theorem ottAntonsenDensity_literal_series_ne :
    (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi ∧ (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
    (2 * Real.pi)⁻¹ + ∑' n : ℕ, (1 / 2 : ℝ) ^ n * Real.cos ((n : ℝ) * ((0 : ℝ) + 0)) ≠
      ottAntonsenDensity 0 (1 / 2) 0 ∧
    (2 * Real.pi)⁻¹ +
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * ((0 : ℝ) + 0)) ≠
      ottAntonsenDensity 0 (1 / 2) 0 := by
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hval : ottAntonsenDensity 0 (1 / 2) 0 = 3 / (2 * Real.pi) := by
    rw [ottAntonsenDensity_def, ottAntonsenDenom_def, add_zero, Real.cos_zero]; field_simp; norm_num
  have hsum0 : ∑' n : ℕ, (1 / 2 : ℝ) ^ n * Real.cos ((n : ℝ) * ((0 : ℝ) + 0)) = 2 := by
    simp only [add_zero, mul_zero, Real.cos_zero, mul_one]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hsum1 : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
      Real.cos (((n + 1 : ℕ) : ℝ) * ((0 : ℝ) + 0)) = 1 := by
    simp only [add_zero, mul_zero, Real.cos_zero, mul_one, pow_succ', tsum_mul_left]
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  refine ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
    (rw [hval]; intro heq; have h1 := congrArg (2 * Real.pi * ·) heq)
  · rw [hsum0] at h1; have : 1 + 4 * Real.pi = 3 := by field_simp at h1; linarith
    linarith
  · rw [hsum1] at h1; have : 1 + 2 * Real.pi = 3 := by field_simp at h1; linarith
    linarith

private lemma integral_sin_nat_mul_add {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * φ + c) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  let F : ℝ → ℝ := fun φ ↦ -((m : ℝ)⁻¹ * Real.cos ((m : ℝ) * φ + c))
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt F (Real.sin ((m : ℝ) * φ + c)) φ := by
    intro φ _
    have h1 : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * x + c) (m : ℝ) φ :=
      (((hasDerivAt_id φ).const_mul (m : ℝ)).add_const c).congr_deriv (by ring)
    exact ((h1.cos.const_mul (m : ℝ)⁻¹).fun_neg).congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun φ : ℝ ↦ Real.sin ((m : ℝ) * φ + c)).intervalIntegrable _ _)]
  have hper : Real.cos ((m : ℝ) * (2 * Real.pi) + c) = Real.cos c := by
    rw [show (m : ℝ) * (2 * Real.pi) + c = c + m * (2 * Real.pi) by ring]
    exact Real.cos_periodic.nat_mul m c
  simp [F, hper]

private lemma integral_cos_mul_sin_harmonic (α θ : ℝ) (n : ℕ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.cos (((n + 1 : ℕ) : ℝ) * (φ + α)) * Real.sin (θ - φ) =
      if n = 0 then Real.pi * Real.sin (θ + α) else 0 := by
  have hprod : ∀ φ : ℝ, Real.cos (((n + 1 : ℕ) : ℝ) * (φ + α)) * Real.sin (θ - φ) =
      (1 / 2 : ℝ) * Real.sin ((n : ℝ) * φ + (((n + 1 : ℕ) : ℝ) * α + θ)) -
        (1 / 2 : ℝ) * Real.sin (((n + 2 : ℕ) : ℝ) * φ + (((n + 1 : ℕ) : ℝ) * α - θ)) :=
    fun φ ↦ by
      have h1 := Real.sin_add (((n + 1 : ℕ) : ℝ) * (φ + α)) (θ - φ)
      have h2 := Real.sin_sub (((n + 1 : ℕ) : ℝ) * (φ + α)) (θ - φ)
      rw [show ((n + 1 : ℕ) : ℝ) * (φ + α) + (θ - φ) =
          (n : ℝ) * φ + (((n + 1 : ℕ) : ℝ) * α + θ) by push_cast; ring] at h1
      rw [show ((n + 1 : ℕ) : ℝ) * (φ + α) - (θ - φ) =
          ((n + 2 : ℕ) : ℝ) * φ + (((n + 1 : ℕ) : ℝ) * α - θ) by push_cast; ring] at h2
      linarith
  simp_rw [hprod]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_nat_mul_add (Nat.succ_ne_zero _) _, mul_zero, sub_zero]
  split_ifs with hn
  · subst hn; simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [show α + θ = θ + α by ring]; ring
  · rw [integral_sin_nat_mul_add hn, mul_zero]

/-- Mean-field Kuramoto interaction integral of the Ott–Antonsen density: for $|\beta| < 1$ and all
$\alpha, \theta \in \mathbb{R}$, $\int_0^{2\pi} f_{\alpha,\beta}(\varphi)\sin(\theta - \varphi)
\,d\varphi = \beta\sin(\theta + \alpha)$. -/
theorem integral_ottAntonsenDensity_mul_sin_sub {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ottAntonsenDensity α β φ * Real.sin (θ - φ) =
      β * Real.sin (θ + α) := by
  let F : ℕ → ℝ → ℝ := fun n φ ↦
    Real.pi⁻¹ * β ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * (φ + α)) * Real.sin (θ - φ)
  let f : ℝ → ℝ := fun φ ↦ (ottAntonsenDensity α β φ - (2 * Real.pi)⁻¹) * Real.sin (θ - φ)
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), F n φ)
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ Real.pi⁻¹ * |β| ^ (n + 1))
      (fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable) ?_ ?_
      intervalIntegrable_const (ae_of_all _ fun φ _ ↦
        (hasSum_ottAntonsenDensity_fourier hβ α φ).mul_right (Real.sin (θ - φ)))
    · exact fun n ↦ ae_of_all _ fun φ _ ↦ by
        simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos), abs_pow]
        have hcs : |Real.cos (((n + 1 : ℕ) : ℝ) * (φ + α))| * |Real.sin (θ - φ)| ≤ 1 := by
          nlinarith [Real.abs_cos_le_one (((n + 1 : ℕ) : ℝ) * (φ + α)),
            Real.abs_sin_le_one (θ - φ), abs_nonneg (Real.sin (θ - φ))]
        exact ( by ring : _ = Real.pi⁻¹ * |β| ^ (n + 1) *
          (|Real.cos (((n + 1 : ℕ) : ℝ) * (φ + α))| * |Real.sin (θ - φ)|)).trans_le
          ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (mul_one _))
    · exact ae_of_all _ fun _ _ ↦ by
        simpa only [pow_succ', ← mul_assoc] using
          (summable_geometric_of_lt_one (abs_nonneg β) hβ).mul_left (Real.pi⁻¹ * |β|)
  have hterm : ∀ n : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi), F n φ =
      if n = 0 then β * Real.sin (θ + α) else 0 := fun n ↦ by
    rw [show F n = fun φ ↦ (Real.pi⁻¹ * β ^ (n + 1)) *
        (Real.cos (((n + 1 : ℕ) : ℝ) * (φ + α)) * Real.sin (θ - φ)) by ext φ; dsimp [F]; ring,
      intervalIntegral.integral_const_mul, integral_cos_mul_sin_harmonic]
    split_ifs with hn
    · subst hn; have := Real.pi_pos.ne'; field_simp; ring
    · simp
  have hint_f : ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ = β * Real.sin (θ + α) :=
    hsum_int.unique (by simpa [hterm] using hasSum_ite_eq (0 : ℕ) (β * Real.sin (θ + α)))
  have hint_zero : ∫ φ in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi)⁻¹ * Real.sin (θ - φ) = 0 := by
    have hsin : ∀ φ : ℝ, Real.sin (θ - φ) = -Real.sin (((1 : ℕ) : ℝ) * φ + (-θ)) := fun φ ↦ by
      rw [Nat.cast_one, one_mul, ← Real.sin_neg]; ring_nf
    simp_rw [hsin, mul_neg, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      integral_sin_nat_mul_add one_ne_zero (-θ), mul_zero, neg_zero]
  have hcont_d := continuous_ottAntonsenDensity hβ α
  rw [show (fun φ ↦ ottAntonsenDensity α β φ * Real.sin (θ - φ)) =
      fun φ ↦ f φ + (2 * Real.pi)⁻¹ * Real.sin (θ - φ) by ext φ; dsimp [f]; ring,
    intervalIntegral.integral_add ((by dsimp [f]; fun_prop : Continuous f).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), hint_f, hint_zero, add_zero]

/-! ### Radial Ott–Antonsen ODE trajectory and homogeneous Kuramoto PDE solution -/

/-- Radial evolution $\beta(t) = \beta_0 / \sqrt{\beta_0^2 + (1 - \beta_0^2)e^{-t}}$ solving
$\dot{\beta} = \frac{1}{2}\beta(1 - \beta^2)$ on the homogeneous Ott–Antonsen manifold. -/
noncomputable def ottAntonsenBeta (β₀ t : ℝ) : ℝ :=
  β₀ / Real.sqrt (β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-t))

/-- Explicit formula for `ottAntonsenBeta`. -/
theorem ottAntonsenBeta_def (β₀ t : ℝ) :
    ottAntonsenBeta β₀ t = β₀ / Real.sqrt (β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-t)) := by rfl

@[simp, grind =] theorem ottAntonsenBeta_zero_left (t : ℝ) : ottAntonsenBeta 0 t = 0 := by
  simp [ottAntonsenBeta]

@[simp, grind =] theorem ottAntonsenBeta_zero_time (β₀ : ℝ) : ottAntonsenBeta β₀ 0 = β₀ := by
  simp [ottAntonsenBeta]

private lemma ottAntonsenBeta_radicand_pos {β₀ : ℝ} (hβ₀ : |β₀| < 1) (t : ℝ) :
    0 < β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-t) := by
  have h1 : 0 < 1 - β₀ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg β₀]
  positivity

/-- For $\beta_0 \in [0, 1)$, the trajectory $\beta(t)$ stays in $[0, 1)$ for all $t$. -/
theorem ottAntonsenBeta_mem_Ico {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1) (t : ℝ) :
    ottAntonsenBeta β₀ t ∈ Set.Ico 0 1 := by
  have habs : |β₀| < 1 := by rw [abs_of_nonneg hβ₀.1]; exact hβ₀.2
  have hrad := ottAntonsenBeta_radicand_pos habs t
  refine ⟨div_nonneg hβ₀.1 (Real.sqrt_nonneg _), ?_⟩
  rw [ottAntonsenBeta_def, div_lt_one (Real.sqrt_pos.mpr hrad)]
  have h1 : 0 < 1 - β₀ ^ 2 := by nlinarith [hβ₀.1, hβ₀.2]
  simpa [Real.sqrt_sq hβ₀.1] using Real.sqrt_lt_sqrt (sq_nonneg β₀)
    (by linarith [mul_pos h1 (Real.exp_pos (-t))] : β₀ ^ 2 < β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-t))

/-- For $\beta_0 \in (0, 1)$, the trajectory $\beta(t)$ is strictly positive for all $t$. -/
theorem ottAntonsenBeta_pos {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ioo 0 1) (t : ℝ) :
    0 < ottAntonsenBeta β₀ t :=
  div_pos hβ₀.1 (Real.sqrt_pos.mpr
    (ottAntonsenBeta_radicand_pos (by rw [abs_of_pos hβ₀.1]; exact hβ₀.2) t))

/-- For $\beta_0 \in [0, 1)$, `ottAntonsenBeta β₀` solves
$\dot{\beta}(t) = \frac{1}{2}\beta(t)(1 - \beta(t)^2)$. -/
theorem hasDerivAt_ottAntonsenBeta {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1) (t : ℝ) :
    HasDerivAt (ottAntonsenBeta β₀)
      ((1 / 2) * ottAntonsenBeta β₀ t * (1 - ottAntonsenBeta β₀ t ^ 2)) t := by
  have habs : |β₀| < 1 := by rw [abs_of_nonneg hβ₀.1]; exact hβ₀.2
  let D : ℝ → ℝ := fun s ↦ β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-s)
  have hDpos : 0 < D t := ottAntonsenBeta_radicand_pos habs t
  have hD : HasDerivAt D ((1 - β₀ ^ 2) * (Real.exp (-t) * -1)) t :=
    (((hasDerivAt_id t).fun_neg.exp).const_mul (1 - β₀ ^ 2)).const_add (β₀ ^ 2)
  have hdiv : HasDerivAt (ottAntonsenBeta β₀)
      ((0 * Real.sqrt (D t) - β₀ * ((1 - β₀ ^ 2) * (Real.exp (-t) * -1) / (2 * Real.sqrt (D t)))) /
        Real.sqrt (D t) ^ 2) t :=
    (hasDerivAt_const t β₀).fun_div (hD.sqrt hDpos.ne') (Real.sqrt_pos.mpr hDpos).ne'
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hDpos.le
  have hsqrt_ne : Real.sqrt (D t) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  have hD_ne : D t ≠ 0 := hDpos.ne'
  change _ = (1 / 2) * (β₀ / Real.sqrt (D t)) * (1 - (β₀ / Real.sqrt (D t)) ^ 2)
  rw [div_pow, hsq]
  have hd_id : D t - β₀ ^ 2 = (1 - β₀ ^ 2) * Real.exp (-t) := by dsimp [D]; ring
  field_simp; linarith

/-- Backward-time convergence $\lim_{t \to -\infty} \beta(t) = 0$ for $\beta_0 \in [0, 1)$. -/
theorem tendsto_ottAntonsenBeta_atBot {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1) :
    Tendsto (ottAntonsenBeta β₀) atBot (nhds 0) := by
  have h1 : 0 < 1 - β₀ ^ 2 := by nlinarith [hβ₀.1, hβ₀.2]
  have hrad := tendsto_atTop_add_const_left _ (β₀ ^ 2)
    ((Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop).const_mul_atTop h1)
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hrad)

/-- Forward-time convergence $\lim_{t \to +\infty} \beta(t) = 1$ for $\beta_0 \in (0, 1)$. -/
theorem tendsto_ottAntonsenBeta_atTop {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ioo 0 1) :
    Tendsto (ottAntonsenBeta β₀) atTop (nhds 1) := by
  have hrad : Tendsto (fun t : ℝ ↦ β₀ ^ 2 + (1 - β₀ ^ 2) * Real.exp (-t))
      atTop (nhds (β₀ ^ 2)) := by
    simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (1 - β₀ ^ 2)).const_add (β₀ ^ 2)
  have hs := (Real.continuous_sqrt.continuousAt (x := β₀ ^ 2)).tendsto.comp hrad
  rw [Real.sqrt_sq hβ₀.1.le] at hs
  have hdiv := (tendsto_const_nhds (x := β₀)).div hs hβ₀.1.ne'
  rwa [div_self hβ₀.1.ne'] at hdiv

/-- For $\beta_0 \in [0, 1)$ and $\alpha_0 \in \mathbb{R}$, $f(\theta, t) =
f_{\alpha_0, \beta(t)}(\theta)$ solves the homogeneous Kuramoto mean-field PDE. -/
theorem ottAntonsenDensity_solves_homKuramotoMFL {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1)
    (α₀ t θ : ℝ) :
    HasDerivAt (fun s ↦ ottAntonsenDensity α₀ (ottAntonsenBeta β₀ s) θ)
      (deriv (fun ψ ↦ ottAntonsenDensity α₀ (ottAntonsenBeta β₀ t) ψ *
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ottAntonsenDensity α₀ (ottAntonsenBeta β₀ t) φ * Real.sin (ψ - φ)) θ) t := by
  let b : ℝ := ottAntonsenBeta β₀ t
  have hb_mem : b ∈ Set.Ico 0 1 := ottAntonsenBeta_mem_Ico hβ₀ t
  have hb : |b| < 1 := by rw [abs_of_nonneg hb_mem.1]; exact hb_mem.2
  let c : ℝ := Real.cos (α₀ + θ)
  let s0 : ℝ := Real.sin (α₀ + θ)
  let D : ℝ := ottAntonsenDenom α₀ b θ
  have hD_ne : D ≠ 0 := (ottAntonsenDenom_pos hb α₀ θ).ne'
  have hflux_eq : (fun ψ ↦ ottAntonsenDensity α₀ b ψ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ottAntonsenDensity α₀ b φ * Real.sin (ψ - φ)) =
      fun ψ ↦ (2 * Real.pi)⁻¹ * (1 - b ^ 2) * b *
        (Real.sin (α₀ + ψ) / ottAntonsenDenom α₀ b ψ) := by
    ext ψ; rw [integral_ottAntonsenDensity_mul_sin_sub hb α₀ ψ, ottAntonsenDensity_def,
      show Real.sin (ψ + α₀) = Real.sin (α₀ + ψ) by ring_nf]; ring
  have hderiv_rhs : HasDerivAt
      (fun ψ ↦ (2 * Real.pi)⁻¹ * (1 - b ^ 2) * b * (Real.sin (α₀ + ψ) / ottAntonsenDenom α₀ b ψ))
      ((2 * Real.pi)⁻¹ * (1 - b ^ 2) * b * (((1 + b ^ 2) * c - 2 * b) / D ^ 2)) θ := by
    have hsh : HasDerivAt (fun ψ : ℝ ↦ α₀ + ψ) 1 θ := (hasDerivAt_id θ).const_add α₀
    have hnum : HasDerivAt (fun ψ ↦ Real.sin (α₀ + ψ)) c θ := hsh.sin.congr_deriv (mul_one _)
    have hden : HasDerivAt (ottAntonsenDenom α₀ b) (2 * b * s0) θ :=
      ((((hsh.cos.congr_deriv (mul_one _)).const_mul (2 * b)).const_sub 1).add_const
        (b ^ 2)).congr_deriv (by ring)
    refine ((hnum.fun_div hden hD_ne).const_mul
      ((2 * Real.pi)⁻¹ * (1 - b ^ 2) * b)).congr_deriv ?_
    change _ * ((c * ottAntonsenDenom α₀ b θ - s0 * (2 * b * s0)) / D ^ 2) = _
    rw [ottAntonsenDenom_def]; congr 1; congr 1
    calc c * (1 - 2 * b * c + b ^ 2) - s0 * (2 * b * s0)
      _ = (1 + b ^ 2) * c - 2 * b * (c ^ 2 + s0 ^ 2) := by ring
      _ = (1 + b ^ 2) * c - 2 * b := by rw [Real.cos_sq_add_sin_sq]; ring
  change HasDerivAt _ (deriv (fun ψ ↦ ottAntonsenDensity α₀ b ψ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ottAntonsenDensity α₀ b φ * Real.sin (ψ - φ)) θ) t
  rw [hflux_eq, hderiv_rhs.deriv]
  have hd_b : HasDerivAt (fun u : ℝ ↦ ottAntonsenDensity α₀ u θ)
      ((2 * Real.pi)⁻¹ * (2 * ((1 + b ^ 2) * c - 2 * b) / D ^ 2)) b := by
    have hn1 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * b) b :=
      ((hasDerivAt_pow 2 b).const_sub 1).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun u : ℝ ↦ ottAntonsenDenom α₀ u θ) (-2 * c + 2 * b) b := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u * c) (-2 * c) b :=
        ((((hasDerivAt_id b).const_mul 2).mul_const c).const_sub 1).congr_deriv (by ring)
      exact (h1.fun_add (hasDerivAt_pow 2 b)).congr_deriv (by ring)
    refine ((hn1.fun_div hd1 hD_ne).const_mul (2 * Real.pi)⁻¹).congr_deriv ?_
    change _ * ((-2 * b * ottAntonsenDenom α₀ b θ - (1 - b ^ 2) * (-2 * c + 2 * b)) / D ^ 2) = _
    rw [ottAntonsenDenom_def]; congr 1; congr 1; ring
  refine (hd_b.comp t (hasDerivAt_ottAntonsenBeta hβ₀ t)).congr_deriv ?_
  change _ * ((1 / 2) * b * (1 - b ^ 2)) = _; ring

/-- Backward-time uniform convergence of $f_{\alpha_0, \beta(t)}$ to $(2\pi)^{-1}$. -/
theorem tendstoUniformly_ottAntonsenDensity_atBot {β₀ : ℝ} (hβ₀ : β₀ ∈ Set.Ico 0 1) (α₀ : ℝ) :
    TendstoUniformly (fun t θ ↦ ottAntonsenDensity α₀ (ottAntonsenBeta β₀ t) θ)
      (fun _ ↦ (2 * Real.pi)⁻¹) atBot := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  let g : ℝ → ℝ := fun b ↦ (2 * Real.pi)⁻¹ * (2 * |b| * (1 + |b|) / (1 - |b|) ^ 2)
  have hg_cont : ContinuousAt g 0 :=
    continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  have hlim : Tendsto (g ∘ ottAntonsenBeta β₀) atBot (nhds 0) := by
    rw [show (0 : ℝ) = g 0 by simp [g]]
    exact hg_cont.tendsto.comp (tendsto_ottAntonsenBeta_atBot hβ₀)
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with t ht θ
  let b : ℝ := ottAntonsenBeta β₀ t
  have hb_mem := ottAntonsenBeta_mem_Ico hβ₀ t
  have hb : |b| < 1 := by rw [abs_of_nonneg hb_mem.1]; exact hb_mem.2
  have hDpos := ottAntonsenDenom_pos hb α₀ θ
  rw [Real.dist_eq, abs_sub_comm, show ottAntonsenDensity α₀ b θ - (2 * Real.pi)⁻¹ =
      (2 * Real.pi)⁻¹ * (2 * b * (Real.cos (α₀ + θ) - b) / ottAntonsenDenom α₀ b θ) by
    rw [ottAntonsenDensity_def]; have := hDpos.ne'; have := ottAntonsenDenom_def α₀ b θ
    field_simp; linarith,
    abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos), abs_div, abs_of_pos hDpos, abs_mul, abs_mul,
    abs_of_pos two_pos]
  have hnum_le : |Real.cos (α₀ + θ) - b| ≤ 1 + |b| :=
    (abs_sub _ _).trans (add_le_add (Real.abs_cos_le_one _) le_rfl)
  refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)).trans_lt ht
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by positivity))
    hDpos.le).trans (div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos (sub_pos.mpr hb)) (one_sub_abs_sq_le_ottAntonsenDenom α₀ b θ))

/-! ### Closed-form circular cumulative distribution $F_{\alpha,\beta}$ and log-sine series -/

/-- Phase correction term $\arctan\bigl(\frac{\beta\sin\psi}{1 - \beta\cos\psi}\bigr)$. -/
noncomputable def ottAntonsenPhaseTerm (β ψ : ℝ) : ℝ :=
  Real.arctan (β * Real.sin ψ / (1 - β * Real.cos ψ))

/-- Explicit formula for `ottAntonsenPhaseTerm`. -/
theorem ottAntonsenPhaseTerm_def (β ψ : ℝ) :
    ottAntonsenPhaseTerm β ψ = Real.arctan (β * Real.sin ψ / (1 - β * Real.cos ψ)) := by rfl

@[simp, grind =] theorem ottAntonsenPhaseTerm_zero_left (ψ : ℝ) : ottAntonsenPhaseTerm 0 ψ = 0 := by
  simp [ottAntonsenPhaseTerm]

@[simp, grind =] theorem ottAntonsenPhaseTerm_zero_right (β : ℝ) :
    ottAntonsenPhaseTerm β 0 = 0 := by simp [ottAntonsenPhaseTerm]

@[simp, grind =] theorem ottAntonsenPhaseTerm_pi (β : ℝ) : ottAntonsenPhaseTerm β Real.pi = 0 := by
  simp [ottAntonsenPhaseTerm]

@[simp, grind =] theorem ottAntonsenPhaseTerm_two_pi (β : ℝ) :
    ottAntonsenPhaseTerm β (2 * Real.pi) = 0 := by simp [ottAntonsenPhaseTerm]

/-- Periodicity of `ottAntonsenPhaseTerm β` with period $2\pi$. -/
theorem ottAntonsenPhaseTerm_periodic (β : ℝ) :
    Function.Periodic (ottAntonsenPhaseTerm β) (2 * Real.pi) := fun ψ ↦ by
  simp [ottAntonsenPhaseTerm, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma one_sub_mul_cos_pos {β : ℝ} (hβ : |β| < 1) (ψ : ℝ) : 0 < 1 - β * Real.cos ψ := by
  linarith [(le_abs_self (β * Real.cos ψ)).trans (abs_mul_cos_le β ψ)]

/-- Uniform bound $|\mathrm{ottAntonsenPhaseTerm}(\beta, \psi)| \le
\arctan(|\beta| / (1 - |\beta|))$ for $|\beta| < 1$. -/
theorem abs_ottAntonsenPhaseTerm_le {β : ℝ} (hβ : |β| < 1) (ψ : ℝ) :
    |ottAntonsenPhaseTerm β ψ| ≤ Real.arctan (|β| / (1 - |β|)) := by
  rw [ottAntonsenPhaseTerm_def]
  have hden := one_sub_mul_cos_pos hβ ψ
  have h1_le : 1 - |β| ≤ 1 - β * Real.cos ψ := by
    linarith [(le_abs_self (β * Real.cos ψ)).trans (abs_mul_cos_le β ψ)]
  have hquot : |β * Real.sin ψ / (1 - β * Real.cos ψ)| ≤ |β| / (1 - |β|) := by
    rw [abs_div, abs_of_pos hden, abs_mul]
    have hstep : |β| * |Real.sin ψ| / (1 - β * Real.cos ψ) ≤ |β| / (1 - β * Real.cos ψ) := by
      simpa using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ψ) (abs_nonneg β)) hden.le
    exact hstep.trans (div_le_div_of_nonneg_left (abs_nonneg β) (sub_pos.mpr hβ) h1_le)
  rcases abs_le.mp hquot with ⟨hl, hr⟩
  exact abs_le.mpr ⟨by rw [← Real.arctan_neg]; exact Real.arctan_mono hl, Real.arctan_mono hr⟩

/-- Phase derivative of `ottAntonsenPhaseTerm β` for $|\beta| < 1$. -/
theorem hasDerivAt_ottAntonsenPhaseTerm_right {β : ℝ} (hβ : |β| < 1) (ψ : ℝ) :
    HasDerivAt (ottAntonsenPhaseTerm β)
      ((β * Real.cos ψ - β ^ 2) / (1 - 2 * β * Real.cos ψ + β ^ 2)) ψ := by
  have hden_pos := one_sub_mul_cos_pos hβ ψ
  have hden : HasDerivAt (fun x : ℝ ↦ 1 - β * Real.cos x) (β * Real.sin ψ) ψ :=
    (((Real.hasDerivAt_cos ψ).const_mul β).const_sub 1).congr_deriv (by ring)
  refine ((((Real.hasDerivAt_sin ψ).const_mul β).fun_div hden hden_pos.ne').arctan).congr_deriv ?_
  have hD_pos : 0 < 1 - 2 * β * Real.cos ψ + β ^ 2 := by
    simpa [ottAntonsenDenom] using ottAntonsenDenom_pos hβ 0 ψ
  have hden_ne := hden_pos.ne'; have hD_ne := hD_pos.ne'
  have h1 : 1 + (β * Real.sin ψ / (1 - β * Real.cos ψ)) ^ 2 =
      (1 - 2 * β * Real.cos ψ + β ^ 2) / (1 - β * Real.cos ψ) ^ 2 := by
    field_simp; nlinarith [Real.cos_sq_add_sin_sq ψ]
  rw [h1]; field_simp; nlinarith [Real.cos_sq_add_sin_sq ψ]

/-- Radial derivative of `ottAntonsenPhaseTerm · ψ` for $|\beta| < 1$. -/
theorem hasDerivAt_ottAntonsenPhaseTerm_left {β : ℝ} (hβ : |β| < 1) (ψ : ℝ) :
    HasDerivAt (fun b : ℝ ↦ ottAntonsenPhaseTerm b ψ)
      (Real.sin ψ / (1 - 2 * β * Real.cos ψ + β ^ 2)) β := by
  have hden_pos := one_sub_mul_cos_pos hβ ψ
  have hnum : HasDerivAt (fun b : ℝ ↦ b * Real.sin ψ) (Real.sin ψ) β :=
    ((hasDerivAt_id β).mul_const (Real.sin ψ)).congr_deriv (one_mul _)
  have hden : HasDerivAt (fun b : ℝ ↦ 1 - b * Real.cos ψ) (-Real.cos ψ) β :=
    (((hasDerivAt_id β).mul_const (Real.cos ψ)).const_sub 1).congr_deriv (by ring)
  refine ((hnum.fun_div hden hden_pos.ne').arctan).congr_deriv ?_
  have hD_pos : 0 < 1 - 2 * β * Real.cos ψ + β ^ 2 := by
    simpa [ottAntonsenDenom] using ottAntonsenDenom_pos hβ 0 ψ
  have hden_ne := hden_pos.ne'; have hD_ne := hD_pos.ne'
  have h1 : 1 + (β * Real.sin ψ / (1 - β * Real.cos ψ)) ^ 2 =
      (1 - 2 * β * Real.cos ψ + β ^ 2) / (1 - β * Real.cos ψ) ^ 2 := by
    field_simp; nlinarith [Real.cos_sq_add_sin_sq ψ]
  rw [h1]; field_simp; ring

/-- Closed-form circular cumulative distribution function $F_{\alpha,\beta}(\theta)$. -/
noncomputable def ottAntonsenCdf (α β θ : ℝ) : ℝ :=
  θ / (2 * Real.pi) + Real.pi⁻¹ * (ottAntonsenPhaseTerm β (θ + α) - ottAntonsenPhaseTerm β α)

/-- Explicit formula for `ottAntonsenCdf`. -/
theorem ottAntonsenCdf_def (α β θ : ℝ) :
    ottAntonsenCdf α β θ =
      θ / (2 * Real.pi) +
        Real.pi⁻¹ * (ottAntonsenPhaseTerm β (θ + α) - ottAntonsenPhaseTerm β α) := by rfl

@[simp, grind =] theorem ottAntonsenCdf_zero_theta (α β : ℝ) : ottAntonsenCdf α β 0 = 0 := by
  simp [ottAntonsenCdf]

@[simp, grind =] theorem ottAntonsenCdf_two_pi (α β : ℝ) :
    ottAntonsenCdf α β (2 * Real.pi) = 1 := by
  rw [ottAntonsenCdf_def, add_comm (2 * Real.pi) α, ottAntonsenPhaseTerm_periodic β α,
    sub_self, mul_zero, add_zero, div_self Real.two_pi_pos.ne']

@[simp, grind =] theorem ottAntonsenCdf_zero_beta (α θ : ℝ) :
    ottAntonsenCdf α 0 θ = θ / (2 * Real.pi) := by simp [ottAntonsenCdf]

/-- Degree-one quasi-periodicity
$F_{\alpha,\beta}(\theta + 2\pi) = F_{\alpha,\beta}(\theta) + 1$. -/
theorem ottAntonsenCdf_add_two_pi (α β θ : ℝ) :
    ottAntonsenCdf α β (θ + 2 * Real.pi) = ottAntonsenCdf α β θ + 1 := by
  rw [ottAntonsenCdf_def, ottAntonsenCdf_def,
    show θ + 2 * Real.pi + α = θ + α + 2 * Real.pi by ring,
    ottAntonsenPhaseTerm_periodic β (θ + α)]
  have := Real.two_pi_pos.ne'; field_simp; ring

/-- Periodicity of $F_{\alpha,\beta}(\theta)$ in $\alpha$. -/
theorem ottAntonsenCdf_periodic_alpha (β θ : ℝ) :
    Function.Periodic (fun α ↦ ottAntonsenCdf α β θ) (2 * Real.pi) := fun α ↦ by
  dsimp only; rw [ottAntonsenCdf_def, ottAntonsenCdf_def,
    show θ + (α + 2 * Real.pi) = θ + α + 2 * Real.pi by ring,
    ottAntonsenPhaseTerm_periodic β (θ + α), ottAntonsenPhaseTerm_periodic β α]

/-- Phase derivative $\partial_\theta F_{\alpha,\beta}(\theta) = f_{\alpha,\beta}(\theta)$ for
$|\beta| < 1$. -/
theorem hasDerivAt_ottAntonsenCdf_theta {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    HasDerivAt (ottAntonsenCdf α β) (ottAntonsenDensity α β θ) θ := by
  have hph : HasDerivAt (fun x : ℝ ↦ ottAntonsenPhaseTerm β (x + α))
      ((β * Real.cos (θ + α) - β ^ 2) / ottAntonsenDenom α β θ) θ := by
    refine ((hasDerivAt_ottAntonsenPhaseTerm_right hβ (θ + α)).comp θ
      ((hasDerivAt_id θ).add_const α)).congr_deriv ?_
    rw [ottAntonsenDenom_def, show α + θ = θ + α by ring, mul_one]
  refine (((hasDerivAt_id θ).div_const (2 * Real.pi)).fun_add
    ((hph.sub_const (ottAntonsenPhaseTerm β α)).const_mul Real.pi⁻¹)).congr_deriv ?_
  rw [ottAntonsenDensity_def]
  have := (ottAntonsenDenom_pos hβ α θ).ne'; have := Real.pi_pos.ne'
  have hD_eq : ottAntonsenDenom α β θ = 1 - 2 * β * Real.cos (θ + α) + β ^ 2 := by
    rw [ottAntonsenDenom_def]; ring_nf
  field_simp; linarith

/-- Integral representation
$F_{\alpha,\beta}(\theta) = \int_0^\theta f_{\alpha,\beta}(\varphi)\,d\varphi$ for $|\beta| < 1$. -/
theorem ottAntonsenCdf_eq_integral {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    ottAntonsenCdf α β θ = ∫ φ in (0 : ℝ)..θ, ottAntonsenDensity α β φ := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun φ _ ↦ hasDerivAt_ottAntonsenCdf_theta hβ α φ)
    ((continuous_ottAntonsenDensity hβ α).intervalIntegrable _ _), ottAntonsenCdf_zero_theta,
    sub_zero]

/-- Unit-mass normalization $\int_0^{2\pi} f_{\alpha,\beta}(\varphi)\,d\varphi = 1$ for
$|\beta| < 1$. -/
theorem integral_ottAntonsenDensity_eq_one {β : ℝ} (hβ : |β| < 1) (α : ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ottAntonsenDensity α β φ = 1 := by
  rw [← ottAntonsenCdf_eq_integral hβ α (2 * Real.pi), ottAntonsenCdf_two_pi]

/-- Partial derivative $\partial_\alpha F_{\alpha,\beta}(\theta)$ for $|\beta| < 1$. -/
theorem hasDerivAt_ottAntonsenCdf_alpha {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    HasDerivAt (fun a ↦ ottAntonsenCdf a β θ)
      (Real.pi⁻¹ * ((β * Real.cos (θ + α) - β ^ 2) / ottAntonsenDenom α β θ -
        (β * Real.cos α - β ^ 2) / ottAntonsenDenom α β 0)) α := by
  have h1 : HasDerivAt (fun a : ℝ ↦ ottAntonsenPhaseTerm β (θ + a))
      ((β * Real.cos (θ + α) - β ^ 2) / ottAntonsenDenom α β θ) α := by
    refine ((hasDerivAt_ottAntonsenPhaseTerm_right hβ (θ + α)).comp α
      ((hasDerivAt_id α).const_add θ)).congr_deriv ?_
    rw [ottAntonsenDenom_def, show α + θ = θ + α by ring, mul_one]
  have h2 : HasDerivAt (ottAntonsenPhaseTerm β)
      ((β * Real.cos α - β ^ 2) / ottAntonsenDenom α β 0) α :=
    (hasDerivAt_ottAntonsenPhaseTerm_right hβ α).congr_deriv
      (by rw [ottAntonsenDenom_def, add_zero])
  exact (((h1.fun_sub h2).const_mul Real.pi⁻¹).const_add (θ / (2 * Real.pi))).congr_deriv (by ring)

/-- Partial derivative $\partial_\beta F_{\alpha,\beta}(\theta)$ for $|\beta| < 1$. -/
theorem hasDerivAt_ottAntonsenCdf_beta {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    HasDerivAt (fun b ↦ ottAntonsenCdf α b θ)
      (Real.pi⁻¹ * (Real.sin (θ + α) / ottAntonsenDenom α β θ -
        Real.sin α / ottAntonsenDenom α β 0)) β := by
  have h1 : HasDerivAt (fun b : ℝ ↦ ottAntonsenPhaseTerm b (θ + α))
      (Real.sin (θ + α) / ottAntonsenDenom α β θ) β :=
    (hasDerivAt_ottAntonsenPhaseTerm_left hβ (θ + α)).congr_deriv
      (by rw [ottAntonsenDenom_def, show α + θ = θ + α by ring])
  have h2 : HasDerivAt (fun b : ℝ ↦ ottAntonsenPhaseTerm b α)
      (Real.sin α / ottAntonsenDenom α β 0) β :=
    (hasDerivAt_ottAntonsenPhaseTerm_left hβ α).congr_deriv (by rw [ottAntonsenDenom_def, add_zero])
  exact (((h1.fun_sub h2).const_mul Real.pi⁻¹).const_add (θ / (2 * Real.pi))).congr_deriv (by ring)

/-- Log-sine Fourier series identity for $|x| < 1$. -/
theorem hasSum_ottAntonsenPhaseTerm {x : ℝ} (hx : |x| < 1) (ψ : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * ψ))
      (ottAntonsenPhaseTerm x ψ) := by
  let F : ℕ → ℝ → ℝ := fun n t ↦ x ^ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t)
  let f : ℝ → ℝ := fun t ↦ (x * Real.cos t - x ^ 2) / (1 - 2 * x * Real.cos t + x ^ 2)
  have hsum_pt : ∀ t : ℝ, HasSum (fun n : ℕ ↦ F n t) (f t) := fun t ↦ by
    have h := (hasSum_ottAntonsenDensity_fourier hx 0 t).mul_left Real.pi
    have hpi := Real.pi_pos.ne'; have hD_ne := (ottAntonsenDenom_pos hx 0 t).ne'
    have hD_eq : ottAntonsenDenom 0 x t = 1 - 2 * x * Real.cos t + x ^ 2 := by
      rw [ottAntonsenDenom_def, zero_add]
    rw [show f t = Real.pi * (ottAntonsenDensity 0 x t - (2 * Real.pi)⁻¹) by
      dsimp [f]; rw [ottAntonsenDensity_def, ← hD_eq]; field_simp; rw [hD_eq]; ring]
    exact h.congr_fun fun n ↦ by dsimp [F]; rw [add_zero]; field_simp
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..ψ, F n t) (∫ t in (0 : ℝ)..ψ, f t) :=
    intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ |x| ^ (n + 1))
      (fun n ↦ (by dsimp [F]; fun_prop : Continuous (F n)).aestronglyMeasurable)
      (fun n ↦ ae_of_all _ fun t _ ↦ by
        simp only [F, Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
      (ae_of_all _ fun _ _ ↦ by
        simpa only [pow_succ'] using (summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left |x|)
      intervalIntegrable_const (ae_of_all _ fun t _ ↦ hsum_pt t)
  have hint_F : ∀ n : ℕ, ∫ t in (0 : ℝ)..ψ, F n t =
      x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * ψ) := fun n ↦ by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) ψ, HasDerivAt
        (fun s : ℝ ↦ x ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * s))
        (F n t) t := fun t _ ↦
      ((((hasDerivAt_id t).const_mul ((n + 1 : ℕ) : ℝ)).congr_deriv (mul_one _)).sin.const_mul
        (x ^ (n + 1) / ((n + 1 : ℕ) : ℝ))).congr_deriv (by dsimp [F]; field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by dsimp [F]; fun_prop : Continuous (F n)).intervalIntegrable _ _)]; simp
  have hf_cont : Continuous f := Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by
    simpa [ottAntonsenDenom] using (ottAntonsenDenom_pos hx 0 t).ne'
  have hint_f : ∫ t in (0 : ℝ)..ψ, f t = ottAntonsenPhaseTerm x ψ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_ottAntonsenPhaseTerm_right hx t) (hf_cont.intervalIntegrable _ _),
      ottAntonsenPhaseTerm_zero_right, sub_zero]
  simpa only [hint_F, hint_f] using hsum_int

/-- Normalized Fourier series of $F_{\alpha,\beta}$ for $|\beta| < 1$. -/
theorem hasSum_ottAntonsenCdf_fourier {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    HasSum
      (fun n : ℕ ↦ Real.pi⁻¹ * (β ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        (Real.sin (((n + 1 : ℕ) : ℝ) * (θ + α)) - Real.sin (((n + 1 : ℕ) : ℝ) * α)))
      (ottAntonsenCdf α β θ - θ / (2 * Real.pi)) := by
  rw [show ottAntonsenCdf α β θ - θ / (2 * Real.pi) =
      Real.pi⁻¹ * (ottAntonsenPhaseTerm β (θ + α) - ottAntonsenPhaseTerm β α) by
    rw [ottAntonsenCdf_def]; ring]
  exact (((hasSum_ottAntonsenPhaseTerm hβ (θ + α)).sub
    (hasSum_ottAntonsenPhaseTerm hβ α)).mul_left Real.pi⁻¹).congr_fun fun _ ↦ by ring

/-- Normalized `tsum` expansion of $F_{\alpha,\beta}(\theta)$ for $|\beta| < 1$. -/
theorem ottAntonsenCdf_eq_fourier_tsum {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    ottAntonsenCdf α β θ = θ / (2 * Real.pi) +
      Real.pi⁻¹ * ∑' n : ℕ, (β ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        (Real.sin (((n + 1 : ℕ) : ℝ) * (θ + α)) - Real.sin (((n + 1 : ℕ) : ℝ) * α)) := by
  have h := (hasSum_ottAntonsenPhaseTerm hβ (θ + α)).sub (hasSum_ottAntonsenPhaseTerm hβ α)
  have hcongr : (fun n : ℕ ↦ (β ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
      (Real.sin (((n + 1 : ℕ) : ℝ) * (θ + α)) - Real.sin (((n + 1 : ℕ) : ℝ) * α))) =
      fun n : ℕ ↦ β ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * (θ + α)) -
        β ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * Real.sin (((n + 1 : ℕ) : ℝ) * α) := by ext n; ring
  rw [hcongr, h.tsum_eq, ottAntonsenCdf_def]

/-- Counterexample at $(\alpha, \beta, \theta) = (0, 1/2, \pi/2)$ to the unnormalized CCDF Fourier
series without $\pi^{-1}$. -/
theorem ottAntonsenCdf_literal_series_ne :
    (Real.pi / 2) / (2 * Real.pi) +
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) *
          (Real.sin (((n + 1 : ℕ) : ℝ) * (Real.pi / 2)) - Real.sin 0) ≠
      ottAntonsenCdf 0 (1 / 2) (Real.pi / 2) := by
  have hsum := (hasSum_ottAntonsenPhaseTerm (x := (1 / 2 : ℝ)) (by norm_num) (Real.pi / 2)).tsum_eq
  simp only [Real.sin_zero, sub_zero]; rw [hsum, ottAntonsenCdf_def]
  simp only [add_zero, ottAntonsenPhaseTerm_zero_right, sub_zero]
  have hpos : 0 < ottAntonsenPhaseTerm (1 / 2) (Real.pi / 2) := by
    rw [ottAntonsenPhaseTerm_def, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
  intro heq
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h1 : ottAntonsenPhaseTerm (1 / 2) (Real.pi / 2) =
      Real.pi⁻¹ * ottAntonsenPhaseTerm (1 / 2) (Real.pi / 2) := by linarith
  have h2 : Real.pi * ottAntonsenPhaseTerm (1 / 2) (Real.pi / 2) =
      ottAntonsenPhaseTerm (1 / 2) (Real.pi / 2) := by
    conv_lhs => rw [h1]
    field_simp
  nlinarith [Real.two_le_pi]

/-! ### Global inverse $F_{\alpha,\beta}^{-1}$ and closed-form tangent / arctangent formula -/

/-- For $|\beta| < 1$, $F_{\alpha,\beta}$ is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_ottAntonsenCdf (α : ℝ) {β : ℝ} (hβ : |β| < 1) :
    StrictMono (ottAntonsenCdf α β) :=
  strictMono_of_deriv_pos fun θ ↦ by
    rw [(hasDerivAt_ottAntonsenCdf_theta hβ α θ).deriv]; exact ottAntonsenDensity_pos hβ α θ

/-- For $|\beta| < 1$, $F_{\alpha,\beta} : \mathbb{R} \to \mathbb{R}$ is a global bijection. -/
theorem bijective_ottAntonsenCdf (α : ℝ) {β : ℝ} (hβ : |β| < 1) :
    Function.Bijective (ottAntonsenCdf α β) := by
  refine ⟨(strictMono_ottAntonsenCdf α hβ).injective, fun ξ ↦ ?_⟩
  let a : ℝ := 2 * Real.pi * (ξ - 1); let b : ℝ := 2 * Real.pi * (ξ + 1)
  have hpi_pos := Real.pi_pos; have h2pi := Real.two_pi_pos.ne'
  have hbound : ∀ θ : ℝ,
      |Real.pi⁻¹ * (ottAntonsenPhaseTerm β (θ + α) - ottAntonsenPhaseTerm β α)| ≤ 1 := fun θ ↦ by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpi_pos)]
    have ha1 := Real.neg_pi_div_two_lt_arctan (β * Real.sin (θ + α) / (1 - β * Real.cos (θ + α)))
    have ha2 := Real.arctan_lt_pi_div_two (β * Real.sin (θ + α) / (1 - β * Real.cos (θ + α)))
    have hb1 := Real.neg_pi_div_two_lt_arctan (β * Real.sin α / (1 - β * Real.cos α))
    have hb2 := Real.arctan_lt_pi_div_two (β * Real.sin α / (1 - β * Real.cos α))
    have h1 : |ottAntonsenPhaseTerm β (θ + α) - ottAntonsenPhaseTerm β α| ≤ Real.pi := by
      rw [ottAntonsenPhaseTerm_def, ottAntonsenPhaseTerm_def, abs_le]
      exact ⟨by linarith, by linarith⟩
    exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpi_pos.le)).trans_eq
      (inv_mul_cancel₀ hpi_pos.ne')
  have hfa : ottAntonsenCdf α β a ≤ ξ := by
    rw [ottAntonsenCdf_def, show a / (2 * Real.pi) = ξ - 1 by dsimp [a]; field_simp]
    linarith [(abs_le.mp (hbound a)).2]
  have hfb : ξ ≤ ottAntonsenCdf α β b := by
    rw [ottAntonsenCdf_def, show b / (2 * Real.pi) = ξ + 1 by dsimp [b]; field_simp]
    linarith [(abs_le.mp (hbound b)).1]
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by dsimp [a, b]; nlinarith : a ≤ b)
    (fun θ _ ↦ (hasDerivAt_ottAntonsenCdf_theta hβ α θ).continuousAt.continuousWithinAt) ⟨hfa, hfb⟩
  exact ⟨θ, hθ⟩

/-- Canonical global inverse $F_{\alpha,\beta}^{-1} : \mathbb{R} \to \mathbb{R}$ for $|\beta| < 1$
(defaulting to $2\pi\xi$ outside $(-1, 1)$). -/
noncomputable def ottAntonsenInvCdf (α β ξ : ℝ) : ℝ :=
  if h : |β| < 1 then Function.surjInv (bijective_ottAntonsenCdf α h).2 ξ else 2 * Real.pi * ξ

/-- Explicit characterization of `ottAntonsenInvCdf`. -/
theorem ottAntonsenInvCdf_def (α β ξ : ℝ) :
    ottAntonsenInvCdf α β ξ =
      if h : |β| < 1 then Function.surjInv (bijective_ottAntonsenCdf α h).2 ξ
      else 2 * Real.pi * ξ := by rfl

/-- Right-inverse law $F_{\alpha,\beta}(F_{\alpha,\beta}^{-1}(\xi)) = \xi$ for $|\beta| < 1$. -/
theorem ottAntonsenCdf_ottAntonsenInvCdf {β : ℝ} (hβ : |β| < 1) (α ξ : ℝ) :
    ottAntonsenCdf α β (ottAntonsenInvCdf α β ξ) = ξ := by
  simp only [ottAntonsenInvCdf_def, hβ, ↓reduceDIte]
  exact Function.surjInv_eq (bijective_ottAntonsenCdf α hβ).2 ξ

/-- Left-inverse law $F_{\alpha,\beta}^{-1}(F_{\alpha,\beta}(\theta)) = \theta$ for
$|\beta| < 1$. -/
theorem ottAntonsenInvCdf_ottAntonsenCdf {β : ℝ} (hβ : |β| < 1) (α θ : ℝ) :
    ottAntonsenInvCdf α β (ottAntonsenCdf α β θ) = θ :=
  (bijective_ottAntonsenCdf α hβ).1 (ottAntonsenCdf_ottAntonsenInvCdf hβ α _)

theorem ottAntonsenInvCdf_eq_iff {β : ℝ} (hβ : |β| < 1) {α ξ θ : ℝ} :
    ottAntonsenInvCdf α β ξ = θ ↔ ottAntonsenCdf α β θ = ξ :=
  ⟨fun h ↦ h ▸ ottAntonsenCdf_ottAntonsenInvCdf hβ α ξ,
    fun h ↦ h ▸ ottAntonsenInvCdf_ottAntonsenCdf hβ α θ⟩

/-- Evaluation $F_{\alpha,\beta}^{-1}(0) = 0$ for $|\beta| < 1$. -/
theorem ottAntonsenInvCdf_zero_xi {β : ℝ} (hβ : |β| < 1) (α : ℝ) :
    ottAntonsenInvCdf α β 0 = 0 := by rw [ottAntonsenInvCdf_eq_iff hβ, ottAntonsenCdf_zero_theta]

/-- Evaluation $F_{\alpha,\beta}^{-1}(1) = 2\pi$ for $|\beta| < 1$. -/
theorem ottAntonsenInvCdf_one_xi {β : ℝ} (hβ : |β| < 1) (α : ℝ) :
    ottAntonsenInvCdf α β 1 = 2 * Real.pi := by
  rw [ottAntonsenInvCdf_eq_iff hβ, ottAntonsenCdf_two_pi]

@[simp, grind =] theorem ottAntonsenInvCdf_zero_beta (α ξ : ℝ) :
    ottAntonsenInvCdf α 0 ξ = 2 * Real.pi * ξ := by
  rw [ottAntonsenInvCdf_eq_iff (by norm_num), ottAntonsenCdf_zero_beta]
  have := Real.two_pi_pos.ne'; field_simp

/-- Degree-one quasi-periodicity
$F_{\alpha,\beta}^{-1}(\xi + 1) = F_{\alpha,\beta}^{-1}(\xi) + 2\pi$ for $|\beta| < 1$. -/
theorem ottAntonsenInvCdf_add_one {β : ℝ} (hβ : |β| < 1) (α ξ : ℝ) :
    ottAntonsenInvCdf α β (ξ + 1) = ottAntonsenInvCdf α β ξ + 2 * Real.pi := by
  rw [ottAntonsenInvCdf_eq_iff hβ, ottAntonsenCdf_add_two_pi, ottAntonsenCdf_ottAntonsenInvCdf hβ]

private lemma ottAntonsenCdf_add_int_mul_two_pi (α β θ : ℝ) (k : ℤ) :
    ottAntonsenCdf α β (θ + 2 * Real.pi * k) = ottAntonsenCdf α β θ + k := by
  have hper : ottAntonsenPhaseTerm β (θ + 2 * Real.pi * k + α) =
      ottAntonsenPhaseTerm β (θ + α) := by
    rw [show θ + 2 * Real.pi * k + α = (θ + α) + k * (2 * Real.pi) by ring]
    exact (ottAntonsenPhaseTerm_periodic β).int_mul k (θ + α)
  rw [ottAntonsenCdf_def, ottAntonsenCdf_def, hper]; have := Real.two_pi_pos.ne'; field_simp; ring

/-- Integer shift law $F_{\alpha,\beta}^{-1}(\xi + k) = F_{\alpha,\beta}^{-1}(\xi) + 2\pi k$ for
$|\beta| < 1$ and $k \in \mathbb{Z}$. -/
theorem ottAntonsenInvCdf_add_int {β : ℝ} (hβ : |β| < 1) (α ξ : ℝ) (k : ℤ) :
    ottAntonsenInvCdf α β (ξ + k) = ottAntonsenInvCdf α β ξ + 2 * Real.pi * k := by
  rw [ottAntonsenInvCdf_eq_iff hβ, ottAntonsenCdf_add_int_mul_two_pi,
    ottAntonsenCdf_ottAntonsenInvCdf hβ]

/-- Strict monotonicity of $F_{\alpha,\beta}^{-1}$ for $|\beta| < 1$. -/
theorem strictMono_ottAntonsenInvCdf {α β : ℝ} (hβ : |β| < 1) :
    StrictMono (ottAntonsenInvCdf α β) := fun ξ₁ ξ₂ hlt ↦ by
  by_contra hle
  have hmono := (strictMono_ottAntonsenCdf α hβ).monotone (not_lt.mp hle)
  rw [ottAntonsenCdf_ottAntonsenInvCdf hβ, ottAntonsenCdf_ottAntonsenInvCdf hβ] at hmono
  exact not_le_of_gt hlt hmono

/-- Interval preservation $F_{\alpha,\beta}^{-1}([0, 1]) \subseteq [0, 2\pi]$ for $|\beta| < 1$. -/
theorem ottAntonsenInvCdf_mem_Icc {α β ξ : ℝ} (hβ : |β| < 1) (hξ : ξ ∈ Set.Icc 0 1) :
    ottAntonsenInvCdf α β ξ ∈ Set.Icc 0 (2 * Real.pi) :=
  ⟨ottAntonsenInvCdf_zero_xi hβ α ▸ (strictMono_ottAntonsenInvCdf hβ).monotone hξ.1,
    ottAntonsenInvCdf_one_xi hβ α ▸ (strictMono_ottAntonsenInvCdf hβ).monotone hξ.2⟩

/-- Continuity of $F_{\alpha,\beta}^{-1}$ for $|\beta| < 1$. -/
theorem continuous_ottAntonsenInvCdf {α β : ℝ} (hβ : |β| < 1) :
    Continuous (ottAntonsenInvCdf α β) :=
  (strictMono_ottAntonsenInvCdf hβ).monotone.continuous_of_surjective fun θ ↦
    ⟨ottAntonsenCdf α β θ, ottAntonsenInvCdf_ottAntonsenCdf hβ α θ⟩

/-- Derivative $\partial_\xi F_{\alpha,\beta}^{-1}(\xi) =
(f_{\alpha,\beta}(F_{\alpha,\beta}^{-1}(\xi)))^{-1}$ for $|\beta| < 1$. -/
theorem hasDerivAt_ottAntonsenInvCdf_xi {α β ξ : ℝ} (hβ : |β| < 1) :
    HasDerivAt (ottAntonsenInvCdf α β)
      (ottAntonsenDensity α β (ottAntonsenInvCdf α β ξ))⁻¹ ξ :=
  HasDerivAt.of_local_left_inverse (continuous_ottAntonsenInvCdf hβ).continuousAt
    (hasDerivAt_ottAntonsenCdf_theta hβ α (ottAntonsenInvCdf α β ξ))
    (ottAntonsenDensity_pos hβ α _).ne'
    (Eventually.of_forall (ottAntonsenCdf_ottAntonsenInvCdf hβ α))

/-- Right-inverse law $F_{\alpha,\beta}(F_{\alpha,\beta}^{-1}(\xi)) = \xi$ for
$\beta \in [0, 1)$. -/
theorem ottAntonsenCdf_ottAntonsenInvCdf_of_mem_Ico {β : ℝ} (hβ : β ∈ Set.Ico 0 1) (α ξ : ℝ) :
    ottAntonsenCdf α β (ottAntonsenInvCdf α β ξ) = ξ :=
  ottAntonsenCdf_ottAntonsenInvCdf (by rw [abs_of_nonneg hβ.1]; exact hβ.2) α ξ

/-- Left-inverse law $F_{\alpha,\beta}^{-1}(F_{\alpha,\beta}(\theta)) = \theta$ for
$\beta \in [0, 1)$. -/
theorem ottAntonsenInvCdf_ottAntonsenCdf_of_mem_Ico {β : ℝ} (hβ : β ∈ Set.Ico 0 1) (α θ : ℝ) :
    ottAntonsenInvCdf α β (ottAntonsenCdf α β θ) = θ :=
  ottAntonsenInvCdf_ottAntonsenCdf (by rw [abs_of_nonneg hβ.1]; exact hβ.2) α θ

/-- Degree-one quasi-periodicity of $F_{\alpha,\beta}^{-1}$ for $\beta \in [0, 1)$. -/
theorem ottAntonsenInvCdf_add_one_of_mem_Ico {β : ℝ} (hβ : β ∈ Set.Ico 0 1) (α ξ : ℝ) :
    ottAntonsenInvCdf α β (ξ + 1) = ottAntonsenInvCdf α β ξ + 2 * Real.pi :=
  ottAntonsenInvCdf_add_one (by rw [abs_of_nonneg hβ.1]; exact hβ.2) α ξ

/-- Interval preservation $F_{\alpha,\beta}^{-1}([0, 1]) \subseteq [0, 2\pi]$ for
$\beta \in [0, 1)$. -/
theorem ottAntonsenInvCdf_mem_Icc_of_mem_Ico {α β ξ : ℝ} (hβ : β ∈ Set.Ico 0 1)
    (hξ : ξ ∈ Set.Icc 0 1) : ottAntonsenInvCdf α β ξ ∈ Set.Icc 0 (2 * Real.pi) :=
  ottAntonsenInvCdf_mem_Icc (by rw [abs_of_nonneg hβ.1]; exact hβ.2) hξ

/-- Auxiliary principal-branch tangent / arctangent function $G_{\alpha,\beta}(\xi)$. -/
noncomputable def ottAntonsenAuxG (α β ξ : ℝ) : ℝ :=
  2 * Real.arctan (((1 - β) / (1 + β)) *
    Real.tan (Real.pi * ξ + Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2)))) - α

/-- Explicit formula for `ottAntonsenAuxG`. -/
theorem ottAntonsenAuxG_def (α β ξ : ℝ) : ottAntonsenAuxG α β ξ =
    2 * Real.arctan (((1 - β) / (1 + β)) *
      Real.tan (Real.pi * ξ + Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2)))) - α := by rfl

@[simp, grind =] theorem ottAntonsenAuxG_zero_alpha_zero_xi (β : ℝ) :
    ottAntonsenAuxG 0 β 0 = 0 := by simp [ottAntonsenAuxG]

/-- Branch-jump point $c = \frac{1}{2} - \frac{1}{\pi}\arctan\bigl(\frac{1+\beta}{1-\beta}
\tan\frac{\alpha}{2}\bigr)$. -/
noncomputable def ottAntonsenJumpPoint (α β : ℝ) : ℝ :=
  1 / 2 - Real.pi⁻¹ * Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2))

/-- Explicit formula for `ottAntonsenJumpPoint`. -/
theorem ottAntonsenJumpPoint_def (α β : ℝ) : ottAntonsenJumpPoint α β =
    1 / 2 - Real.pi⁻¹ * Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2)) := by rfl

@[simp, grind =] theorem ottAntonsenJumpPoint_zero_alpha (β : ℝ) :
    ottAntonsenJumpPoint 0 β = 1 / 2 := by simp [ottAntonsenJumpPoint]

/-- Half-angle identity: for $|\beta| < 1$ and $\psi \in (-\pi, \pi)$,
$\frac{\psi}{2} + \arctan\bigl(\frac{\beta\sin\psi}{1 - \beta\cos\psi}\bigr) =
\arctan\bigl(\frac{1 + \beta}{1 - \beta}\tan\frac{\psi}{2}\bigr)$. -/
theorem ottAntonsenPhaseTerm_half_angle {β ψ : ℝ} (hβ : |β| < 1)
    (hψ : ψ ∈ Set.Ioo (-Real.pi) Real.pi) :
    ψ / 2 + ottAntonsenPhaseTerm β ψ = Real.arctan (((1 + β) / (1 - β)) * Real.tan (ψ / 2)) := by
  let k : ℝ := (1 + β) / (1 - β)
  let H : ℝ → ℝ := fun x ↦ (x / 2 + ottAntonsenPhaseTerm β x) - Real.arctan (k * Real.tan (x / 2))
  have h1b : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have hderiv0 : ∀ x ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt H 0 x := fun x hx ↦ by
    have hcpos : 0 < Real.cos (x / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have htan : HasDerivAt (fun y : ℝ ↦ Real.tan (y / 2))
        ((1 / Real.cos (x / 2) ^ 2) * (1 / 2)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_tan hcpos.ne') ((hasDerivAt_id x).div_const 2)
    refine ((((hasDerivAt_id x).div_const 2).fun_add
      (hasDerivAt_ottAntonsenPhaseTerm_right hβ x)).fun_sub
      (htan.const_mul k).arctan).congr_deriv ?_
    let c2 : ℝ := Real.cos (x / 2); let s2 : ℝ := Real.sin (x / 2)
    have hcs : c2 ^ 2 + s2 ^ 2 = 1 := Real.cos_sq_add_sin_sq (x / 2)
    have hcos_dbl : Real.cos x = c2 ^ 2 - s2 ^ 2 := by
      rw [(congrArg Real.cos (by ring) : Real.cos x = Real.cos (2 * (x / 2))), Real.cos_two_mul']
    have hD_pos : 0 < 1 - 2 * β * Real.cos x + β ^ 2 := by
      simpa [ottAntonsenDenom] using ottAntonsenDenom_pos hβ 0 x
    have hD_eq : 1 - 2 * β * Real.cos x + β ^ 2 = (1 - β) ^ 2 * c2 ^ 2 + (1 + β) ^ 2 * s2 ^ 2 := by
      rw [hcos_dbl]; nlinarith
    have hden_ne : (1 - β) ^ 2 * c2 ^ 2 + (1 + β) ^ 2 * s2 ^ 2 ≠ 0 := by linarith
    have hc_ne : c2 ≠ 0 := hcpos.ne'
    have htan_eq : Real.tan (x / 2) = s2 / c2 := Real.tan_eq_sin_div_cos (x / 2)
    change 1 / 2 + (β * Real.cos x - β ^ 2) / (1 - 2 * β * Real.cos x + β ^ 2) -
        1 / (1 + (k * Real.tan (x / 2)) ^ 2) * (k * ((1 / c2 ^ 2) * (1 / 2))) = 0
    rw [hD_eq, hcos_dbl, htan_eq]; dsimp [k]; field_simp; nlinarith
  have hzero_norm := (convex_Ioo (-Real.pi) Real.pi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) (fun x hx ↦ (hderiv0 x hx).hasDerivWithinAt) (fun _ _ ↦ by simp)
    ⟨by linarith [Real.pi_pos], Real.pi_pos⟩ hψ
  rw [show H 0 = 0 by simp [H], sub_zero, zero_mul, norm_le_zero_iff] at hzero_norm
  dsimp [H, k] at hzero_norm; linarith

private lemma ottAntonsenCdf_auxG_of_mem_Ioo {α β ξ : ℝ}
    (hα : α ∈ Set.Ioo (-Real.pi) Real.pi) (hβ : |β| < 1)
    (hu : Real.pi * ξ + Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2)) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ottAntonsenCdf α β (ottAntonsenAuxG α β ξ) = ξ := by
  let A0 : ℝ := Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2))
  let u : ℝ := Real.pi * ξ + A0
  let ψ : ℝ := 2 * Real.arctan (((1 - β) / (1 + β)) * Real.tan u)
  have h1b_ne : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have h1b_add_ne : 1 + β ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  have hhalf_ψ := ottAntonsenPhaseTerm_half_angle hβ
    (show ψ ∈ Set.Ioo (-Real.pi) Real.pi from
      ⟨by dsimp [ψ]; linarith [Real.neg_pi_div_two_lt_arctan (((1 - β) / (1 + β)) * Real.tan u)],
        by dsimp [ψ]; linarith [Real.arctan_lt_pi_div_two (((1 - β) / (1 + β)) * Real.tan u)]⟩)
  have htan_ψ : ((1 + β) / (1 - β)) * Real.tan (ψ / 2) = Real.tan u := by
    rw [show ψ / 2 = Real.arctan (((1 - β) / (1 + β)) * Real.tan u) by dsimp [ψ]; ring,
      Real.tan_arctan]; field_simp
  rw [htan_ψ, Real.arctan_tan hu.1 hu.2] at hhalf_ψ
  have hhalf_α : α / 2 + ottAntonsenPhaseTerm β α = A0 := ottAntonsenPhaseTerm_half_angle hβ hα
  change ottAntonsenCdf α β (ψ - α) = ξ
  rw [ottAntonsenCdf_def, show ψ - α + α = ψ by ring]
  have := Real.pi_pos.ne'
  have hrel : ψ / 2 + ottAntonsenPhaseTerm β ψ =
      Real.pi * ξ + (α / 2 + ottAntonsenPhaseTerm β α) := by rw [hhalf_ψ, hhalf_α]
  field_simp; linarith

/-- The jump point `ottAntonsenJumpPoint α β` lies strictly inside $(0, 1)$. -/
theorem ottAntonsenJumpPoint_mem_Ioo (α β : ℝ) : ottAntonsenJumpPoint α β ∈ Set.Ioo 0 1 := by
  let A0 : ℝ := Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2))
  have hpi := Real.pi_pos
  have hb1 : -(1 / 2 : ℝ) < Real.pi⁻¹ * A0 := by
    rw [show -(1 / 2 : ℝ) = Real.pi⁻¹ * (-(Real.pi / 2)) by field_simp]
    exact mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan _) (inv_pos.mpr hpi)
  have hb2 : Real.pi⁻¹ * A0 < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.pi⁻¹ * (Real.pi / 2) by field_simp]
    exact mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) (inv_pos.mpr hpi)
  rw [ottAntonsenJumpPoint_def]
  exact ⟨by dsimp [A0] at hb2; linarith, by dsimp [A0] at hb1; linarith⟩

/-- On $[0, c)$, $F_{\alpha,\beta}^{-1}(\xi)$ coincides with $G_{\alpha,\beta}(\xi)$. -/
theorem ottAntonsenInvCdf_eq_auxG_of_mem_Ico {α β ξ : ℝ}
    (hα : α ∈ Set.Ioo (-Real.pi) Real.pi) (hβ : β ∈ Set.Ico 0 1)
    (hξ : ξ ∈ Set.Ico 0 (ottAntonsenJumpPoint α β)) :
    ottAntonsenInvCdf α β ξ = ottAntonsenAuxG α β ξ := by
  have habs : |β| < 1 := by rw [abs_of_nonneg hβ.1]; exact hβ.2
  rw [ottAntonsenInvCdf_eq_iff habs]
  refine ottAntonsenCdf_auxG_of_mem_Ioo hα habs ⟨?_, ?_⟩
  · linarith [Real.neg_pi_div_two_lt_arctan (((1 + β) / (1 - β)) * Real.tan (α / 2)),
      mul_nonneg Real.pi_pos.le hξ.1]
  · have hc_id : Real.pi * ottAntonsenJumpPoint α β +
        Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2)) = Real.pi / 2 := by
      rw [ottAntonsenJumpPoint_def]; have := Real.pi_pos.ne'; field_simp; ring
    linarith [mul_lt_mul_of_pos_left hξ.2 Real.pi_pos]

/-- At the jump point $c$, $F_{\alpha,\beta}^{-1}(c) = \pi - \alpha$. -/
theorem ottAntonsenInvCdf_jumpPoint {α β : ℝ}
    (hα : α ∈ Set.Ioo (-Real.pi) Real.pi) (hβ : β ∈ Set.Ico 0 1) :
    ottAntonsenInvCdf α β (ottAntonsenJumpPoint α β) = Real.pi - α := by
  have habs : |β| < 1 := by rw [abs_of_nonneg hβ.1]; exact hβ.2
  rw [ottAntonsenInvCdf_eq_iff habs, ottAntonsenCdf_def, ottAntonsenJumpPoint_def,
    show Real.pi - α + α = Real.pi by ring, ottAntonsenPhaseTerm_pi, zero_sub,
    ← ottAntonsenPhaseTerm_half_angle habs hα]
  have := Real.pi_pos.ne'; field_simp; ring

/-- On $(c, 1]$, $F_{\alpha,\beta}^{-1}(\xi)$ coincides with $G_{\alpha,\beta}(\xi) + 2\pi$. -/
theorem ottAntonsenInvCdf_eq_auxG_add_two_pi_of_mem_Ioc {α β ξ : ℝ}
    (hα : α ∈ Set.Ioo (-Real.pi) Real.pi) (hβ : β ∈ Set.Ico 0 1)
    (hξ : ξ ∈ Set.Ioc (ottAntonsenJumpPoint α β) 1) :
    ottAntonsenInvCdf α β ξ = ottAntonsenAuxG α β ξ + 2 * Real.pi := by
  have habs : |β| < 1 := by rw [abs_of_nonneg hβ.1]; exact hβ.2
  rw [ottAntonsenInvCdf_eq_iff habs, ottAntonsenCdf_add_two_pi,
    show ottAntonsenAuxG α β ξ = ottAntonsenAuxG α β (ξ - 1) by
      rw [ottAntonsenAuxG_def, ottAntonsenAuxG_def]; congr 3
      rw [show Real.pi * ξ + Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2)) =
          (Real.pi * (ξ - 1) + Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2))) + Real.pi by
        ring, Real.tan_add_pi]]
  have hc_sub : ottAntonsenCdf α β (ottAntonsenAuxG α β (ξ - 1)) = ξ - 1 := by
    refine ottAntonsenCdf_auxG_of_mem_Ioo hα habs ⟨?_, ?_⟩
    · have hc_id : Real.pi * (ottAntonsenJumpPoint α β - 1) +
          Real.arctan (((1 + β) / (1 - β)) * Real.tan (α / 2)) = -(Real.pi / 2) := by
        rw [ottAntonsenJumpPoint_def]; have := Real.pi_pos.ne'; field_simp; ring
      linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hξ.1 1) Real.pi_pos]
    · linarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (sub_nonpos.mpr hξ.2),
        Real.arctan_lt_pi_div_two (((1 + β) / (1 - β)) * Real.tan (α / 2))]
  linarith

/-- Left-hand limit $\lim_{\xi \to c^-} G_{\alpha,\beta}(\xi) = \pi - \alpha$. -/
theorem tendsto_ottAntonsenAuxG_nhdsLT_jumpPoint {α β : ℝ}
    (hα : α ∈ Set.Ioo (-Real.pi) Real.pi) (hβ : β ∈ Set.Ico 0 1) :
    Tendsto (ottAntonsenAuxG α β)
      (nhdsWithin (ottAntonsenJumpPoint α β) (Set.Iio (ottAntonsenJumpPoint α β)))
      (nhds (Real.pi - α)) := by
  have habs : |β| < 1 := by rw [abs_of_nonneg hβ.1]; exact hβ.2
  have hcont : Tendsto (ottAntonsenInvCdf α β)
      (nhdsWithin (ottAntonsenJumpPoint α β) (Set.Iio (ottAntonsenJumpPoint α β)))
      (nhds (Real.pi - α)) := by
    rw [← ottAntonsenInvCdf_jumpPoint hα hβ]
    exact (continuous_ottAntonsenInvCdf habs).continuousWithinAt
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (ottAntonsenJumpPoint_mem_Ioo α β).1] with ξ hξ
  exact ottAntonsenInvCdf_eq_auxG_of_mem_Ico hα hβ ⟨hξ.1.le, hξ.2⟩

/-- Right-hand limit $\lim_{\xi \to c^+} (G_{\alpha,\beta}(\xi) + 2\pi) = \pi - \alpha$. -/
theorem tendsto_ottAntonsenAuxG_add_two_pi_nhdsGT_jumpPoint {α β : ℝ}
    (hα : α ∈ Set.Ioo (-Real.pi) Real.pi) (hβ : β ∈ Set.Ico 0 1) :
    Tendsto (fun ξ ↦ ottAntonsenAuxG α β ξ + 2 * Real.pi)
      (nhdsWithin (ottAntonsenJumpPoint α β) (Set.Ioi (ottAntonsenJumpPoint α β)))
      (nhds (Real.pi - α)) := by
  have habs : |β| < 1 := by rw [abs_of_nonneg hβ.1]; exact hβ.2
  have hcont : Tendsto (ottAntonsenInvCdf α β)
      (nhdsWithin (ottAntonsenJumpPoint α β) (Set.Ioi (ottAntonsenJumpPoint α β)))
      (nhds (Real.pi - α)) := by
    rw [← ottAntonsenInvCdf_jumpPoint hα hβ]
    exact (continuous_ottAntonsenInvCdf habs).continuousWithinAt
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (ottAntonsenJumpPoint_mem_Ioo α β).2] with ξ hξ
  exact ottAntonsenInvCdf_eq_auxG_add_two_pi_of_mem_Ioc hα hβ ⟨hξ.1, hξ.2.le⟩

/-- Complete closed-form characterization of $F_{\alpha,\beta}^{-1}$ on $[0, 1]$ for
$\alpha \in (-\pi, \pi)$ and $\beta \in [0, 1)$ across the jump point $c \in (0, 1)$. -/
theorem ottAntonsenInvCdf_closed_form {α β : ℝ}
    (hα : α ∈ Set.Ioo (-Real.pi) Real.pi) (hβ : β ∈ Set.Ico 0 1) :
    ottAntonsenJumpPoint α β ∈ Set.Ioo 0 1 ∧
    (∀ ξ ∈ Set.Ico 0 (ottAntonsenJumpPoint α β),
      ottAntonsenInvCdf α β ξ = ottAntonsenAuxG α β ξ) ∧
    ottAntonsenInvCdf α β (ottAntonsenJumpPoint α β) = Real.pi - α ∧
    Tendsto (ottAntonsenAuxG α β)
      (nhdsWithin (ottAntonsenJumpPoint α β) (Set.Iio (ottAntonsenJumpPoint α β)))
      (nhds (Real.pi - α)) ∧
    Tendsto (fun ξ ↦ ottAntonsenAuxG α β ξ + 2 * Real.pi)
      (nhdsWithin (ottAntonsenJumpPoint α β) (Set.Ioi (ottAntonsenJumpPoint α β)))
      (nhds (Real.pi - α)) ∧
    (∀ ξ ∈ Set.Ioc (ottAntonsenJumpPoint α β) 1,
      ottAntonsenInvCdf α β ξ = ottAntonsenAuxG α β ξ + 2 * Real.pi) :=
  ⟨ottAntonsenJumpPoint_mem_Ioo α β, fun _ hξ ↦ ottAntonsenInvCdf_eq_auxG_of_mem_Ico hα hβ hξ,
    ottAntonsenInvCdf_jumpPoint hα hβ, tendsto_ottAntonsenAuxG_nhdsLT_jumpPoint hα hβ,
    tendsto_ottAntonsenAuxG_add_two_pi_nhdsGT_jumpPoint hα hβ,
    fun _ hξ ↦ ottAntonsenInvCdf_eq_auxG_add_two_pi_of_mem_Ioc hα hβ hξ⟩

/-! ### Continuum-limit integral vector field on $F_{\alpha,\beta}^{-1}$ -/

/-- Shifted continuum-limit Kuramoto integral identity: for all $\alpha, v, s \in \mathbb{R}$ and
$|\beta| < 1$, $\int_0^1 \sin(F_{\alpha,\beta}^{-1}(z + s) - v)\,dz = -\beta\sin(\alpha + v)$. -/
theorem integral_sin_ottAntonsenInvCdf_sub_shift (α v s : ℝ) {β : ℝ} (hβ : |β| < 1) :
    ∫ z in (0 : ℝ)..1, Real.sin (ottAntonsenInvCdf α β (z + s) - v) = -β * Real.sin (α + v) := by
  let a : ℝ := ottAntonsenInvCdf α β s
  let F : ℝ → ℝ := fun u ↦ ottAntonsenCdf α β u - s
  let g : ℝ → ℝ := fun z ↦ Real.sin (ottAntonsenInvCdf α β (z + s) - v)
  have hg_cont : Continuous g := by
    have hinv := continuous_ottAntonsenInvCdf (α := α) hβ; dsimp [g]; fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := a) (b := a + 2 * Real.pi) (f := F) (f' := ottAntonsenDensity α β) (g := g)
    (fun u _ ↦ (hasDerivAt_ottAntonsenCdf_theta hβ α u).sub_const s)
    (continuous_ottAntonsenDensity hβ α).continuousOn hg_cont
  simp only [F, a, ottAntonsenCdf_add_two_pi, ottAntonsenCdf_ottAntonsenInvCdf hβ, sub_self,
    add_sub_cancel_left] at hsub
  rw [← hsub, show (fun u ↦ (g ∘ F) u * ottAntonsenDensity α β u) =
      fun u ↦ Real.sin (u - v) * ottAntonsenDensity α β u by
    ext u; simp [g, F, ottAntonsenInvCdf_ottAntonsenCdf hβ]]
  have hper : Function.Periodic (fun u ↦ Real.sin (u - v) * ottAntonsenDensity α β u)
      (2 * Real.pi) := fun u ↦ by
    simp only [show u + 2 * Real.pi - v = u - v + 2 * Real.pi by ring,
      Real.sin_add_two_pi, ottAntonsenDensity_periodic_theta α β u]
  rw [hper.intervalIntegral_add_eq a 0, zero_add,
    show (fun u ↦ Real.sin (u - v) * ottAntonsenDensity α β u) =
      fun u ↦ -(ottAntonsenDensity α β u * Real.sin (v - u)) by
      ext u; rw [show u - v = -(v - u) by ring, Real.sin_neg]; ring,
    intervalIntegral.integral_neg, integral_ottAntonsenDensity_mul_sin_sub hβ α v,
    show v + α = α + v by ring]
  ring

/-- Action of the continuum-limit Kuramoto integral vector field on $F_{\alpha,\beta}^{-1}$ for
$\alpha \in [-\pi, \pi]$, $\beta \in [0, 1)$, and $\xi \in [0, 1]$. -/
theorem integral_sin_ottAntonsenInvCdf_sub {α β ξ : ℝ} :
    α ∈ Set.Icc (-Real.pi) Real.pi → β ∈ Set.Ico 0 1 → ξ ∈ Set.Icc 0 1 →
      ∫ z in (0 : ℝ)..1, Real.sin (ottAntonsenInvCdf α β z - ottAntonsenInvCdf α β ξ) =
        -β * Real.sin (α + ottAntonsenInvCdf α β ξ) := fun _ hβ _ ↦ by
  simpa using integral_sin_ottAntonsenInvCdf_sub_shift α (ottAntonsenInvCdf α β ξ) 0
    (by rw [abs_of_nonneg hβ.1]; exact hβ.2)

/-! ### Shifted manifold deviation bound and time-derivative identity -/

/-- Exact phase-deviation identity: for $|\beta| < 1$ and $\alpha, \xi \in \mathbb{R}$, setting
$\Theta = F_{\alpha,\beta}^{-1}(\xi - \pi^{-1}\mathrm{ottAntonsenPhaseTerm}(\beta, \alpha))$, we
have $\Theta - 2\pi\xi = -2\,\mathrm{ottAntonsenPhaseTerm}(\beta, \Theta + \alpha)$. -/
theorem ottAntonsenInvCdf_sub_phaseTerm_eq {β : ℝ} (hβ : |β| < 1) (α ξ : ℝ) :
    ottAntonsenInvCdf α β (ξ - Real.pi⁻¹ * ottAntonsenPhaseTerm β α) - 2 * Real.pi * ξ =
      -2 * ottAntonsenPhaseTerm β
        (ottAntonsenInvCdf α β (ξ - Real.pi⁻¹ * ottAntonsenPhaseTerm β α) + α) := by
  let Θ : ℝ := ottAntonsenInvCdf α β (ξ - Real.pi⁻¹ * ottAntonsenPhaseTerm β α)
  have hc := ottAntonsenCdf_ottAntonsenInvCdf hβ α (ξ - Real.pi⁻¹ * ottAntonsenPhaseTerm β α)
  change ottAntonsenCdf α β Θ = ξ - Real.pi⁻¹ * ottAntonsenPhaseTerm β α at hc
  rw [ottAntonsenCdf_def] at hc
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2 := congrArg (2 * Real.pi * ·)
    (by linarith : Θ / (2 * Real.pi) + Real.pi⁻¹ * ottAntonsenPhaseTerm β (Θ + α) = ξ)
  have h3 : Θ + 2 * ottAntonsenPhaseTerm β (Θ + α) = 2 * Real.pi * ξ := by
    field_simp at h2; linarith
  change Θ - 2 * Real.pi * ξ = -2 * ottAntonsenPhaseTerm β (Θ + α); linarith

/-- Uniform deviation bound $|F_{\alpha,\beta}^{-1}(\xi - \pi^{-1}A_\beta(\alpha)) - 2\pi\xi| \le
2\arctan(|\beta| / (1 - |\beta|))$ for $|\beta| < 1$. -/
theorem abs_ottAntonsenInvCdf_sub_phaseTerm_le {β : ℝ} (hβ : |β| < 1) (α ξ : ℝ) :
    |ottAntonsenInvCdf α β (ξ - Real.pi⁻¹ * ottAntonsenPhaseTerm β α) - 2 * Real.pi * ξ| ≤
      2 * Real.arctan (|β| / (1 - |β|)) := by
  rw [ottAntonsenInvCdf_sub_phaseTerm_eq hβ α ξ, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (abs_ottAntonsenPhaseTerm_le hβ _) two_pos.le

/-- Global uniform bound $|F_{\alpha,\beta}^{-1}(\xi - \pi^{-1}A_\beta(\alpha)) - 2\pi\xi| \le \pi$
for $|\beta| < 1$. -/
theorem abs_ottAntonsenInvCdf_sub_phaseTerm_le_pi {β : ℝ} (hβ : |β| < 1) (α ξ : ℝ) :
    |ottAntonsenInvCdf α β (ξ - Real.pi⁻¹ * ottAntonsenPhaseTerm β α) - 2 * Real.pi * ξ| ≤
      Real.pi :=
  (abs_ottAntonsenInvCdf_sub_phaseTerm_le hβ α ξ).trans
    (by linarith [Real.arctan_lt_pi_div_two (|β| / (1 - |β|))])

private lemma abs_phaseTerm_sub_linear_le {a b ψ q₀ C : ℝ}
    (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (hb : b ∈ Set.Ioo (-1 : ℝ) 1)
    (hC : ∀ x ∈ Set.Icc (min a b) (max a b),
      |Real.sin ψ / (1 - 2 * x * Real.cos ψ + x ^ 2) - q₀| ≤ C) :
    |(ottAntonsenPhaseTerm b ψ - ottAntonsenPhaseTerm a ψ) - q₀ * (b - a)| ≤ C * |b - a| := by
  have hsub : Set.Icc (min a b) (max a b) ⊆ Set.Ioo (-1 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hx.1, lt_of_le_of_lt hx.2 (max_lt ha.2 hb.2)⟩
  have hmvt := (convex_Icc (min a b) (max a b)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x ↦ ottAntonsenPhaseTerm x ψ - q₀ * x)
    (f' := fun x ↦ Real.sin ψ / (1 - 2 * x * Real.cos ψ + x ^ 2) - q₀)
    (fun x hx ↦ (((hasDerivAt_ottAntonsenPhaseTerm_left (abs_lt.mpr (hsub hx)) ψ).fun_sub
      (((hasDerivAt_id x).const_mul q₀).congr_deriv (mul_one _)))).hasDerivWithinAt)
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hC x hx)
    ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  simpa only [Real.norm_eq_abs, show (ottAntonsenPhaseTerm b ψ - q₀ * b) -
    (ottAntonsenPhaseTerm a ψ - q₀ * a) =
      (ottAntonsenPhaseTerm b ψ - ottAntonsenPhaseTerm a ψ) - q₀ * (b - a) by ring] using hmvt

/-- Time derivative of $s \mapsto F_{\alpha(s), \beta(s)}^{-1}(c_0 - \pi^{-1}
\mathrm{ottAntonsenPhaseTerm}(\beta(s), \alpha(s)))$ along differentiable parameter curves
$(\alpha(s), \beta(s))$ with $|\beta(t)| < 1$. -/
theorem hasDerivAt_ottAntonsenInvCdf_shifted {α β : ℝ → ℝ} {α' β' t : ℝ} (c₀ : ℝ)
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) (hβt : |β t| < 1) :
    HasDerivAt
      (fun s ↦ ottAntonsenInvCdf (α s) (β s) (c₀ - Real.pi⁻¹ * ottAntonsenPhaseTerm (β s) (α s)))
      ((-2 / (1 - β t ^ 2)) *
        ((β t * Real.cos (α t +
            ottAntonsenInvCdf (α t) (β t) (c₀ - Real.pi⁻¹ * ottAntonsenPhaseTerm (β t) (α t))) -
            β t ^ 2) * α' +
          Real.sin (α t +
            ottAntonsenInvCdf (α t) (β t) (c₀ - Real.pi⁻¹ * ottAntonsenPhaseTerm (β t) (α t))) *
            β')) t := by
  set Θ : ℝ := ottAntonsenInvCdf (α t) (β t) (c₀ - Real.pi⁻¹ * ottAntonsenPhaseTerm (β t) (α t))
  let b : ℝ := β t
  let θ : ℝ → ℝ := fun s ↦
    ottAntonsenInvCdf (α s) (β s) (c₀ - Real.pi⁻¹ * ottAntonsenPhaseTerm (β s) (α s))
  let ψ : ℝ → ℝ := fun s ↦ θ s + α s; let Ψ : ℝ := Θ + α t; let r : ℝ := (|b| + 1) / 2
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hb_lt_r : |b| < r := by dsimp [r]; linarith
  have hev_r : ∀ᶠ s in nhds t, |β s| ≤ r :=
    ((tendsto_order.mp (continuous_abs.continuousAt.comp hβ.continuousAt).tendsto).2 r
      hb_lt_r).mono fun _ hs ↦ hs.le
  have hcdf_eq : ∀ {s : ℝ}, |β s| < 1 → ottAntonsenCdf 0 (β s) (ψ s) = c₀ + α s / (2 * Real.pi) :=
    fun {s} hs ↦ by
      have hc := ottAntonsenCdf_ottAntonsenInvCdf hs (α s)
        (c₀ - Real.pi⁻¹ * ottAntonsenPhaseTerm (β s) (α s))
      change ottAntonsenCdf (α s) (β s) (θ s) = _ at hc
      rw [ottAntonsenCdf_def] at hc
      rw [ottAntonsenCdf_def, add_zero, ottAntonsenPhaseTerm_zero_right, sub_zero]
      dsimp [ψ]; linarith [add_div (θ s) (α s) (2 * Real.pi)]
  let w : ℝ → ℝ := fun s ↦ ottAntonsenPhaseTerm (β s) (ψ s) - ottAntonsenPhaseTerm b (ψ s)
  let u : ℝ → ℝ := fun s ↦ c₀ + α s / (2 * Real.pi) - Real.pi⁻¹ * w s
  have hu_eq : ∀ᶠ s in nhds t, ottAntonsenCdf 0 b (ψ s) = u s := by
    filter_upwards [hev_r] with s hs
    have h1 := hcdf_eq (hs.trans_lt hr_lt)
    rw [ottAntonsenCdf_def] at h1; rw [ottAntonsenCdf_def]
    simp only [add_zero, ottAntonsenPhaseTerm_zero_right, sub_zero] at h1 ⊢
    dsimp [u, w]; linarith
  have hw_lip : ∀ᶠ s in nhds t, |w s| ≤ (1 / (1 - r) ^ 2) * |β s - b| := by
    filter_upwards [hev_r] with s hs
    have h := abs_phaseTerm_sub_linear_le (a := b) (b := β s) (ψ := ψ s) (q₀ := 0)
      (C := 1 / (1 - r) ^ 2) (abs_lt.mp hβt) (abs_lt.mp (hs.trans_lt hr_lt)) fun x hx ↦ by
        have hxr : |x| ≤ r := abs_le.mpr
          ⟨(le_min (abs_le.mp hb_lt_r.le).1 (abs_le.mp hs).1).trans hx.1,
            hx.2.trans (max_le (abs_le.mp hb_lt_r.le).2 (abs_le.mp hs).2)⟩
        have hD_pos : 0 < 1 - 2 * x * Real.cos (ψ s) + x ^ 2 := by
          simpa [ottAntonsenDenom] using ottAntonsenDenom_pos (hxr.trans_lt hr_lt) 0 (ψ s)
        have hD_ge : (1 - r) ^ 2 ≤ 1 - 2 * x * Real.cos (ψ s) + x ^ 2 :=
          (by nlinarith [abs_nonneg x] : (1 - r) ^ 2 ≤ (1 - |x|) ^ 2).trans
            (by simpa [ottAntonsenDenom] using one_sub_abs_sq_le_ottAntonsenDenom 0 x (ψ s))
        rw [sub_zero, abs_div, abs_of_pos hD_pos]
        exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hD_pos.le).trans
          (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (sub_pos.mpr hr_lt)) hD_ge)
    simpa only [w, zero_mul, sub_zero] using h
  have hw_tendsto : Tendsto w (nhds t) (nhds 0) := by
    have hc : Tendsto (fun s ↦ |β s - b|) (nhds t) (nhds |b - b|) :=
      continuous_abs.continuousAt.tendsto.comp (hβ.continuousAt.sub continuousAt_const).tendsto
    have hrhs : Tendsto (fun s ↦ (1 / (1 - r) ^ 2) * |β s - b|) (nhds t) (nhds 0) := by
      have h0 : (1 / (1 - r) ^ 2) * |b - b| = 0 := by simp
      rw [← h0]; exact hc.const_mul (1 / (1 - r) ^ 2)
    exact squeeze_zero_norm' (by filter_upwards [hw_lip] with s hs; simpa using hs) hrhs
  have hu_tendsto : Tendsto u (nhds t) (nhds (ottAntonsenCdf 0 b Ψ)) := by
    rw [hcdf_eq hβt]
    have h1 : Tendsto (fun s ↦ c₀ + α s / (2 * Real.pi)) (nhds t)
        (nhds (c₀ + α t / (2 * Real.pi))) := (hα.continuousAt.div_const (2 * Real.pi)).const_add c₀
    simpa [u, mul_zero, sub_zero] using h1.sub (hw_tendsto.const_mul Real.pi⁻¹)
  have hψ_cont : Tendsto ψ (nhds t) (nhds Ψ) := by
    have hcomp := (continuous_ottAntonsenInvCdf (α := 0) hβt).continuousAt.tendsto.comp hu_tendsto
    rw [ottAntonsenInvCdf_ottAntonsenCdf hβt 0 Ψ] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [hu_eq] with s hs
    dsimp only [Function.comp_apply, b] at hs ⊢; rw [← hs, ottAntonsenInvCdf_ottAntonsenCdf hβt]
  let q : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.2 / (1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2)
  let q0 : ℝ := q (b, Ψ)
  have hq_cont : ContinuousAt q (b, Ψ) :=
    ContinuousAt.div (Real.continuous_sin.continuousAt.comp continuousAt_snd) (by fun_prop)
      (by simpa [ottAntonsenDenom] using (ottAntonsenDenom_pos hβt 0 Ψ).ne')
  have hw_littleO : (fun s ↦ w s - q0 * (β s - b)) =o[nhds t] (fun s ↦ β s - b) := by
    rw [Asymptotics.isLittleO_iff]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hq_cont ε hε
    filter_upwards [hev_r, Metric.tendsto_nhds.mp hβ.continuousAt.tendsto δ hδ,
      Metric.tendsto_nhds.mp hψ_cont δ hδ] with s hs_r hs_δ hs_ψ
    simp only [Real.norm_eq_abs]
    refine abs_phaseTerm_sub_linear_le (abs_lt.mp hβt) (abs_lt.mp (hs_r.trans_lt hr_lt))
      fun x hx ↦ ?_
    rw [Real.dist_eq] at hs_δ hs_ψ
    have hxb : |x - b| < δ := by
      rcases le_total b (β s) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hx
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hs_δ
        exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · rw [min_eq_right hle, max_eq_left hle] at hx
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hs_δ
        exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact (by simpa [Real.dist_eq, q0] using
      (hball (show dist (x, ψ s) (b, Ψ) < δ by
        simpa [Prod.dist_eq, Real.dist_eq] using ⟨hxb, hs_ψ⟩)).le)
  have hw_deriv : HasDerivAt w (q0 * β') t := by
    rw [hasDerivAt_iff_isLittleO]
    have h1 := hw_littleO.trans_isBigO hβ.differentiableAt.hasFDerivAt.isBigO_sub
    have h2 : HasDerivAt (fun s ↦ q0 * (β s - b)) (q0 * β') t := (hβ.sub_const b).const_mul q0
    rw [hasDerivAt_iff_isLittleO] at h2
    exact (h1.add h2).congr_left fun s ↦ by dsimp [w, b]; ring
  have hu_deriv : HasDerivAt u (α' / (2 * Real.pi) - Real.pi⁻¹ * (q0 * β')) t :=
    ((hα.div_const (2 * Real.pi)).const_add c₀).fun_sub (hw_deriv.const_mul Real.pi⁻¹)
  have hut : u t = ottAntonsenCdf 0 b Ψ := by
    dsimp [u, w]; rw [sub_self, mul_zero, sub_zero, hcdf_eq hβt]
  have hinv_deriv : HasDerivAt (ottAntonsenInvCdf 0 b) (ottAntonsenDensity 0 b Ψ)⁻¹ (u t) := by
    have h1 := hasDerivAt_ottAntonsenInvCdf_xi (α := 0) (β := b) (ξ := ottAntonsenCdf 0 b Ψ) hβt
    rwa [ottAntonsenInvCdf_ottAntonsenCdf hβt 0 Ψ, ← hut] at h1
  have hψ_deriv : HasDerivAt ψ
      ((ottAntonsenDensity 0 b Ψ)⁻¹ * (α' / (2 * Real.pi) - Real.pi⁻¹ * (q0 * β'))) t := by
    refine (hinv_deriv.comp t hu_deriv).congr_of_eventuallyEq ?_
    filter_upwards [hu_eq] with s hs
    dsimp only [Function.comp_apply, b] at hs ⊢; rw [← hs, ottAntonsenInvCdf_ottAntonsenCdf hβt]
  change HasDerivAt θ _ t
  rw [show θ = fun s ↦ ψ s - α s by ext s; dsimp [ψ]; ring]
  refine (hψ_deriv.fun_sub hα).congr_deriv ?_
  have hD_ne : ottAntonsenDenom 0 b Ψ ≠ 0 := (ottAntonsenDenom_pos hβt 0 Ψ).ne'
  have h1b2 : 1 - b ^ 2 ≠ 0 := by
    have : b ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
    linarith
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [ottAntonsenDensity_def, show q0 = Real.sin (α t + Θ) / ottAntonsenDenom 0 b Ψ by
    dsimp [q0, q, Ψ]; rw [ottAntonsenDenom_def, zero_add, show Θ + α t = α t + Θ by ring]]
  dsimp [Ψ, b] at hD_ne h1b2 ⊢
  field_simp; rw [ottAntonsenDenom_def, zero_add, show Θ + α t = α t + Θ by ring]; ring

end Papers.arxiv_2511_03833
