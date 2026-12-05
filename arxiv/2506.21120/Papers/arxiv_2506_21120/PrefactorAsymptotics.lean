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

public import Papers.arxiv_2506_21120.SolitonExpansion
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prefactor ODE Solutions, Wronskian, and Far-Field Tail Asymptotics

This module formalizes the late-order prefactor ODE `\eqref{e:Uode}`, its two fundamental
solutions `U₁, U₂` (`\eqref{e:U2}`), their constant Wronskian `W(U₁, U₂) = 2 / β`, their
far-field exponential limits `U₁(z̃) ~ e^{-z̃/β}` and `U₂(z̃) ~ e^{z̃/β}`, and the
determination of `γ = 4` (for `χ₁`) and `γ = 1` (for `χ₂`) from Section 3.1 of Lustri,
Aniceto, and Kevrekidis (`arXiv:2506.21120v1`).

## Main declarations

- `prefactorU1`, `prefactorU2`, `prefactorU1_solves_ode`, `prefactorU2_solves_ode`: exact
  fundamental pair solving `β² U'' + (6 sech²(z̃ / β) - 1) U = 0` (`\eqref{e:Uode}`–
  `\eqref{e:U2}`, lines 303–309).
- `prefactorU1_U2_wronskian`: constant Wronskian `U₁ U₂' - U₁' U₂ = 2 / β`.
- `prefactorU1_tendsto_asymptotic_atTop`, `prefactorU2_tendsto_asymptotic_atTop`: far-field
  limits `U₁(z̃) ~ e^{-z̃/β}` and `U₂(z̃) ~ e^{z̃/β}` as `z̃ → +∞` (line 311).
- `prefactorU1C`, `prefactorU2C`, `prefactorU1C_ofReal`, `prefactorU2C_ofReal`: complex analytic
  continuations of `U₁` and `U₂`.
- `MatchesLeadingSingularityOrder`, `singulantPowerGamma_chi1_eq_four`,
  `singulantPowerGamma_chi2_eq_one`: `γ = 4` (`χ₁`, cubic `U`) and `γ = 1` (`χ₂`, constant `U`).

## Source correspondence

- `Main_ArXiv.tex`, Section 3.1 (`\eqref{e:Uode}`–line 335,
  lines 301–335).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology

public section

/-- First fundamental solution `U₁(z̃) = (1 / 2) tanh(z̃ / β) sech(z̃ / β)` of `\eqref{e:Uode}`
(line 308). -/
noncomputable def prefactorU1 (μ zt : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.tanh (zt / beta μ) * Real.sech (zt / beta μ)

/-- Second fundamental solution
`U₂(z̃) = sech(z̃ / β) (6 (z̃ / β) tanh(z̃ / β) + cosh(2 z̃ / β) - 5)` of `\eqref{e:Uode}`
(`\eqref{e:U2}`, line 309). -/
noncomputable def prefactorU2 (μ zt : ℝ) : ℝ :=
  Real.sech (zt / beta μ) *
    (6 * (zt / beta μ) * Real.tanh (zt / beta μ) + Real.cosh (2 * (zt / beta μ)) - 5)

/-- Complex analytic continuation of `prefactorU1`. -/
noncomputable def prefactorU1C (μ : ℝ) (zt : ℂ) : ℂ :=
  (1 / 2 : ℂ) * Complex.tanh (zt / (beta μ : ℂ)) * Complex.sech (zt / (beta μ : ℂ))

/-- Complex analytic continuation of `prefactorU2`. -/
noncomputable def prefactorU2C (μ : ℝ) (zt : ℂ) : ℂ :=
  Complex.sech (zt / (beta μ : ℂ)) *
    (6 * (zt / (beta μ : ℂ)) * Complex.tanh (zt / (beta μ : ℂ)) +
      Complex.cosh (2 * (zt / (beta μ : ℂ))) - 5)

/-- Leading-singularity exponent balance `(d_U : ℝ) - γ = -1` matching `q_j` at `j = 0` with
the simple pole of `q₀` (`\eqref{e:localansatz}`, lines 323–334). -/
def MatchesLeadingSingularityOrder (dU : ℤ) (γ : ℝ) : Prop :=
  (dU : ℝ) - γ = -1

theorem prefactorU1_def (μ zt : ℝ) :
    prefactorU1 μ zt = (1 / 2 : ℝ) * Real.tanh (zt / beta μ) * Real.sech (zt / beta μ) := by
  rfl

theorem prefactorU2_def (μ zt : ℝ) :
    prefactorU2 μ zt = Real.sech (zt / beta μ) *
      (6 * (zt / beta μ) * Real.tanh (zt / beta μ) + Real.cosh (2 * (zt / beta μ)) - 5) := by
  rfl

theorem prefactorU1C_def (μ : ℝ) (zt : ℂ) :
    prefactorU1C μ zt =
      (1 / 2 : ℂ) * Complex.tanh (zt / (beta μ : ℂ)) * Complex.sech (zt / (beta μ : ℂ)) := by
  rfl

theorem prefactorU2C_def (μ : ℝ) (zt : ℂ) :
    prefactorU2C μ zt = Complex.sech (zt / (beta μ : ℂ)) *
      (6 * (zt / (beta μ : ℂ)) * Complex.tanh (zt / (beta μ : ℂ)) +
        Complex.cosh (2 * (zt / (beta μ : ℂ))) - 5) := by
  rfl

theorem prefactorU1C_ofReal (μ zt : ℝ) :
    prefactorU1C μ (zt : ℂ) = (prefactorU1 μ zt : ℂ) := by
  rw [prefactorU1C_def, prefactorU1_def]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_tanh, Complex.ofReal_sech]
  push_cast
  ring

theorem prefactorU2C_ofReal (μ zt : ℝ) :
    prefactorU2C μ (zt : ℂ) = (prefactorU2 μ zt : ℂ) := by
  rw [prefactorU2C_def, prefactorU2_def]
  rw [Complex.ofReal_mul, Complex.ofReal_sech, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_tanh, Complex.ofReal_cosh]
  push_cast
  ring

theorem matchesLeadingSingularityOrder_iff (dU : ℤ) (γ : ℝ) :
    MatchesLeadingSingularityOrder dU γ ↔ γ = (dU : ℝ) + 1 := by
  rw [MatchesLeadingSingularityOrder]
  constructor <;> intro h <;> linarith

/-- For `χ₁` (`U(z̃) ~ Λ₁ (z̃ - z_s)³`), matching `j = 0` with `1 / Δ` gives `γ = 4` (line 326). -/
theorem singulantPowerGamma_chi1_eq_four (γ : ℝ) :
    MatchesLeadingSingularityOrder 3 γ ↔ γ = 4 := by
  rw [matchesLeadingSingularityOrder_iff]
  norm_num

/-- For `χ₂` (`U` constant, order `0`), matching `j = 0` with `1 / Δ` gives `γ = 1` (line 334). -/
theorem singulantPowerGamma_chi2_eq_one (γ : ℝ) :
    MatchesLeadingSingularityOrder 0 γ ↔ γ = 1 := by
  rw [matchesLeadingSingularityOrder_iff]
  norm_num

private noncomputable def u1Prof (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.tanh u * Real.sech u

private noncomputable def u2Prof (u : ℝ) : ℝ :=
  Real.sech u * (6 * u * Real.tanh u + Real.cosh (2 * u) - 5)

private lemma u2Prof_eq_sech_cosh (u : ℝ) :
    u2Prof u = 6 * (u * (Real.sech u * Real.tanh u)) + 2 * Real.cosh u - 6 * Real.sech u := by
  rw [u2Prof]
  have hcosh2 : Real.cosh (2 * u) = 2 * (Real.cosh u) ^ 2 - 1 := by
    rw [two_mul, Real.cosh_add, ← sq, ← sq]
    linarith [Real.cosh_sq_sub_sinh_sq u]
  have hc_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  rw [hcosh2, Real.sech_def]
  field_simp
  ring

private lemma hasDerivAt_u1Prof (u : ℝ) :
    HasDerivAt u1Prof ((Real.sech u) ^ 3 - (1 / 2 : ℝ) * Real.sech u) u := by
  have hfun : u1Prof = fun s : ℝ ↦ (1 / 2 : ℝ) * (Real.sech s * Real.tanh s) := by
    ext s; simp only [u1Prof, one_div]; ring
  rw [hfun]
  convert (hasDerivAt_sech_mul_tanh u).const_mul (1 / 2 : ℝ) using 1
  ring

private lemma hasDerivAt_sech_pow_three (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sech s) ^ 3) (-3 * (Real.sech u) ^ 3 * Real.tanh u) u := by
  convert (Real.hasDerivAt_sech u).pow 3 using 1
  ring

private lemma hasDerivAt_deriv_u1Prof (u : ℝ) :
    HasDerivAt (deriv u1Prof)
      (-3 * (Real.sech u) ^ 3 * Real.tanh u + (1 / 2 : ℝ) * (Real.sech u * Real.tanh u)) u := by
  have hfun : deriv u1Prof = fun s : ℝ ↦ (Real.sech s) ^ 3 - (1 / 2 : ℝ) * Real.sech s := by
    ext s; exact (hasDerivAt_u1Prof s).deriv
  rw [hfun]
  convert (hasDerivAt_sech_pow_three u).sub ((Real.hasDerivAt_sech u).const_mul (1 / 2 : ℝ))
    using 1
  ring

private lemma hasDerivAt_u2Prof (u : ℝ) :
    HasDerivAt u2Prof
      (12 * (Real.sech u * Real.tanh u) +
        6 * (u * (2 * (Real.sech u) ^ 3 - Real.sech u)) + 2 * Real.sinh u) u := by
  have hfun : u2Prof = fun s : ℝ ↦
      6 * (s * (Real.sech s * Real.tanh s)) + 2 * Real.cosh s - 6 * Real.sech s := by
    ext s; rw [u2Prof_eq_sech_cosh]
  rw [hfun]
  have h1 := ((hasDerivAt_id u).mul (hasDerivAt_sech_mul_tanh u)).const_mul 6
  have h2 := (Real.hasDerivAt_cosh u).const_mul 2
  have h3 := (Real.hasDerivAt_sech u).const_mul 6
  convert (h1.add h2).sub h3 using 1
  · ext s; simp [Pi.add_apply, Pi.sub_apply]
  · dsimp; ring

private lemma hasDerivAt_deriv_u2Prof (u : ℝ) :
    HasDerivAt (deriv u2Prof)
      (12 * (2 * (Real.sech u) ^ 3 - Real.sech u) +
        6 * ((2 * (Real.sech u) ^ 3 - Real.sech u) +
          u * (2 * (-3 * (Real.sech u) ^ 3 * Real.tanh u) -
            (-(Real.sech u * Real.tanh u)))) +
        2 * Real.cosh u) u := by
  have hfun : deriv u2Prof = fun s : ℝ ↦
      12 * (Real.sech s * Real.tanh s) +
        6 * (s * (2 * (Real.sech s) ^ 3 - Real.sech s)) + 2 * Real.sinh s := by
    ext s
    exact (hasDerivAt_u2Prof s).deriv
  rw [hfun]
  have h1 := (hasDerivAt_sech_mul_tanh u).const_mul 12
  have hlin := (hasDerivAt_id u).mul
    ((hasDerivAt_sech_pow_three u).const_mul 2 |>.sub (Real.hasDerivAt_sech u))
  have h2 := hlin.const_mul 6
  have h3 := (Real.hasDerivAt_sinh u).const_mul 2
  convert (h1.add h2).add h3 using 1
  · ext s; simp [Pi.add_apply, Pi.sub_apply]
  · dsimp; ring

private lemma u1Prof_ode (u : ℝ) :
    deriv (deriv u1Prof) u + (6 * (Real.sech u) ^ 2 - 1) * u1Prof u = 0 := by
  rw [(hasDerivAt_deriv_u1Prof u).deriv, u1Prof]
  ring

private lemma u2Prof_ode (u : ℝ) :
    deriv (deriv u2Prof) u + (6 * (Real.sech u) ^ 2 - 1) * u2Prof u = 0 := by
  rw [(hasDerivAt_deriv_u2Prof u).deriv, u2Prof_eq_sech_cosh]
  have hsec_ch : Real.sech u * Real.cosh u = 1 := by
    rw [Real.sech_def]
    exact inv_mul_cancel₀ (Real.cosh_pos u).ne'
  ring_nf
  rw [show Real.sech u ^ 2 * Real.cosh u = Real.sech u * (Real.sech u * Real.cosh u) by ring,
    hsec_ch]
  ring

private lemma u1_u2_wronskian_prof (u : ℝ) :
    u1Prof u * deriv u2Prof u - deriv u1Prof u * u2Prof u = 2 := by
  rw [(hasDerivAt_u1Prof u).deriv, (hasDerivAt_u2Prof u).deriv, u1Prof, u2Prof_eq_sech_cosh]
  have hsh_ch : Real.sinh u = Real.tanh u * Real.cosh u := by
    rw [Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos u).ne']
  have hsec_ch : Real.sech u * Real.cosh u = 1 := by
    rw [Real.sech_def]
    exact inv_mul_cancel₀ (Real.cosh_pos u).ne'
  have htanh2 : (Real.tanh u) ^ 2 = 1 - (Real.sech u) ^ 2 := by
    linarith [Real.one_sub_tanh_sq_eq_sech_sq u]
  rw [hsh_ch]
  ring_nf
  rw [show Real.sech u ^ 3 * Real.cosh u = Real.sech u ^ 2 * (Real.sech u * Real.cosh u) by ring,
    mul_assoc (Real.tanh u ^ 2) (Real.sech u) (Real.cosh u), hsec_ch, htanh2]
  ring

private lemma hasDerivAt_div_beta (b z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / b) b⁻¹ z := by
  simpa [div_eq_mul_inv] using (hasDerivAt_id z).mul_const b⁻¹

/-- `U₁` solves the prefactor ODE `β² U'' + (6 sech²(z̃ / β) - 1) U = 0`
(`\eqref{e:Uode}`, line 303). -/
theorem prefactorU1_solves_ode {μ : ℝ} (hμ : -1 / 4 < μ) (zt : ℝ) :
    (beta μ) ^ 2 * deriv (deriv (prefactorU1 μ)) zt +
      (6 * (Real.sech (zt / beta μ)) ^ 2 - 1) * prefactorU1 μ zt = 0 := by
  let b := beta μ
  have hb : b ≠ 0 := beta_ne_zero hμ
  have hfun : prefactorU1 μ = fun s ↦ u1Prof (s / b) := by
    ext s; simp [prefactorU1_def, u1Prof, b]
  have hd1 : deriv (prefactorU1 μ) = fun s ↦ b⁻¹ * deriv u1Prof (s / b) := by
    rw [hfun]
    ext s
    have hd := (hasDerivAt_u1Prof (s / b)).comp s (hasDerivAt_div_beta b s)
    rw [← (hasDerivAt_u1Prof (s / b)).deriv] at hd
    exact hd.deriv.trans (mul_comm _ _)
  have hd2 : deriv (deriv (prefactorU1 μ)) zt =
      b⁻¹ ^ 2 * deriv (deriv u1Prof) (zt / b) := by
    rw [hd1]
    have hd := ((hasDerivAt_deriv_u1Prof (zt / b)).comp zt
      (hasDerivAt_div_beta b zt)).const_mul b⁻¹
    rw [← (hasDerivAt_deriv_u1Prof (zt / b)).deriv] at hd
    exact hd.deriv.trans (by ring)
  rw [hd2, prefactorU1_def]
  have hprof := u1Prof_ode (zt / b)
  change b ^ 2 * (b⁻¹ ^ 2 * deriv (deriv u1Prof) (zt / b)) +
    (6 * (Real.sech (zt / b)) ^ 2 - 1) * u1Prof (zt / b) = 0
  have hbb : b ^ 2 * b⁻¹ ^ 2 = 1 := by field_simp
  linear_combination hprof + deriv (deriv u1Prof) (zt / b) * hbb

/-- `U₂` solves the prefactor ODE `β² U'' + (6 sech²(z̃ / β) - 1) U = 0`
(`\eqref{e:Uode}`, line 303). -/
theorem prefactorU2_solves_ode {μ : ℝ} (hμ : -1 / 4 < μ) (zt : ℝ) :
    (beta μ) ^ 2 * deriv (deriv (prefactorU2 μ)) zt +
      (6 * (Real.sech (zt / beta μ)) ^ 2 - 1) * prefactorU2 μ zt = 0 := by
  let b := beta μ
  have hb : b ≠ 0 := beta_ne_zero hμ
  have hfun : prefactorU2 μ = fun s ↦ u2Prof (s / b) := by
    ext s; simp [prefactorU2_def, u2Prof, b]
  have hd1 : deriv (prefactorU2 μ) = fun s ↦ b⁻¹ * deriv u2Prof (s / b) := by
    rw [hfun]
    ext s
    have hd := (hasDerivAt_u2Prof (s / b)).comp s (hasDerivAt_div_beta b s)
    rw [← (hasDerivAt_u2Prof (s / b)).deriv] at hd
    exact hd.deriv.trans (mul_comm _ _)
  have hd2 : deriv (deriv (prefactorU2 μ)) zt =
      b⁻¹ ^ 2 * deriv (deriv u2Prof) (zt / b) := by
    rw [hd1]
    have hd := ((hasDerivAt_deriv_u2Prof (zt / b)).comp zt
      (hasDerivAt_div_beta b zt)).const_mul b⁻¹
    rw [← (hasDerivAt_deriv_u2Prof (zt / b)).deriv] at hd
    exact hd.deriv.trans (by ring)
  rw [hd2, prefactorU2_def]
  have hprof := u2Prof_ode (zt / b)
  change b ^ 2 * (b⁻¹ ^ 2 * deriv (deriv u2Prof) (zt / b)) +
    (6 * (Real.sech (zt / b)) ^ 2 - 1) * u2Prof (zt / b) = 0
  have hbb : b ^ 2 * b⁻¹ ^ 2 = 1 := by field_simp
  linear_combination hprof + deriv (deriv u2Prof) (zt / b) * hbb

/-- Constant Wronskian `W(U₁, U₂) = U₁ U₂' - U₁' U₂ = 2 / β` for all `μ > -1 / 4`. -/
theorem prefactorU1_U2_wronskian {μ : ℝ} (hμ : -1 / 4 < μ) (zt : ℝ) :
    prefactorU1 μ zt * deriv (prefactorU2 μ) zt -
      deriv (prefactorU1 μ) zt * prefactorU2 μ zt = 2 / beta μ := by
  let b := beta μ
  have hb : b ≠ 0 := beta_ne_zero hμ
  have h1eq : prefactorU1 μ = fun s ↦ u1Prof (s / b) := by
    ext s; simp [prefactorU1_def, u1Prof, b]
  have h2eq : prefactorU2 μ = fun s ↦ u2Prof (s / b) := by
    ext s; simp [prefactorU2_def, u2Prof, b]
  have hd1 : deriv (prefactorU1 μ) zt = b⁻¹ * deriv u1Prof (zt / b) := by
    rw [h1eq]
    have hd := (hasDerivAt_u1Prof (zt / b)).comp zt (hasDerivAt_div_beta b zt)
    rw [← (hasDerivAt_u1Prof (zt / b)).deriv] at hd
    exact hd.deriv.trans (mul_comm _ _)
  have hd2 : deriv (prefactorU2 μ) zt = b⁻¹ * deriv u2Prof (zt / b) := by
    rw [h2eq]
    have hd := (hasDerivAt_u2Prof (zt / b)).comp zt (hasDerivAt_div_beta b zt)
    rw [← (hasDerivAt_u2Prof (zt / b)).deriv] at hd
    exact hd.deriv.trans (mul_comm _ _)
  rw [hd1, hd2, h1eq, h2eq]
  have hw := u1_u2_wronskian_prof (zt / b)
  calc
    u1Prof (zt / b) * (b⁻¹ * deriv u2Prof (zt / b)) -
        b⁻¹ * deriv u1Prof (zt / b) * u2Prof (zt / b) =
      b⁻¹ * (u1Prof (zt / b) * deriv u2Prof (zt / b) -
        deriv u1Prof (zt / b) * u2Prof (zt / b)) := by ring
    _ = b⁻¹ * 2 := by rw [hw]
    _ = 2 / b := by ring

private lemma tendsto_tanh_atTop :
    Tendsto Real.tanh atTop (nhds 1) := by
  have hneg2 : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
  have hident : ∀ u : ℝ, Real.tanh u = (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)) := by
    intro u
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_ne : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have h2 : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h2, Real.exp_neg]
    have hden1 : (Real.exp u + (Real.exp u)⁻¹) / 2 ≠ 0 := by positivity
    have hden2 : 1 + (Real.exp u)⁻¹ * (Real.exp u)⁻¹ ≠ 0 := by positivity
    field_simp
  change Tendsto (fun u : ℝ ↦ Real.tanh u) atTop (nhds 1)
  simp_rw [hident]
  have hnum : Tendsto (fun u : ℝ ↦ 1 - Real.exp (-2 * u)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hneg2
  have hden : Tendsto (fun u : ℝ ↦ 1 + Real.exp (-2 * u)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hneg2
  have hdiv : Tendsto (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / (1 + Real.exp (-2 * u)))
      atTop (nhds (1 / 1)) :=
    hnum.div hden one_ne_zero
  simpa using hdiv

private lemma tendsto_sech_div_two_exp_neg_atTop :
    Tendsto (fun u : ℝ ↦ Real.sech u / (2 * Real.exp (-u))) atTop (nhds 1) := by
  have hneg2 : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
  have hident : ∀ u : ℝ, Real.sech u / (2 * Real.exp (-u)) = 1 / (1 + Real.exp (-2 * u)) := by
    intro u
    rw [Real.sech_def, Real.cosh_eq]
    have hexp_ne : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have h2 : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h2, Real.exp_neg]
    have hden1 : (Real.exp u + (Real.exp u)⁻¹) / 2 ≠ 0 := by positivity
    have hden2 : 1 + (Real.exp u)⁻¹ * (Real.exp u)⁻¹ ≠ 0 := by positivity
    field_simp
  simp_rw [hident]
  have hden : Tendsto (fun u : ℝ ↦ 1 + Real.exp (-2 * u)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hneg2
  have hdiv : Tendsto (fun u : ℝ ↦ 1 / (1 + Real.exp (-2 * u))) atTop (nhds (1 / 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
  simpa using hdiv

private lemma tendsto_mul_exp_neg_atTop :
    Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (nhds 0) := by
  simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1

/-- Far-field decay `U₁(z̃) ~ e^{-z̃ / β}` as `z̃ → +∞` (line 311). -/
theorem prefactorU1_tendsto_asymptotic_atTop {μ : ℝ} (hμ : -1 / 4 < μ) :
    Tendsto (fun zt : ℝ ↦ prefactorU1 μ zt / Real.exp (-(zt / beta μ))) atTop (nhds 1) := by
  have hb : 0 < beta μ := beta_pos hμ
  have harg : Tendsto (fun zt : ℝ ↦ zt / beta μ) atTop atTop :=
    tendsto_id.atTop_div_const hb
  have hlim_u : Tendsto (fun u : ℝ ↦ u1Prof u / Real.exp (-u)) atTop (nhds 1) := by
    have hmul : Tendsto
        (fun u : ℝ ↦ Real.tanh u * (Real.sech u / (2 * Real.exp (-u)))) atTop (nhds 1) := by
      simpa using tendsto_tanh_atTop.mul tendsto_sech_div_two_exp_neg_atTop
    convert hmul using 1
    ext u
    simp only [u1Prof, one_div]
    ring
  simp_rw [show ∀ zt : ℝ, prefactorU1 μ zt / Real.exp (-(zt / beta μ)) =
      u1Prof (zt / beta μ) / Real.exp (-(zt / beta μ)) from fun _ ↦ rfl]
  exact hlim_u.comp harg

/-- Far-field exponential growth `U₂(z̃) ~ e^{z̃ / β}` as `z̃ → +∞` (line 311). -/
theorem prefactorU2_tendsto_asymptotic_atTop {μ : ℝ} (hμ : -1 / 4 < μ) :
    Tendsto (fun zt : ℝ ↦ prefactorU2 μ zt / Real.exp (zt / beta μ)) atTop (nhds 1) := by
  have hb : 0 < beta μ := beta_pos hμ
  have harg : Tendsto (fun zt : ℝ ↦ zt / beta μ) atTop atTop :=
    tendsto_id.atTop_div_const hb
  have hneg2 : Tendsto (fun u : ℝ ↦ Real.exp (-2 * u)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0) tendsto_id)
  have hneg4 : Tendsto (fun u : ℝ ↦ Real.exp (-4 * u)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0) tendsto_id)
  have hlim_u : Tendsto (fun u : ℝ ↦ u2Prof u / Real.exp u) atTop (nhds 1) := by
    have hident : ∀ u : ℝ, u2Prof u / Real.exp u =
        (2 / (1 + Real.exp (-2 * u))) *
          ((6 * (u * Real.exp (-2 * u)) * Real.tanh u - 5 * Real.exp (-2 * u)) +
            (1 + Real.exp (-4 * u)) / 2) := by
      intro u
      rw [u2Prof, Real.sech_def, Real.cosh_eq, Real.cosh_eq]
      have hexp_ne : Real.exp u ≠ 0 := Real.exp_ne_zero u
      have hm2a : Real.exp (-2 * u) = (Real.exp u)⁻¹ ^ 2 := by
        rw [show (-2 : ℝ) * u = (-u) + (-u) by ring, Real.exp_add, Real.exp_neg, sq]
      have hm2b : Real.exp (-(2 * u)) = (Real.exp u)⁻¹ ^ 2 := by
        rw [show -(2 * u) = (-2 : ℝ) * u by ring, hm2a]
      have hm4 : Real.exp (-4 * u) = (Real.exp u)⁻¹ ^ 4 := by
        rw [show (-4 : ℝ) * u = ((-u) + (-u)) + ((-u) + (-u)) by ring, Real.exp_add, Real.exp_add,
          Real.exp_neg]
        ring
      have h2u : Real.exp (2 * u) = (Real.exp u) ^ 2 := by
        rw [two_mul, Real.exp_add, sq]
      rw [hm2b, hm2a, hm4, h2u, Real.exp_neg]
      have hden1 : (Real.exp u + (Real.exp u)⁻¹) / 2 ≠ 0 := by positivity
      have hden2 : 1 + (Real.exp u)⁻¹ ^ 2 ≠ 0 := by positivity
      field_simp
      ring
    simp_rw [hident]
    have h2u_exp : Tendsto (fun u : ℝ ↦ u * Real.exp (-2 * u)) atTop (nhds 0) := by
      have hsub : Tendsto (fun u : ℝ ↦ (2 * u) * Real.exp (-(2 * u))) atTop (nhds 0) :=
        tendsto_mul_exp_neg_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
      have hhalf := hsub.const_mul (1 / 2 : ℝ)
      convert hhalf using 1
      · ext u; ring_nf
      · simp
    have hf1 : Tendsto (fun u : ℝ ↦ 2 / (1 + Real.exp (-2 * u))) atTop (nhds 2) := by
      have hden : Tendsto (fun u : ℝ ↦ 1 + Real.exp (-2 * u)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add hneg2
      have hdiv : Tendsto (fun u : ℝ ↦ 2 / (1 + Real.exp (-2 * u))) atTop (nhds (2 / 1)) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div hden one_ne_zero
      simpa using hdiv
    have hf2 : Tendsto
        (fun u : ℝ ↦ (6 * (u * Real.exp (-2 * u)) * Real.tanh u - 5 * Real.exp (-2 * u)) +
          (1 + Real.exp (-4 * u)) / 2) atTop (nhds (1 / 2)) := by
      have ha : Tendsto
          (fun u : ℝ ↦ 6 * (u * Real.exp (-2 * u)) * Real.tanh u - 5 * Real.exp (-2 * u))
          atTop (nhds 0) := by
        have ht1 := ((h2u_exp.const_mul 6).mul tendsto_tanh_atTop).sub (hneg2.const_mul 5)
        simpa using ht1
      have hnum4 : Tendsto (fun u : ℝ ↦ 1 + Real.exp (-4 * u)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hneg4
      have hb' : Tendsto (fun u : ℝ ↦ (1 + Real.exp (-4 * u)) / 2) atTop (nhds (1 / 2)) :=
        hnum4.div_const 2
      simpa using ha.add hb'
    simpa using hf1.mul hf2
  simp_rw [show ∀ zt : ℝ, prefactorU2 μ zt / Real.exp (zt / beta μ) =
      u2Prof (zt / beta μ) / Real.exp (zt / beta μ) from fun _ ↦ rfl]
  exact hlim_u.comp harg

end

end Papers.arxiv_2506_21120
