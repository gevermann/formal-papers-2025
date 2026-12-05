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

public import Papers.arxiv_2506_21120.StabilityIntegrals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variation-of-Parameters `O(λ²)` Solution `v₂`

This module defines the corrected variation-of-parameters profile `variationV2`, proves that it
solves the inhomogeneous linearized ODE `\eqref{e:inhom}`, and refutes line 633's printed
`1 / (2 √2 β)` prefactor (`\eqref{e:v1c}`, lines 631–638).

## Main declarations

- `variationV2`, `variationV2_solves_ode`, `variationV2_printed_prefactor_fails_ode`: exact
  `O(λ²)` variation-of-parameters profile `v₂` solving `\eqref{e:inhom}` and refutation of
  line 633's `1 / (2 √2 β)` prefactor (`\eqref{e:v1c}`, lines 631–638).

## Source correspondence

- `Main_ArXiv.tex`, Section 5 (`\eqref{e:v1c}`, lines 630–638).

## Formalization notes

- In `Main_ArXiv.tex` `\eqref{e:v1c}` (lines 633, 634, 638), `v₂` is printed with prefactor
  `1 / (2 √2 β)` instead of `1 / (2 √2 β³)` (since `W(U₁, U₂) = 2 / β` and `β² v₂'' + ...`
  divides by `β²`) and tail `-e^{z̃ / β} / (4 √2 β)` (which actually comes from `1 / (2 √2 β³)`
  times `∫_{-∞}^∞ U₁(s) (s + α) sech(s / β) ds = β² / 2`).
-/

namespace Papers.arxiv_2506_21120

open Filter Topology MeasureTheory

public section

/-- Corrected variation-of-parameters `O(λ²)` profile `v₂` solving `\eqref{e:inhom}`. -/
@[expose] noncomputable def variationV2 (μ α a zt : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt 2 * (beta μ) ^ 3)) * prefactorU1 μ zt *
      (∫ s in a..zt, prefactorU2 μ s * ((s + α) * Real.sech (s / beta μ))) -
    (1 / (2 * Real.sqrt 2 * (beta μ) ^ 3)) * prefactorU2 μ zt *
      (∫ s in Set.Iic zt, prefactorU1 μ s * ((s + α) * Real.sech (s / beta μ)))

theorem variationV2_def (μ α a zt : ℝ) : variationV2 μ α a zt =
    (1 / (2 * Real.sqrt 2 * (beta μ) ^ 3)) * prefactorU1 μ zt *
        (∫ s in a..zt, prefactorU2 μ s * ((s + α) * Real.sech (s / beta μ))) -
      (1 / (2 * Real.sqrt 2 * (beta μ) ^ 3)) * prefactorU2 μ zt *
        (∫ s in Set.Iic zt, prefactorU1 μ s * ((s + α) * Real.sech (s / beta μ))) := rfl

private lemma diff2_u1_u2 (μ : ℝ) :
    (Differentiable ℝ (prefactorU1 μ) ∧ Differentiable ℝ (deriv (prefactorU1 μ))) ∧
    (Differentiable ℝ (prefactorU2 μ) ∧ Differentiable ℝ (deriv (prefactorU2 μ))) := by
  have hd : ContDiff ℝ 2 (fun s : ℝ ↦ s / beta μ) := contDiff_id.div_const (beta μ)
  have hu1 : ContDiff ℝ 2 (prefactorU1 μ) := by
    rw [show prefactorU1 μ = fun s ↦ (1 / 2 : ℝ) * Real.tanh (s / beta μ) * Real.sech (s / beta μ)
      from funext fun s ↦ prefactorU1_def μ s]
    exact (contDiff_const.mul (Real.contDiff_tanh.comp hd)).mul (Real.contDiff_sech.comp hd)
  have hu2 : ContDiff ℝ 2 (prefactorU2 μ) := by
    rw [show prefactorU2 μ = fun s ↦ Real.sech (s / beta μ) *
        (6 * (s / beta μ) * Real.tanh (s / beta μ) + Real.cosh (2 * (s / beta μ)) - 5)
      from funext fun s ↦ prefactorU2_def μ s]
    exact (Real.contDiff_sech.comp hd).mul ((((contDiff_const.mul hd).mul
      (Real.contDiff_tanh.comp hd)).add (Real.contDiff_cosh.comp (contDiff_const.mul hd))).sub
      contDiff_const)
  have ex : ∀ {f : ℝ → ℝ}, ContDiff ℝ 2 f → Differentiable ℝ f ∧ Differentiable ℝ (deriv f) := by
    intro f hf
    have h := (contDiff_succ_iff_deriv (𝕜 := ℝ) (F := ℝ) (n := 1)).mp
      (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f by
        simpa only [show (1 : WithTop ℕ∞) + 1 = 2 from by norm_num] using hf)
    exact ⟨h.1, h.2.2.differentiable one_ne_zero⟩
  exact ⟨ex hu1, ex hu2⟩

/-- Corrected `variationV2` solves `ℒ₀ v₂ = -(√2 / (2 β²)) (z̃ + α) sech(z̃ / β)`. -/
theorem variationV2_solves_ode {μ : ℝ} (hμ : -1 / 4 < μ) (α a zt : ℝ) :
    linearizedOp0R μ 0 (variationV2 μ α a) zt =
      -(Real.sqrt 2 / (2 * (beta μ) ^ 2)) * (zt + α) * Real.sech (zt / beta μ) := by
  obtain ⟨h1, h2⟩ := diff2_u1_u2 μ; let C := 1 / (2 * Real.sqrt 2 * (beta μ) ^ 3)
  let f1 : ℝ → ℝ := fun s ↦ prefactorU1 μ s * ((s + α) * Real.sech (s / beta μ))
  let f2 : ℝ → ℝ := fun s ↦ prefactorU2 μ s * ((s + α) * Real.sech (s / beta μ))
  let I1 : ℝ → ℝ := fun x ↦ ∫ s in Set.Iic x, f1 s; let I2 : ℝ → ℝ := fun x ↦ ∫ s in a..x, f2 s
  have hwc : Continuous (fun s : ℝ ↦ (s + α) * Real.sech (s / beta μ)) :=
    (continuous_id.add continuous_const).mul (Real.continuous_sech.comp (continuous_id.div_const _))
  have hf1c : Continuous f1 := h1.1.continuous.mul hwc; have hf2c : Continuous f2 :=
    h2.1.continuous.mul hwc
  have hI2 : ∀ s : ℝ, HasDerivAt I2 (f2 s) s := fun s ↦ intervalIntegral.integral_hasDerivAt_right
    (hf2c.intervalIntegrable a s) (hf2c.stronglyMeasurableAtFilter _ (nhds s)) hf2c.continuousAt
  have hI1 : ∀ s : ℝ, HasDerivAt I1 (f1 s) s := fun s ↦ by
    have hd := (intervalIntegral.integral_hasDerivAt_right (hf1c.intervalIntegrable 0 s)
      (hf1c.stronglyMeasurableAtFilter _ (nhds s)) hf1c.continuousAt).const_add (I1 0)
    convert hd using 1; ext x
    have hs := intervalIntegral.integral_Iic_sub_Iic (integrable_u1_mul_w1 hμ α).integrableOn
      (integrable_u1_mul_w1 hμ α).integrableOn (a := (0 : ℝ)) (b := x)
    dsimp [I1]; linarith
  have hv2_d1 : ∀ s : ℝ, HasDerivAt (variationV2 μ α a)
      (C * (deriv (prefactorU1 μ) s * I2 s - deriv (prefactorU2 μ) s * I1 s)) s := fun s ↦ by
    convert (((h1.1.differentiableAt.hasDerivAt).const_mul C).mul (hI2 s)).sub
      (((h2.1.differentiableAt.hasDerivAt).const_mul C).mul (hI1 s)) using 1
    · ext x; simp [variationV2_def, C, I1, I2, f1, f2]
    · dsimp [f1, f2]; ring
  have hv2_d2 : deriv (deriv (variationV2 μ α a)) zt =
      C * (deriv (deriv (prefactorU1 μ)) zt * I2 zt + deriv (prefactorU1 μ) zt * f2 zt -
        (deriv (deriv (prefactorU2 μ)) zt * I1 zt + deriv (prefactorU2 μ) zt * f1 zt)) := by
    rw [show deriv (variationV2 μ α a) = fun s ↦
      C * (deriv (prefactorU1 μ) s * I2 s - deriv (prefactorU2 μ) s * I1 s) from
      funext fun s ↦ (hv2_d1 s).deriv]
    exact ((((h1.2.differentiableAt.hasDerivAt).mul (hI2 zt)).sub
      ((h2.2.differentiableAt.hasDerivAt).mul (hI1 zt))).const_mul C).deriv.trans (by ring)
  rw [linearizedOp0R_def, hv2_d2, variationV2_def, q0R_def]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [show (Real.sqrt 2 * Real.sech ((zt - 0) / beta μ)) ^ 2 =
      2 * (Real.sech (zt / beta μ)) ^ 2 by rw [sub_zero, mul_pow, hsq2]]
  have hb := beta_ne_zero hμ; have hrt2 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have hU1 := prefactorU1_solves_ode hμ zt; have hU2 := prefactorU2_solves_ode hμ zt
  have hW := prefactorU1_U2_wronskian hμ zt
  change (beta μ) ^ 2 * (C * _) + (3 * (2 * Real.sech (zt / beta μ) ^ 2) - 1) *
    (C * prefactorU1 μ zt * I2 zt - C * prefactorU2 μ zt * I1 zt) = _
  trans -(beta μ) ^ 2 * C * ((zt + α) * Real.sech (zt / beta μ)) * (2 / beta μ)
  · dsimp [f1, f2]; linear_combination C * I2 zt * hU1 - C * I1 zt * hU2 -
      (beta μ) ^ 2 * C * ((zt + α) * Real.sech (zt / beta μ)) * hW
  · dsimp [C]; field_simp; rw [hsq2]

/-- Refutation of line 633's prefactor `1 / (2 √2 β)` at `μ = 3 / 4`, `α = 1`, `a = z̃ = 0`. -/
theorem variationV2_printed_prefactor_fails_ode :
    let μ : ℝ := 3 / 4
    let printedV2 : ℝ → ℝ := fun zt ↦
      (1 / (2 * Real.sqrt 2 * beta μ)) * prefactorU1 μ zt *
          (∫ s in (0 : ℝ)..zt, prefactorU2 μ s * ((s + 1) * Real.sech (s / beta μ))) -
        (1 / (2 * Real.sqrt 2 * beta μ)) * prefactorU2 μ zt *
          (∫ s in Set.Iic zt, prefactorU1 μ s * ((s + 1) * Real.sech (s / beta μ)))
    linearizedOp0R μ 0 printedV2 0 ≠
      -(Real.sqrt 2 / (2 * (beta μ) ^ 2)) * ((0 : ℝ) + 1) * Real.sech ((0 : ℝ) / beta μ) := by
  intro μ printedV2; have hμ : -1 / 4 < μ := by norm_num [μ]
  have hb : beta μ = 2 := by
    rw [beta_def, show 1 + 4 * μ = 2 ^ 2 by norm_num [μ], Real.sqrt_sq (by norm_num)]
  have hscaled : printedV2 = fun zt ↦ (beta μ) ^ 2 * variationV2 μ 1 0 zt := by
    ext zt; simp only [printedV2, variationV2_def]; rw [hb]; ring
  have hlin : linearizedOp0R μ 0 printedV2 0 =
      (beta μ) ^ 2 * linearizedOp0R μ 0 (variationV2 μ 1 0) 0 := by
    have hd1 : deriv printedV2 = fun zt ↦ (beta μ) ^ 2 * deriv (variationV2 μ 1 0) zt := by
      ext zt; rw [hscaled]; exact deriv_const_mul_field _
    rw [linearizedOp0R_def, linearizedOp0R_def, hd1, deriv_const_mul_field, hscaled]; ring
  rw [hlin, variationV2_solves_ode hμ 1 0 0, hb]; norm_num [Real.sech_zero]

end

end Papers.arxiv_2506_21120
