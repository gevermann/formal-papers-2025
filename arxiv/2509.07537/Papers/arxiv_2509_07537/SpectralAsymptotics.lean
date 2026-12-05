module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07537.SpectralTrajectory
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# High-Frequency and Long-Horizon PSD Asymptotics

Formalizes the uniform `O(ω^(-4))` asymptotic expansions of `specCosInt` and `specSinInt` for
`α ∈ (0, 2)`, the high-frequency asymptotics of the ensemble-averaged trajectory PSD
(`thm:psd_asymptotics`) for causal and well-balanced 2D fBm as `ωtilde → ∞` (`f = ωtilde / T`)
and `f → ∞` (`ωtilde = f * T`), the long-horizon `T → ∞` dichotomy at fixed `f > 0` for
`H_j + H_k > 1` and `H_j + H_k < 1`, and genuine-process counterexample witnesses for the printed
asymptotic discrepancies, all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_07537

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

private lemma hurst_sum_mem_Ioo {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1)
    (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1) (j k : Fin 2) :
    (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) ∈ Ioo (0 : ℝ) 2 := by
  fin_cases j <;> fin_cases k <;> simp <;> constructor <;> linarith [hH₁.1, hH₁.2, hH₂.1, hH₂.2]

private lemma sin_pi_half_mul_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    0 < Real.sin (Real.pi * α / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-! ### 1. Asymptotic Leading Constants and Main Terms -/

/-- True asymptotic leading constant `Γ(α + 1) sin(π α / 2)` in the PSD high-frequency expansion. -/
noncomputable def psdAsympConst (α : ℝ) : ℝ :=
  Real.Gamma (α + 1) * Real.sin (Real.pi * α / 2)

/-- Printed asymptotic constant `Γ(α) sin(π α / 2)` from the paper's PSD asymptotics statement. -/
noncomputable def psdAsympConstPaper (α : ℝ) : ℝ :=
  Real.Gamma α * Real.sin (Real.pi * α / 2)

/-- Main high-frequency asymptotic profile for the real part of the normalized trajectory PSD. -/
noncomputable def psdRealAsympMain (α ω : ℝ) : ℝ :=
  ω ^ (-2 : ℝ) - α * Real.sin ω * ω ^ (-3 : ℝ) + psdAsympConst α * (ω ^ (-(α + 1)) -
    ((α + Real.cos ω) * Real.cot (Real.pi * α / 2) + Real.sin ω) * ω ^ (-(α + 2)))

/-- Main high-frequency asymptotic profile for the imaginary part of the normalized trajectory
PSD. -/
noncomputable def psdImagAsympMain (α ω : ℝ) : ℝ :=
  -(α * (1 + Real.cos ω)) * ω ^ (-3 : ℝ) + psdAsympConst α * (Real.cot (Real.pi * α / 2) *
    ω ^ (-(α + 1)) + (α + Real.cos ω - Real.sin ω * Real.cot (Real.pi * α / 2)) * ω ^ (-(α + 2)))

@[simp]
theorem psdAsympConst_def (α : ℝ) :
    psdAsympConst α = Real.Gamma (α + 1) * Real.sin (Real.pi * α / 2) := by rfl

@[simp]
theorem psdAsympConstPaper_def (α : ℝ) :
    psdAsympConstPaper α = Real.Gamma α * Real.sin (Real.pi * α / 2) := by rfl

theorem psdRealAsympMain_def (α : ℝ) :
    psdRealAsympMain α = fun ω ↦ ω ^ (-2 : ℝ) - α * Real.sin ω * ω ^ (-3 : ℝ) +
      psdAsympConst α * (ω ^ (-(α + 1)) -
        ((α + Real.cos ω) * Real.cot (Real.pi * α / 2) + Real.sin ω) * ω ^ (-(α + 2))) := by rfl

@[simp]
theorem psdRealAsympMain_apply (α ω : ℝ) :
    psdRealAsympMain α ω = ω ^ (-2 : ℝ) - α * Real.sin ω * ω ^ (-3 : ℝ) +
      psdAsympConst α * (ω ^ (-(α + 1)) -
        ((α + Real.cos ω) * Real.cot (Real.pi * α / 2) + Real.sin ω) * ω ^ (-(α + 2))) := by rfl

theorem psdImagAsympMain_def (α : ℝ) :
    psdImagAsympMain α = fun ω ↦ -(α * (1 + Real.cos ω)) * ω ^ (-3 : ℝ) +
      psdAsympConst α * (Real.cot (Real.pi * α / 2) * ω ^ (-(α + 1)) +
        (α + Real.cos ω - Real.sin ω * Real.cot (Real.pi * α / 2)) * ω ^ (-(α + 2))) := by rfl

@[simp]
theorem psdImagAsympMain_apply (α ω : ℝ) :
    psdImagAsympMain α ω = -(α * (1 + Real.cos ω)) * ω ^ (-3 : ℝ) +
      psdAsympConst α * (Real.cot (Real.pi * α / 2) * ω ^ (-(α + 1)) +
        (α + Real.cos ω - Real.sin ω * Real.cot (Real.pi * α / 2)) * ω ^ (-(α + 2))) := by rfl

/-- Positivity of `psdAsympConst α` for `α ∈ (0, 2)`. -/
theorem psdAsympConst_pos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) : 0 < psdAsympConst α :=
  mul_pos (Real.Gamma_pos_of_pos (by linarith)) (sin_pi_half_mul_pos hα₀ hα₂)

/-- Cancellation identity `psdAsympConst α * cot(π α / 2) = Γ(α + 1) cos(π α / 2)` for
`α ∈ (0, 2)`. -/
theorem psdAsympConst_mul_cot {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    psdAsympConst α * Real.cot (Real.pi * α / 2) =
      Real.Gamma (α + 1) * Real.cos (Real.pi * α / 2) := by
  rw [psdAsympConst_def, Real.cot_eq_cos_div_sin, mul_assoc,
    mul_div_cancel₀ _ (sin_pi_half_mul_pos hα₀ hα₂).ne']

/-! ### 2. Uniform `O(ω^(-4))` Asymptotics of `specCosInt` and `specSinInt` -/

private noncomputable def oscGammaPartial (β ω : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..ω, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (β - 1) : ℝ) : ℂ)

private noncomputable def specExpInt (α ω : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * ((x ^ α : ℝ) : ℂ)

private noncomputable def specExpApprox (α ω : ℝ) : ℂ :=
  (Real.Gamma (α + 1) : ℂ) * Complex.I *
      Complex.exp (Complex.I * ((Real.pi * α / 2 : ℝ) : ℂ)) * ((ω ^ (-(α + 1)) : ℝ) : ℂ) +
    Complex.exp (Complex.I * (ω : ℂ)) *
      (-Complex.I * ((ω⁻¹ : ℝ) : ℂ) + ((α : ℝ) : ℂ) * ((ω ^ (-2 : ℝ) : ℝ) : ℂ) +
        Complex.I * ((α * (α - 1) : ℝ) : ℂ) * ((ω ^ (-3 : ℝ) : ℝ) : ℂ))

private lemma iiOfReal {g : ℝ → ℝ} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ (g x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩

private lemma norm_exp_I_ofReal (u : ℝ) : ‖Complex.exp (Complex.I * (u : ℂ))‖ = 1 := by
  rw [show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_I_exp_rpow {γ u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.I * Complex.exp (Complex.I * (u : ℂ)) * ((u ^ γ : ℝ) : ℂ)‖ = u ^ γ := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_exp_I_ofReal, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hu _)]

private lemma ibp_tail_step {γ ω R : ℝ} (hω : 0 < ω) (hR : ω ≤ R) :
    (∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ γ : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (Complex.I * (R : ℂ)) * ((R ^ γ : ℝ) : ℂ) +
        Complex.I * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ γ : ℝ) : ℂ) +
        Complex.I * (γ : ℂ) *
          ∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (γ - 1) : ℝ) : ℂ) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ ((t ^ γ : ℝ) : ℂ)) (u' := fun t : ℝ ↦ (((γ * t ^ (γ - 1) : ℝ) : ℂ)))
    (v := fun t : ℝ ↦ -Complex.I * Complex.exp (Complex.I * (t : ℂ)))
    (v' := fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
    (fun u hu ↦ by
      rw [uIcc_of_le hR] at hu
      exact (Real.hasDerivAt_rpow_const (p := γ) (.inl (lt_of_lt_of_le hω hu.1).ne')).ofReal_comp)
    (fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I u := by
        simpa using ((hasDerivAt_id u).ofReal_comp).const_mul Complex.I
      convert h1.cexp.const_mul (-Complex.I) using 1
      linear_combination Complex.exp (Complex.I * (u : ℂ)) * Complex.I_sq)
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hR]; exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        (continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le hω hu.1).ne'))))
    (Continuous.intervalIntegrable (by fun_prop) ω R)
  rw [intervalIntegral.integral_congr fun u _ ↦ mul_comm _ _, hibp,
    show (∫ u in ω..R, (((γ * u ^ (γ - 1) : ℝ) : ℂ)) *
        (-Complex.I * Complex.exp (Complex.I * (u : ℂ)))) = -Complex.I * (γ : ℂ) *
      ∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (γ - 1) : ℝ) : ℂ) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by push_cast; ring]; ring

private lemma norm_ibp_tail_step_le {γ ω R : ℝ} (hγ : γ < 0) (hω : 0 < ω) (hR : ω ≤ R) :
    ‖∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ γ : ℝ) : ℂ)‖ ≤ 2 * ω ^ γ := by
  rw [ibp_tail_step hω hR]
  have h1 : ‖-Complex.I * Complex.exp (Complex.I * (R : ℂ)) * ((R ^ γ : ℝ) : ℂ)‖ = R ^ γ := by
    rw [show -Complex.I * Complex.exp (Complex.I * (R : ℂ)) * ((R ^ γ : ℝ) : ℂ) =
      -(Complex.I * Complex.exp (Complex.I * (R : ℂ)) * ((R ^ γ : ℝ) : ℂ)) by ring, norm_neg]
    exact norm_I_exp_rpow (hω.le.trans hR)
  have hcont : IntervalIntegrable (fun u : ℝ ↦ u ^ (γ - 1)) volume ω R :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hR]
      exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le hω hu.1).ne')
  have hint : ‖∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (γ - 1) : ℝ) : ℂ)‖ ≤
      (ω ^ γ - R ^ γ) / (-γ) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le hR
      (Filter.Eventually.of_forall fun u hu ↦ by
        rw [norm_mul, norm_exp_I_ofReal, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (lt_trans hω hu.1).le _)]) hcont).trans_eq ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ γ / γ) (fun u hu ↦ by
      rw [uIcc_of_le hR] at hu
      simpa [mul_div_cancel_left₀ _ hγ.ne] using
        (Real.hasDerivAt_rpow_const (p := γ) (.inl (lt_of_lt_of_le hω hu.1).ne')).div_const γ)
      hcont]; field_simp [hγ.ne]; ring
  have h3 : ‖Complex.I * (γ : ℂ) *
        ∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (γ - 1) : ℝ) : ℂ)‖ ≤
      ω ^ γ - R ^ γ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg hγ]
    exact (mul_le_mul_of_nonneg_left hint (by linarith)).trans_eq (mul_div_cancel₀ _ (by linarith))
  calc ‖_‖ ≤ (R ^ γ + ω ^ γ) + (ω ^ γ - R ^ γ) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq
          (by rw [h1, norm_I_exp_rpow hω.le])) h3)
    _ = 2 * ω ^ γ := by ring

private lemma oscGammaPartial_two_step {β ω : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hω : 0 < ω) :
    ‖oscGammaPartial β ω - (Complex.exp (Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)) *
        (Real.Gamma β : ℂ) -
        Complex.I * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (β - 1) : ℝ) : ℂ) +
        ((β - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (β - 2) : ℝ) : ℂ))‖ ≤
      2 * (1 - β) * (2 - β) * ω ^ (β - 3) := by
  let L : ℂ := Complex.exp (Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)) * (Real.Gamma β : ℂ)
  have htend : Tendsto (fun R : ℝ ↦
      ‖(∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (β - 1) : ℝ) : ℂ)) - L‖ +
        (R ^ (β - 1) + (1 - β) * R ^ (β - 2)) + 2 * (1 - β) * (2 - β) * ω ^ (β - 3))
      atTop (𝓝 (2 * (1 - β) * (2 - β) * ω ^ (β - 3))) := by
    have ht1 : Tendsto (fun R : ℝ ↦ R ^ (β - 1)) atTop (𝓝 0) := by
      simpa [show -(1 - β) = β - 1 by ring] using tendsto_rpow_neg_atTop (sub_pos.mpr hβ₁)
    have ht2 : Tendsto (fun R : ℝ ↦ R ^ (β - 2)) atTop (𝓝 0) := by
      simpa [show -(2 - β) = β - 2 by ring] using tendsto_rpow_neg_atTop (by linarith : 0 < 2 - β)
    simpa only [mul_zero, zero_add] using ((tendsto_iff_norm_sub_tendsto_zero.mp
      (Complex.tendsto_integral_exp_I_mul_rpow_atTop hβ₀ hβ₁)).add
      (ht1.add ((tendsto_const_nhds (x := 1 - β)).mul ht2))).add
      (tendsto_const_nhds (x := 2 * (1 - β) * (2 - β) * ω ^ (β - 3)))
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop ω] with R hR
  have hsplit : (∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (β - 1) : ℝ) : ℂ)) =
      oscGammaPartial β ω +
        ∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (β - 1) : ℝ) : ℂ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((iiOfReal (intervalIntegral.intervalIntegrable_rpow' (by linarith))).continuousOn_mul
        (Continuous.continuousOn (by fun_prop)))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hR]
        exact (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
          (Complex.continuous_ofReal.comp_continuousOn
            (continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le hω hu.1).ne'))))).symm
  have htail1 := ibp_tail_step (γ := β - 1) hω hR; have htail2 := ibp_tail_step (γ := β - 2) hω hR
  rw [show β - 1 - 1 = β - 2 by ring] at htail1; rw [show β - 2 - 1 = β - 3 by ring] at htail2
  have heq : oscGammaPartial β ω -
        (L - Complex.I * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (β - 1) : ℝ) : ℂ) +
          ((β - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (β - 2) : ℝ) : ℂ)) =
      ((∫ u in (0 : ℝ)..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (β - 1) : ℝ) : ℂ)) - L) +
        (Complex.I * Complex.exp (Complex.I * (R : ℂ)) * ((R ^ (β - 1) : ℝ) : ℂ) -
          ((β - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (R : ℂ)) * ((R ^ (β - 2) : ℝ) : ℂ)) +
        ((β - 1 : ℝ) : ℂ) * ((β - 2 : ℝ) : ℂ) *
          ∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (β - 3) : ℝ) : ℂ) := by
    rw [hsplit, htail1, htail2]
    linear_combination ((β - 1 : ℝ) : ℂ) * (Complex.exp (Complex.I * (R : ℂ)) *
      ((R ^ (β - 2) : ℝ) : ℂ) - Complex.exp (Complex.I * (ω : ℂ)) *
      ((ω ^ (β - 2) : ℝ) : ℂ) - ((β - 2 : ℝ) : ℂ) *
      (∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (β - 3) : ℝ) : ℂ))) * Complex.I_sq
  have hR2 : ‖((β - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (R : ℂ)) * ((R ^ (β - 2) : ℝ) : ℂ)‖ =
      (1 - β) * R ^ (β - 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith),
      neg_sub, norm_exp_I_ofReal, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (hω.le.trans hR) _)]
  have hrem : ‖((β - 1 : ℝ) : ℂ) * ((β - 2 : ℝ) : ℂ) *
        ∫ u in ω..R, Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (β - 3) : ℝ) : ℂ)‖ ≤
      2 * (1 - β) * (2 - β) * ω ^ (β - 3) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs,
      abs_of_neg (by linarith : β - 1 < 0), abs_of_neg (by linarith : β - 2 < 0), neg_sub, neg_sub]
    exact (mul_le_mul_of_nonneg_left (norm_ibp_tail_step_le (by linarith) hω hR)
      (mul_nonneg (by linarith) (by linarith))).trans_eq (by ring)
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_sub_le _ _).trans_eq (by rw [norm_I_exp_rpow (hω.le.trans hR), hR2])))) hrem)

private lemma oscGammaPartial_one_step {β ω : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hω : 1 ≤ ω) :
    ‖oscGammaPartial β ω - (Complex.exp (Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)) *
        (Real.Gamma β : ℂ) -
        Complex.I * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (β - 1) : ℝ) : ℂ))‖ ≤
      (2 * (1 - β) * (2 - β) + (1 - β)) * ω ^ (β - 2) := by
  have hω0 : 0 < ω := lt_of_lt_of_le zero_lt_one hω
  have hterm : ‖((β - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) *
      ((ω ^ (β - 2) : ℝ) : ℂ)‖ = (1 - β) * ω ^ (β - 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub,
      norm_exp_I_ofReal, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hω0.le _)]
  have hnn : 0 ≤ 2 * (1 - β) * (2 - β) := by nlinarith
  calc ‖oscGammaPartial β ω - _‖
      = ‖(oscGammaPartial β ω - (Complex.exp (Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)) *
            (Real.Gamma β : ℂ) -
            Complex.I * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (β - 1) : ℝ) : ℂ) +
            ((β - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (β - 2) : ℝ) : ℂ))) +
          ((β - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (β - 2) : ℝ) : ℂ)‖ := by
        congr 1; ring
    _ ≤ 2 * (1 - β) * (2 - β) * ω ^ (β - 3) + (1 - β) * ω ^ (β - 2) :=
        (norm_add_le _ _).trans (add_le_add (oscGammaPartial_two_step hβ₀ hβ₁ hω0) hterm.le)
    _ ≤ 2 * (1 - β) * (2 - β) * ω ^ (β - 2) + (1 - β) * ω ^ (β - 2) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hω (by linarith)) hnn) le_rfl
    _ = _ := by ring

private lemma specExpInt_ibp {α ω : ℝ} (hα : 0 < α) (hω : ω ≠ 0) :
    specExpInt α ω = -Complex.I * Complex.exp (Complex.I * (ω : ℂ)) / (ω : ℂ) +
      Complex.I * (α : ℂ) / (ω : ℂ) * specExpInt (α - 1) ω := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hiω : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hωc
  have hinv_I : (Complex.I * (ω : ℂ))⁻¹ = -Complex.I / (ω : ℂ) := by
    field_simp [hiω, hωc]; linear_combination Complex.I_sq
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun x : ℝ ↦ ((x ^ α : ℝ) : ℂ)) (u' := fun x : ℝ ↦ (((α * x ^ (α - 1) : ℝ) : ℂ)))
    (v := fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) / (Complex.I * (ω : ℂ)))
    (v' := fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)))
    (by rw [uIcc_of_le zero_le_one]
        exact Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_id.rpow_const fun _ _ ↦ .inr hα.le)) (by fun_prop)
    (fun x hx ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
      exact (Real.hasDerivAt_rpow_const (p := α) (.inl hx.1.ne')).ofReal_comp)
    (fun x _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (ω : ℂ) * (t : ℂ)) (Complex.I * (ω : ℂ)) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (ω : ℂ))
      convert h1.cexp.div_const (Complex.I * (ω : ℂ)) using 1
      exact (mul_div_cancel_right₀ _ hiω).symm)
    (iiOfReal ((intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (by linarith)).const_mul α))
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [Real.one_rpow, Real.zero_rpow hα.ne', Complex.ofReal_one, Complex.ofReal_zero, one_mul,
    zero_mul, sub_zero, mul_one] at hibp
  rw [specExpInt, intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _, hibp,
    show Complex.exp (Complex.I * (ω : ℂ)) / (Complex.I * (ω : ℂ)) =
      -Complex.I * Complex.exp (Complex.I * (ω : ℂ)) / (ω : ℂ) by rw [div_eq_mul_inv, hinv_I]; ring,
    show (∫ x in (0 : ℝ)..1, (((α * x ^ (α - 1) : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) / (Complex.I * (ω : ℂ)))) =
      -(Complex.I * (α : ℂ) / (ω : ℂ) * specExpInt (α - 1) ω) by
      rw [specExpInt, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [div_eq_mul_inv (Complex.exp _), hinv_I]; push_cast; ring, sub_neg_eq_add]

private lemma specExpInt_sub_one_eq {β ω : ℝ} (hβ₁ : β < 1) (hω : 0 < ω) :
    specExpInt (β - 1) ω = ((ω ^ (-β) : ℝ) : ℂ) * oscGammaPartial β ω := by
  have hsubst := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ Complex.exp (Complex.I * (u : ℂ)) * ((u ^ (β - 1) : ℝ) : ℂ)) hω.ne'
    (a := (0 : ℝ)) (b := 1)
  rw [mul_zero, mul_one, Complex.real_smul] at hsubst
  rw [show oscGammaPartial β ω = (ω : ℂ) * ∫ x in (0 : ℝ)..1,
      Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) * (((ω * x) ^ (β - 1) : ℝ) : ℂ) by
      rw [oscGammaPartial, hsubst, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hω.ne',
        Complex.ofReal_one, one_mul], ← mul_assoc, ← intervalIntegral.integral_const_mul,
          specExpInt]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [Real.zero_rpow (by linarith : β - 1 ≠ 0)]
  · rw [Real.mul_rpow hω.le hx0.le,
      show Complex.I * (ω : ℂ) * (x : ℂ) = Complex.I * ((ω * x : ℝ) : ℂ) by push_cast; ring]
    have hpow : (ω ^ (-β) * ω * ω ^ (β - 1) : ℝ) = 1 := by
      have h1 : ω ^ (-β) * ω * ω ^ (β - 1) = ω ^ (-β) * ω ^ (1 : ℝ) * ω ^ (β - 1) := by
        rw [Real.rpow_one]
      rw [h1, ← Real.rpow_add hω, ← Real.rpow_add hω, show -β + 1 + (β - 1) = 0 by ring,
        Real.rpow_zero]
    calc Complex.exp (Complex.I * ((ω * x : ℝ) : ℂ)) * ((x ^ (β - 1) : ℝ) : ℂ)
        = ((ω ^ (-β) * ω * ω ^ (β - 1) : ℝ) : ℂ) * _ := by rw [hpow, Complex.ofReal_one, one_mul]
      _ = _ := by push_cast; ring

private lemma specExpInt_eq_cos_add_I_sin {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    specExpInt α ω = (specCosInt α ω : ℂ) + Complex.I * (specSinInt α ω : ℂ) := by
  have hint (trig : ℝ → ℝ) (ht : Continuous trig) :
      IntervalIntegrable (fun x : ℝ ↦ ((trig (ω * x) * x ^ α : ℝ) : ℂ)) volume 0 1 :=
    iiOfReal (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact (ht.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (continuousOn_id.rpow_const fun _ _ ↦ .inr hα.le)))
  rw [specExpInt]
  simp_rw [show ∀ x : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (x : ℂ)) * ((x ^ α : ℝ) : ℂ) =
      ((Real.cos (ω * x) * x ^ α : ℝ) : ℂ) + Complex.I * ((Real.sin (ω * x) * x ^ α : ℝ) : ℂ) by
    intro x
    rw [show Complex.I * (ω : ℂ) * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring]
  rw [intervalIntegral.integral_add (hint Real.cos Real.continuous_cos)
      ((hint Real.sin Real.continuous_sin).const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, specCosInt_apply, specSinInt_apply]

private lemma specExpApprox_re_im {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (ω : ℝ) :
    (specExpApprox α ω).re = -psdAsympConst α * ω ^ (-(α + 1)) + Real.sin ω * ω⁻¹ +
        α * Real.cos ω * ω ^ (-2 : ℝ) - α * (α - 1) * Real.sin ω * ω ^ (-3 : ℝ) ∧
    (specExpApprox α ω).im = psdAsympConst α * Real.cot (Real.pi * α / 2) * ω ^ (-(α + 1)) -
        Real.cos ω * ω⁻¹ + α * Real.sin ω * ω ^ (-2 : ℝ) +
        α * (α - 1) * Real.cos ω * ω ^ (-3 : ℝ) := by
  rw [specExpApprox, psdAsympConst_mul_cot hα₀ hα₂, psdAsympConst_def,
    show Complex.I * ((Real.pi * α / 2 : ℝ) : ℂ) = ((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I by ring,
    show Complex.I * (ω : ℂ) = (ω : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  constructor <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im] <;> ring

private lemma specExpInt_one_eq {ω : ℝ} (hω : 0 < ω) : specExpInt 1 ω = specExpApprox 1 ω := by
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hiω : Complex.I * (ω : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hωc
  have hibp := specExpInt_ibp zero_lt_one hω.ne'
  rw [sub_self, show specExpInt 0 ω =
    (Complex.exp (Complex.I * (ω : ℂ)) - 1) / (Complex.I * (ω : ℂ))
    by rw [specExpInt]; simp_rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
       simpa using integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hiω] at hibp
  rw [hibp, specExpApprox, show Complex.exp (Complex.I * ((Real.pi * 1 / 2 : ℝ) : ℂ)) = Complex.I by
      rw [mul_one, show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; simp,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, sub_self, mul_zero, Complex.ofReal_zero,
    show ω ^ (-2 : ℝ) = (ω ^ 2)⁻¹ by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hω.le, Real.rpow_natCast] ]
  push_cast; field_simp [hiω, hωc]; linear_combination -Complex.I_sq

private lemma specExpInt_isBigO_sub {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    (fun ω : ℝ ↦ specExpInt α ω - specExpApprox α ω) =O[atTop] fun ω : ℝ ↦ ω ^ (-4 : ℝ) := by
  rcases lt_trichotomy α 1 with hα1 | rfl | hα1
  · refine Asymptotics.IsBigO.of_bound (2 * α * (1 - α) * (2 - α)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hsub := specExpInt_ibp hα₀ hω.ne'; rw [specExpInt_sub_one_eq hα1 hω] at hsub
    have hpow_a1 : (ω : ℂ)⁻¹ * ((ω ^ (-α) : ℝ) : ℂ) = ((ω ^ (-(α + 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg_one ω, ← Real.rpow_add hω,
        show (-1 : ℝ) + -α = -(α + 1) by ring]
    have h2c : ((ω ^ (-(α + 1)) : ℝ) : ℂ) * ((ω ^ (α - 1) : ℝ) : ℂ) = ((ω ^ (-2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hω]; congr 2; ring
    have h3c : ((ω ^ (-(α + 1)) : ℝ) : ℂ) * ((ω ^ (α - 2) : ℝ) : ℂ) = ((ω ^ (-3 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hω]; congr 2; ring
    have hdiff : specExpInt α ω - specExpApprox α ω =
        Complex.I * (α : ℂ) * ((ω ^ (-(α + 1)) : ℝ) : ℂ) *
          (oscGammaPartial α ω - (Complex.exp (Complex.I * ((Real.pi * α / 2 : ℝ) : ℂ)) *
            (Real.Gamma α : ℂ) -
            Complex.I * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (α - 1) : ℝ) : ℂ) +
            ((α - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (α - 2) : ℝ) : ℂ))) := by
      rw [hsub, specExpApprox, Real.Gamma_add_one hα₀.ne',
        ← mul_assoc (Complex.I * (α : ℂ) / (ω : ℂ)),
        show Complex.I * (α : ℂ) / (ω : ℂ) * ((ω ^ (-α) : ℝ) : ℂ) =
          Complex.I * (α : ℂ) * ((ω ^ (-(α + 1)) : ℝ) : ℂ) by
          rw [div_eq_mul_inv, mul_assoc, hpow_a1],
        show -Complex.I * Complex.exp (Complex.I * (ω : ℂ)) / (ω : ℂ) =
          Complex.exp (Complex.I * (ω : ℂ)) * (-Complex.I * ((ω⁻¹ : ℝ) : ℂ)) by
          push_cast; field_simp [hωc] ]
      push_cast; linear_combination -((α : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) *
        ((ω ^ (-(α + 1)) : ℝ) : ℂ) * ((ω ^ (α - 1) : ℝ) : ℂ)) * Complex.I_sq +
        (α : ℂ) * Complex.exp (Complex.I * (ω : ℂ)) * h2c +
        Complex.I * (α : ℂ) * ((α : ℂ) - 1) * Complex.exp (Complex.I * (ω : ℂ)) * h3c
    rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hα₀.le, Real.norm_of_nonneg (Real.rpow_nonneg hω.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hω.le _)]
    exact (mul_le_mul_of_nonneg_left (oscGammaPartial_two_step hα₀ hα1 hω)
      (mul_nonneg hα₀.le (Real.rpow_nonneg hω.le _))).trans_eq
      (by rw [← show ω ^ (-(α + 1)) * ω ^ (α - 3) = ω ^ (-4 : ℝ) by
        rw [← Real.rpow_add hω]; congr 1; ring]; ring)
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    rw [specExpInt_one_eq hω, sub_self, norm_zero, zero_mul]
  · let β : ℝ := α - 1; have hβ₀ : 0 < β := sub_pos.mpr hα1; have hβ₁ : β < 1 := by linarith
    refine Asymptotics.IsBigO.of_bound (α * β * (2 * (1 - β) * (2 - β) + (1 - β))) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω1
    have hω : 0 < ω := lt_of_lt_of_le zero_lt_one hω1
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have h1 := specExpInt_ibp hα₀ hω.ne'; have h2 := specExpInt_ibp hβ₀ hω.ne'
    rw [specExpInt_sub_one_eq hβ₁ hω] at h2; rw [h2] at h1
    have hpow2 : (ω ^ 2 : ℝ)⁻¹ = ω ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hω.le, Real.rpow_natCast]
    have hpow_a1 : ((ω : ℂ) ^ 2)⁻¹ * ((ω ^ (-β) : ℝ) : ℂ) = ((ω ^ (-(α + 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hpow2,
        ← Real.rpow_add hω, show (-2 : ℝ) + -β = -(α + 1) by simp [β]; ring]
    have h3c : ((ω ^ (-(α + 1)) : ℝ) : ℂ) * ((ω ^ (β - 1) : ℝ) : ℂ) = ((ω ^ (-3 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hω]; congr 2; simp [β]; ring
    have hdiff : specExpInt α ω - specExpApprox α ω =
        -((α * β : ℝ) : ℂ) * ((ω ^ (-(α + 1)) : ℝ) : ℂ) *
          (oscGammaPartial β ω - (Complex.exp (Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)) *
            (Real.Gamma β : ℂ) -
            Complex.I * Complex.exp (Complex.I * (ω : ℂ)) * ((ω ^ (β - 1) : ℝ) : ℂ))) := by
      rw [h1, specExpApprox,
        show Real.Gamma (α + 1) = α * (β * Real.Gamma β) by
          rw [Real.Gamma_add_one hα₀.ne', show α = β + 1 by simp [β], Real.Gamma_add_one hβ₀.ne'],
        show Complex.exp (Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ)) =
          -Complex.I * Complex.exp (Complex.I * ((Real.pi * α / 2 : ℝ) : ℂ)) by
          rw [show Complex.I * ((Real.pi * β / 2 : ℝ) : ℂ) =
              Complex.I * ((Real.pi * α / 2 : ℝ) : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I by
            simp [β]; ring, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos,
            ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
            Real.sin_pi_div_two]; simp [mul_comm], mul_add,
        show Complex.I * (α : ℂ) / (ω : ℂ) *
            (-Complex.I * Complex.exp (Complex.I * (ω : ℂ)) / (ω : ℂ)) =
            Complex.exp (Complex.I * (ω : ℂ)) * ((α : ℂ) * ((ω ^ (-2 : ℝ) : ℝ) : ℂ)) by
          rw [← hpow2, show Complex.I * (α : ℂ) / (ω : ℂ) *
            (-Complex.I * Complex.exp (Complex.I * (ω : ℂ)) / (ω : ℂ)) =
            -(Complex.I ^ 2) * Complex.exp (Complex.I * (ω : ℂ)) * ((α : ℂ) * ((ω : ℂ) ^ 2)⁻¹) by
            field_simp [hωc], Complex.I_sq]; push_cast; ring,
        show Complex.I * (α : ℂ) / (ω : ℂ) *
            (Complex.I * (β : ℂ) / (ω : ℂ) * (((ω ^ (-β) : ℝ) : ℂ) * oscGammaPartial β ω)) =
            -((α * β : ℝ) : ℂ) * ((ω ^ (-(α + 1)) : ℝ) : ℂ) * oscGammaPartial β ω by
          have hstep : Complex.I * (α : ℂ) / (ω : ℂ) * (Complex.I * (β : ℂ) / (ω : ℂ)) =
              -((α * β : ℝ) : ℂ) * ((ω : ℂ) ^ 2)⁻¹ := by
            push_cast; field_simp [hωc]; linear_combination ((α : ℂ) * (β : ℂ)) * Complex.I_sq
          rw [← mul_assoc, ← mul_assoc, hstep, mul_assoc (-((α * β : ℝ) : ℂ)), hpow_a1],
        show -Complex.I * Complex.exp (Complex.I * (ω : ℂ)) / (ω : ℂ) =
          Complex.exp (Complex.I * (ω : ℂ)) * (-Complex.I * ((ω⁻¹ : ℝ) : ℂ)) by
          push_cast; field_simp [hωc] ]
      push_cast; simp only [β]; push_cast
      linear_combination (Complex.I * (α : ℂ) * ((α : ℂ) - 1) * Complex.exp (Complex.I * (ω : ℂ))) *
        h3c
    rw [hdiff, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hα₀.le hβ₀.le),
        Real.norm_of_nonneg (Real.rpow_nonneg hω.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hω.le _)]
    exact (mul_le_mul_of_nonneg_left (oscGammaPartial_one_step hβ₀ hβ₁ hω1)
      (mul_nonneg (mul_nonneg hα₀.le hβ₀.le) (Real.rpow_nonneg hω.le _))).trans_eq
      (by rw [← show ω ^ (-(α + 1)) * ω ^ (β - 2) = ω ^ (-4 : ℝ) by
        rw [← Real.rpow_add hω]; congr 1; simp [β]; ring]; ring)

/-- Uniform `O(ω^(-4))` asymptotic expansion of `specCosInt α ω` for all `α ∈ (0, 2)`. -/
theorem specCosInt_asymp {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    (fun ω : ℝ ↦ specCosInt α ω - (-psdAsympConst α * ω ^ (-(α + 1)) + Real.sin ω * ω⁻¹ +
      α * Real.cos ω * ω ^ (-2 : ℝ) - α * (α - 1) * Real.sin ω * ω ^ (-3 : ℝ))) =O[atTop]
      fun ω : ℝ ↦ ω ^ (-4 : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (specExpInt_isBigO_sub hα₀ hα₂)
  filter_upwards with ω
  rw [one_mul, Real.norm_eq_abs, ← (specExpApprox_re_im hα₀ hα₂ ω).1,
    show specCosInt α ω = (specExpInt α ω).re by simp [specExpInt_eq_cos_add_I_sin hα₀],
    ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

/-- Uniform `O(ω^(-4))` asymptotic expansion of `specSinInt α ω` for all `α ∈ (0, 2)`. -/
theorem specSinInt_asymp {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    (fun ω : ℝ ↦ specSinInt α ω - (psdAsympConst α * Real.cot (Real.pi * α / 2) * ω ^ (-(α + 1)) -
      Real.cos ω * ω⁻¹ + α * Real.sin ω * ω ^ (-2 : ℝ) +
      α * (α - 1) * Real.cos ω * ω ^ (-3 : ℝ))) =O[atTop] fun ω : ℝ ↦ ω ^ (-4 : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (specExpInt_isBigO_sub hα₀ hα₂)
  filter_upwards with ω
  rw [one_mul, Real.norm_eq_abs, ← (specExpApprox_re_im hα₀ hα₂ ω).2,
    show specSinInt α ω = (specExpInt α ω).im by simp [specExpInt_eq_cos_add_I_sin hα₀],
    ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

/-! ### 3. High-Frequency PSD Asymptotics (`thm:psd_asymptotics`) -/

private lemma isLittleO_rpow_rpow_of_lt {a b : ℝ} (hab : a < b) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] fun x : ℝ ↦ x ^ b :=
  (Asymptotics.isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx h
    exact absurd h (Real.rpow_pos_of_pos hx _).ne')).mpr
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; rw [← Real.rpow_sub hx, neg_sub]))

private lemma isBigO_bdd_mul_rpow {g : ℝ → ℝ} {C p : ℝ} (hC : ∀ ω, |g ω| ≤ C) :
    (fun ω : ℝ ↦ g ω * ω ^ p) =O[atTop] fun ω : ℝ ↦ ω ^ p := by
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Real.rpow_nonneg hω.le _),
    abs_of_pos (Real.rpow_pos_of_pos hω _)]
  exact mul_le_mul_of_nonneg_right ((hC ω).trans (le_max_left _ _)) (Real.rpow_nonneg hω.le _)

private lemma isLittleO_bdd_mul_rpow {g : ℝ → ℝ} {C a b : ℝ} (hC : ∀ ω, |g ω| ≤ C) (hab : a < b) :
    (fun ω : ℝ ↦ g ω * ω ^ a) =o[atTop] fun ω : ℝ ↦ ω ^ b :=
  (isBigO_bdd_mul_rpow hC).trans_isLittleO (isLittleO_rpow_rpow_of_lt hab)

private lemma tendsto_bdd_mul_rpow_neg {g : ℝ → ℝ} {C p : ℝ} (hC : ∀ ω, |g ω| ≤ C) (hp : p < 0) :
    Tendsto (fun ω : ℝ ↦ g ω * ω ^ p) atTop (𝓝 0) := by
  simpa using (isLittleO_bdd_mul_rpow hC hp).tendsto_div_nhds_zero

private lemma tendsto_rpow_mul_isBigO_neg {h : ℝ → ℝ} {a b : ℝ}
    (hh : h =O[atTop] fun ω : ℝ ↦ ω ^ b) (hab : a + b < 0) :
    Tendsto (fun ω : ℝ ↦ ω ^ a * h ω) atTop (𝓝 0) := by
  have hpow : (fun ω : ℝ ↦ ω ^ a * ω ^ b) =O[atTop] fun ω : ℝ ↦ ω ^ (a + b) :=
    Asymptotics.IsBigO.of_bound 1 (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω; rw [one_mul, ← Real.rpow_add hω])
  simpa using (((Asymptotics.isBigO_refl (fun ω : ℝ ↦ ω ^ a) atTop).mul hh).trans hpow
    |>.trans_isLittleO (isLittleO_rpow_rpow_of_lt hab)).tendsto_div_nhds_zero

private lemma isBigO_bdd_div_mul_isBigO {g h : ℝ → ℝ} {C : ℝ} (hC : ∀ ω, |g ω| ≤ C)
    (hh : h =O[atTop] fun ω : ℝ ↦ ω ^ (-4 : ℝ)) :
    (fun ω : ℝ ↦ (g ω / ω) * h ω) =O[atTop] fun ω : ℝ ↦ ω ^ (-4 : ℝ) := by
  have hg : (fun ω : ℝ ↦ g ω / ω) =O[atTop] fun _ : ℝ ↦ (1 : ℝ) :=
    Asymptotics.IsBigO.of_bound (max C 0) (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with ω hω
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < ω), norm_one, mul_one]
      exact (div_le_self (abs_nonneg _) hω).trans ((hC ω).trans (le_max_left _ _)))
  simpa using hg.mul hh

private lemma isBigO_rpow_mul_const_left {f a b : ℝ} (hf : 0 < f) :
    (fun T : ℝ ↦ T ^ a * (f * T) ^ b) =O[atTop] fun T : ℝ ↦ T ^ (a + b) :=
  Asymptotics.IsBigO.of_bound (f ^ b) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [Real.mul_rpow hf.le hT.le, ← mul_assoc, mul_comm (T ^ a), mul_assoc, ← Real.rpow_add hT,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hf.le _) (Real.rpow_nonneg hT.le _)),
      Real.norm_of_nonneg (Real.rpow_nonneg hT.le _)])

private lemma isBigO_rpow_mul_const_right {T p : ℝ} (hT : 0 < T) :
    (fun f : ℝ ↦ (f * T) ^ p) =O[atTop] fun f : ℝ ↦ f ^ p :=
  Asymptotics.IsBigO.of_bound (T ^ p) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with f hf
    rw [Real.mul_rpow hf.le hT.le, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hf.le _)
      (Real.rpow_nonneg hT.le _)), Real.norm_of_nonneg (Real.rpow_nonneg hf.le _), mul_comm])

private lemma abs_add_cos_le (a ω : ℝ) : |a + Real.cos ω| ≤ |a| + 1 := by
  linarith [abs_add_le a (Real.cos ω), Real.abs_cos_le_one ω]

private lemma rpow_inv_mul_rpow {ω a : ℝ} (hω : 0 < ω) : ω⁻¹ * ω ^ a = ω ^ (a - 1) := by
  rw [← Real.rpow_neg_one ω, ← Real.rpow_add hω]; congr 1; ring

private lemma rpow_add_one_mul_mul_rpow {f T α p : ℝ} (hf : 0 < f) (hT : 0 < T) :
    T ^ (α + 1) * (f * T) ^ p = f ^ p * T ^ (α + 1 + p) := by
  rw [Real.mul_rpow hf.le hT.le, mul_comm (f ^ p), ← mul_assoc, ← Real.rpow_add hT, mul_comm]

private lemma psdRealFactor_asymp {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    (fun ω : ℝ ↦ (((1 - Real.cos ω - (α + 1)) / ω) * specSinInt α ω -
      (1 - Real.sin ω / ω) * specCosInt α ω + Real.sin ω / ω) - psdRealAsympMain α ω) =O[atTop]
      fun ω : ℝ ↦ ω ^ (-4 : ℝ) := by
  let rC : ℝ → ℝ := fun ω ↦ specCosInt α ω - (-psdAsympConst α * ω ^ (-(α + 1)) +
    Real.sin ω * ω⁻¹ + α * Real.cos ω * ω ^ (-2 : ℝ) - α * (α - 1) * Real.sin ω * ω ^ (-3 : ℝ))
  let rS : ℝ → ℝ := fun ω ↦ specSinInt α ω - (psdAsympConst α * Real.cot (Real.pi * α / 2) *
    ω ^ (-(α + 1)) - Real.cos ω * ω⁻¹ + α * Real.sin ω * ω ^ (-2 : ℝ) +
    α * (α - 1) * Real.cos ω * ω ^ (-3 : ℝ))
  have hrC : rC =O[atTop] fun ω : ℝ ↦ ω ^ (-4 : ℝ) := specCosInt_asymp hα₀ hα₂
  have hrS : rS =O[atTop] fun ω : ℝ ↦ ω ^ (-4 : ℝ) := specSinInt_asymp hα₀ hα₂
  have h1 := isBigO_bdd_div_mul_isBigO (g := fun ω ↦ 1 - Real.cos ω - (α + 1)) (C := |α| + 1)
    (fun ω ↦ by rw [show 1 - Real.cos ω - (α + 1) = -(α + Real.cos ω) by ring, abs_neg]
                exact abs_add_cos_le α ω) hrS
  have h2 := isBigO_bdd_div_mul_isBigO (C := 1) Real.abs_sin_le_one hrC
  have h3 : (fun ω : ℝ ↦ (-(α + Real.cos ω) * (α * (α - 1) * Real.cos ω) -
      Real.sin ω * (α * (α - 1) * Real.sin ω)) * ω ^ (-4 : ℝ)) =O[atTop]
      fun ω : ℝ ↦ ω ^ (-4 : ℝ) :=
    isBigO_bdd_mul_rpow (C := (|α| + 1) * |α * (α - 1)| + |α * (α - 1)|) fun ω ↦ by
      have hsc := Real.abs_sin_le_one ω; have hcc := Real.abs_cos_le_one ω
      have hac := abs_add_cos_le α ω
      calc |-(α + Real.cos ω) * (α * (α - 1) * Real.cos ω) -
              Real.sin ω * (α * (α - 1) * Real.sin ω)|
          ≤ |α + Real.cos ω| * (|α * (α - 1)| * |Real.cos ω|) +
              |Real.sin ω| * (|α * (α - 1)| * |Real.sin ω|) := by
            simpa only [abs_mul, abs_neg] using abs_sub
              (-(α + Real.cos ω) * (α * (α - 1) * Real.cos ω))
              (Real.sin ω * (α * (α - 1) * Real.sin ω))
        _ ≤ (|α| + 1) * (|α * (α - 1)| * 1) + 1 * (|α * (α - 1)| * 1) := by gcongr
        _ = _ := by ring
  refine ((h1.sub hrC).add (h2.add h3)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
  have h12 : ω⁻¹ * ω⁻¹ = ω ^ (-2 : ℝ) := by rw [← Real.rpow_neg_one ω, ← Real.rpow_add hω]; norm_num
  have h13 : ω⁻¹ * ω ^ (-2 : ℝ) = ω ^ (-3 : ℝ) := by rw [rpow_inv_mul_rpow hω]; norm_num
  have h14 : ω⁻¹ * ω ^ (-3 : ℝ) = ω ^ (-4 : ℝ) := by rw [rpow_inv_mul_rpow hω]; norm_num
  have h1a : ω⁻¹ * ω ^ (-(α + 1)) = ω ^ (-(α + 2)) := by rw [rpow_inv_mul_rpow hω]; congr 1; ring
  symm; rw [psdRealAsympMain_apply]; dsimp only [rC, rS]
  rw [div_eq_mul_inv (1 - Real.cos ω - (α + 1)), div_eq_mul_inv (Real.sin ω)]
  linear_combination (Real.cos ω ^ 2 + Real.sin ω ^ 2 + α * Real.cos ω) * h12 +
    (Real.sin ω * α * Real.cos ω - (α + Real.cos ω) * α * Real.sin ω) * h13 +
    (-(α + Real.cos ω) * (α * (α - 1) * Real.cos ω) -
      Real.sin ω * (α * (α - 1) * Real.sin ω)) * h14 +
    (-(α + Real.cos ω) * (psdAsympConst α * Real.cot (Real.pi * α / 2)) -
      Real.sin ω * psdAsympConst α) * h1a + ω ^ (-2 : ℝ) * Real.sin_sq_add_cos_sq ω

private lemma psdImagFactor_asymp {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) :
    (fun ω : ℝ ↦ (((1 - Real.cos ω - (α + 1)) / ω) * specCosInt α ω +
      (1 - Real.sin ω / ω) * specSinInt α ω + Real.cos ω / ω) - psdImagAsympMain α ω) =O[atTop]
      fun ω : ℝ ↦ ω ^ (-4 : ℝ) := by
  let rC : ℝ → ℝ := fun ω ↦ specCosInt α ω - (-psdAsympConst α * ω ^ (-(α + 1)) +
    Real.sin ω * ω⁻¹ + α * Real.cos ω * ω ^ (-2 : ℝ) - α * (α - 1) * Real.sin ω * ω ^ (-3 : ℝ))
  let rS : ℝ → ℝ := fun ω ↦ specSinInt α ω - (psdAsympConst α * Real.cot (Real.pi * α / 2) *
    ω ^ (-(α + 1)) - Real.cos ω * ω⁻¹ + α * Real.sin ω * ω ^ (-2 : ℝ) +
    α * (α - 1) * Real.cos ω * ω ^ (-3 : ℝ))
  have hrC : rC =O[atTop] fun ω : ℝ ↦ ω ^ (-4 : ℝ) := specCosInt_asymp hα₀ hα₂
  have hrS : rS =O[atTop] fun ω : ℝ ↦ ω ^ (-4 : ℝ) := specSinInt_asymp hα₀ hα₂
  have h1 := isBigO_bdd_div_mul_isBigO (g := fun ω ↦ 1 - Real.cos ω - (α + 1)) (C := |α| + 1)
    (fun ω ↦ by rw [show 1 - Real.cos ω - (α + 1) = -(α + Real.cos ω) by ring, abs_neg]
                exact abs_add_cos_le α ω) hrC
  have h2 := isBigO_bdd_div_mul_isBigO (C := 1) Real.abs_sin_le_one hrS
  have h3 : (fun ω : ℝ ↦ (α * (α * (α - 1) * Real.sin ω)) * ω ^ (-4 : ℝ)) =O[atTop]
      fun ω : ℝ ↦ ω ^ (-4 : ℝ) :=
    isBigO_bdd_mul_rpow (C := |α| * |α * (α - 1)|) fun ω ↦ by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one ω)) (abs_nonneg _)
  refine ((h1.add hrS).add (h3.sub h2)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
  have h12 : ω⁻¹ * ω⁻¹ = ω ^ (-2 : ℝ) := by rw [← Real.rpow_neg_one ω, ← Real.rpow_add hω]; norm_num
  have h13 : ω⁻¹ * ω ^ (-2 : ℝ) = ω ^ (-3 : ℝ) := by rw [rpow_inv_mul_rpow hω]; norm_num
  have h14 : ω⁻¹ * ω ^ (-3 : ℝ) = ω ^ (-4 : ℝ) := by rw [rpow_inv_mul_rpow hω]; norm_num
  have h1a : ω⁻¹ * ω ^ (-(α + 1)) = ω ^ (-(α + 2)) := by rw [rpow_inv_mul_rpow hω]; congr 1; ring
  symm; rw [psdImagAsympMain_apply]; dsimp only [rC, rS]
  rw [div_eq_mul_inv (1 - Real.cos ω - (α + 1)), div_eq_mul_inv (Real.sin ω),
    div_eq_mul_inv (Real.cos ω)]
  linear_combination (-(α + Real.cos ω) * Real.sin ω + Real.sin ω * Real.cos ω) * h12 +
    (-(α + Real.cos ω) * (α * Real.cos ω) - Real.sin ω * (α * Real.sin ω)) * h13 +
    (α * (α * (α - 1) * Real.sin ω)) * h14 +
    ((α + Real.cos ω) * psdAsympConst α -
      Real.sin ω * (psdAsympConst α * Real.cot (Real.pi * α / 2))) * h1a -
    α * ω ^ (-3 : ℝ) * Real.sin_sq_add_cos_sq ω

private lemma psdReal_long_horizon_core {α f p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hf : 0 < f)
    (hp1 : α - 2 < p) (hp2 : -1 < p) :
    (fun T : ℝ ↦ T ^ (α + 1) * (((1 - Real.cos (f * T) - (α + 1)) / (f * T)) *
        specSinInt α (f * T) - (1 - Real.sin (f * T) / (f * T)) * specCosInt α (f * T) +
        Real.sin (f * T) / (f * T)) -
      (T ^ (α - 1) / f ^ 2 + psdAsympConst α / f ^ (α + 1))) =o[atTop] fun T : ℝ ↦ T ^ p := by
  have hrem := (((Asymptotics.isBigO_refl (fun T : ℝ ↦ T ^ (α + 1)) atTop).mul
    ((psdRealFactor_asymp hα₀ hα₂).comp_tendsto (Tendsto.const_mul_atTop hf tendsto_id))).trans
    (isBigO_rpow_mul_const_left hf)).trans_isLittleO (isLittleO_rpow_rpow_of_lt (by linarith))
  have hterm1 := isLittleO_bdd_mul_rpow (g := fun T ↦ -(α * f ^ (-3 : ℝ) * Real.sin (f * T)))
    (C := |α * f ^ (-3 : ℝ)|) (fun T ↦ by
      rw [abs_neg, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) hp1
  have hterm2 := isLittleO_bdd_mul_rpow
    (g := fun T ↦ -(psdAsympConst α * f ^ (-(α + 2)) *
      ((α + Real.cos (f * T)) * Real.cot (Real.pi * α / 2) + Real.sin (f * T))))
    (C := |psdAsympConst α * f ^ (-(α + 2))| * ((|α| + 1) * |Real.cot (Real.pi * α / 2)| + 1))
    (fun T ↦ by
      rw [abs_neg, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |(α + Real.cos (f * T)) * Real.cot (Real.pi * α / 2) + Real.sin (f * T)|
          ≤ |α + Real.cos (f * T)| * |Real.cot (Real.pi * α / 2)| + |Real.sin (f * T)| := by
            simpa only [abs_mul] using abs_add_le
              ((α + Real.cos (f * T)) * Real.cot (Real.pi * α / 2)) (Real.sin (f * T))
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (abs_add_cos_le _ _) (abs_nonneg _))
            (Real.abs_sin_le_one _)) hp2
  refine (hrem.add (hterm1.add hterm2)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hp2' : T ^ (α + 1) * (f * T) ^ (-2 : ℝ) = T ^ (α - 1) / f ^ 2 := by
    rw [rpow_add_one_mul_mul_rpow hf hT, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hf.le, Real.rpow_natCast, show α + 1 + -((2 : ℕ) : ℝ) =
        α - 1 by push_cast; ring,
      div_eq_mul_inv, mul_comm]
  have hp3' : T ^ (α + 1) * (f * T) ^ (-3 : ℝ) = f ^ (-3 : ℝ) * T ^ (α - 2) := by
    rw [rpow_add_one_mul_mul_rpow hf hT]; congr 2; ring
  have hpa1 : T ^ (α + 1) * (f * T) ^ (-(α + 1)) = (f ^ (α + 1))⁻¹ := by
    rw [rpow_add_one_mul_mul_rpow hf hT, Real.rpow_neg hf.le, add_neg_cancel, Real.rpow_zero,
      mul_one]
  have hpa2 : T ^ (α + 1) * (f * T) ^ (-(α + 2)) = f ^ (-(α + 2)) * T ^ (-1 : ℝ) := by
    rw [rpow_add_one_mul_mul_rpow hf hT]; congr 2; ring
  symm; dsimp only [Function.comp_apply, id_eq]
  rw [psdRealAsympMain_apply, div_eq_mul_inv (psdAsympConst α)]
  linear_combination hp2' - α * Real.sin (f * T) * hp3' + psdAsympConst α * hpa1 -
    psdAsympConst α * ((α + Real.cos (f * T)) * Real.cot (Real.pi * α / 2) + Real.sin (f * T)) *
      hpa2

private lemma psdImag_long_horizon_core {α f : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hf : 0 < f) :
    (fun T : ℝ ↦ T ^ (α + 1) * (((1 - Real.cos (f * T) - (α + 1)) / (f * T)) *
        specCosInt α (f * T) + (1 - Real.sin (f * T) / (f * T)) * specSinInt α (f * T) +
        Real.cos (f * T) / (f * T)) -
      psdAsympConst α * Real.cot (Real.pi * α / 2) / f ^ (α + 1)) =o[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
  have hrem := (((Asymptotics.isBigO_refl (fun T : ℝ ↦ T ^ (α + 1)) atTop).mul
    ((psdImagFactor_asymp hα₀ hα₂).comp_tendsto (Tendsto.const_mul_atTop hf tendsto_id))).trans
    (isBigO_rpow_mul_const_left hf)).trans_isLittleO
    (isLittleO_rpow_rpow_of_lt (by linarith : α + 1 + -4 < 0))
  have hterm1 := isLittleO_bdd_mul_rpow (g := fun T ↦ -(α * f ^ (-3 : ℝ) * (1 + Real.cos (f * T))))
    (C := |α * f ^ (-3 : ℝ)| * 2) (fun T ↦ by
      rw [abs_neg, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      linarith [abs_add_cos_le 1 (f * T), show |(1 : ℝ)| = 1 by norm_num]) (by linarith : α - 2 < 0)
  have hterm2 := isLittleO_bdd_mul_rpow
    (g := fun T ↦ psdAsympConst α * f ^ (-(α + 2)) *
      (α + Real.cos (f * T) - Real.sin (f * T) * Real.cot (Real.pi * α / 2)))
    (C := |psdAsympConst α * f ^ (-(α + 2))| * ((|α| + 1) + |Real.cot (Real.pi * α / 2)|))
    (fun T ↦ by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |α + Real.cos (f * T) - Real.sin (f * T) * Real.cot (Real.pi * α / 2)|
          ≤ |α + Real.cos (f * T)| + |Real.sin (f * T)| * |Real.cot (Real.pi * α / 2)| := by
            simpa only [abs_mul] using abs_sub (α + Real.cos (f * T))
              (Real.sin (f * T) * Real.cot (Real.pi * α / 2))
        _ ≤ _ := add_le_add (abs_add_cos_le _ _)
            (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)))
    (by norm_num : (-1 : ℝ) < 0)
  refine (hrem.add (hterm1.add hterm2)).congr' ?_ (Eventually.of_forall fun T ↦ by simp)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hp3' : T ^ (α + 1) * (f * T) ^ (-3 : ℝ) = f ^ (-3 : ℝ) * T ^ (α - 2) := by
    rw [rpow_add_one_mul_mul_rpow hf hT]; congr 2; ring
  have hpa1 : T ^ (α + 1) * (f * T) ^ (-(α + 1)) = (f ^ (α + 1))⁻¹ := by
    rw [rpow_add_one_mul_mul_rpow hf hT, Real.rpow_neg hf.le, add_neg_cancel, Real.rpow_zero,
      mul_one]
  have hpa2 : T ^ (α + 1) * (f * T) ^ (-(α + 2)) = f ^ (-(α + 2)) * T ^ (-1 : ℝ) := by
    rw [rpow_add_one_mul_mul_rpow hf hT]; congr 2; ring
  symm; dsimp only [Function.comp_apply, id_eq]
  rw [psdImagAsympMain_apply, div_eq_mul_inv (psdAsympConst α * Real.cot (Real.pi * α / 2))]
  linear_combination -(α * (1 + Real.cos (f * T))) * hp3' +
    psdAsympConst α * Real.cot (Real.pi * α / 2) * hpa1 +
    psdAsympConst α * (α + Real.cos (f * T) - Real.sin (f * T) * Real.cot (Real.pi * α / 2)) * hpa2

section ProcessAsymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B₁ B₂ : ℝ → Ω → ℝ} (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P) (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P)
  (hind : IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P)
  {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (0 : ℝ) 1) (hH₂ : H₂ ∈ Ioo (0 : ℝ) 1)
  (σ₁ σ₂ : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {Z : Fin 2 → ℝ → Ω → ℝ}
  (hcont : ∀ j ω, Continuous (Z j · ω))

include hind hρ hcont

/-- High-frequency PSD asymptotics (`thm:psd_asymptotics`, causal 2D fBm) as `ωtilde → ∞` at fixed
horizon `T > 0` (`f = ωtilde / T`). -/
theorem psd_asymp_causal_omegaTilde
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    (hsum : (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) ≠ 1 ∨ j = k)
    {T : ℝ} (hT : 0 < T) :
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
    ((fun ωtilde : ℝ ↦ (∫ ω, trajPSD Z j k (ωtilde / T) T ω ∂P).re -
      T ^ (α + 1) * σj * σk * rhoCausalMat H₁ H₂ ρ j k * psdRealAsympMain α ωtilde) =O[atTop]
      fun ωtilde : ℝ ↦ ωtilde ^ (-4 : ℝ)) ∧
    ((fun ωtilde : ℝ ↦ (∫ ω, trajPSD Z j k (ωtilde / T) T ω ∂P).im -
      T ^ (α + 1) * σj * σk * etaCausalMat H₁ H₂ ρ j k * psdImagAsympMain α ωtilde) =O[atTop]
      fun ωtilde : ℝ ↦ ωtilde ^ (-4 : ℝ)) := by
  have hα := hurst_sum_mem_Ioo hH₁ hH₂ j k; dsimp only
  let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
  let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
  constructor
  · refine ((psdRealFactor_asymp hα.1 hα.2).const_mul_left
      (T ^ (α + 1) * σj * σk * rhoCausalMat H₁ H₂ ρ j k)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ωtilde hω
    rw [(integral_trajPSD_causal_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k hsum
      hT (div_ne_zero hω.ne' hT.ne')).2, div_mul_cancel₀ _ hT.ne']
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul]; dsimp only [α, σj, σk]; ring
  · refine ((psdImagFactor_asymp hα.1 hα.2).const_mul_left
      (T ^ (α + 1) * σj * σk * etaCausalMat H₁ H₂ ρ j k)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ωtilde hω
    rw [(integral_trajPSD_causal_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k hsum
      hT (div_ne_zero hω.ne' hT.ne')).2, div_mul_cancel₀ _ hT.ne']
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_add]; dsimp only [α, σj, σk]; ring

/-- High-frequency PSD asymptotics (`thm:psd_asymptotics`, well-balanced 2D fBm) as `ωtilde → ∞`
at fixed horizon `T > 0` (`f = ωtilde / T`), holding for all `H₁, H₂ ∈ (0, 1)` with identically
zero imaginary part. -/
theorem psd_asymp_wb_omegaTilde
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    {T : ℝ} (hT : 0 < T) :
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
    ((fun ωtilde : ℝ ↦ (∫ ω, trajPSD Z j k (ωtilde / T) T ω ∂P).re -
      T ^ (α + 1) * σj * σk * rhoWBMat H₁ H₂ ρ j k * psdRealAsympMain α ωtilde) =O[atTop]
      fun ωtilde : ℝ ↦ ωtilde ^ (-4 : ℝ)) ∧
    ∀ ωtilde : ℝ, ωtilde ≠ 0 → (∫ ω, trajPSD Z j k (ωtilde / T) T ω ∂P).im = 0 := by
  have hα := hurst_sum_mem_Ioo hH₁ hH₂ j k; dsimp only
  let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
  let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
  constructor
  · refine ((psdRealFactor_asymp hα.1 hα.2).const_mul_left
      (T ^ (α + 1) * σj * σk * rhoWBMat H₁ H₂ ρ j k)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ωtilde hω
    rw [(integral_trajPSD_wb_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k hT
      (div_ne_zero hω.ne' hT.ne')).2, div_mul_cancel₀ _ hT.ne', Complex.ofReal_re]
    dsimp only [α, σj, σk]; ring
  · intro ωtilde hω
    rw [(integral_trajPSD_wb_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k hT
      (div_ne_zero hω hT.ne')).2, Complex.ofReal_im]

/-- High-frequency PSD asymptotics (`thm:psd_asymptotics`, causal 2D fBm) as `f → ∞` at fixed
horizon `T > 0` (`ωtilde = f * T`). -/
theorem psd_asymp_causal_freq
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    (hsum : (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) ≠ 1 ∨ j = k)
    {T : ℝ} (hT : 0 < T) :
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
    ((fun f : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).re -
      T ^ (α + 1) * σj * σk * rhoCausalMat H₁ H₂ ρ j k * psdRealAsympMain α (f * T)) =O[atTop]
      fun f : ℝ ↦ f ^ (-4 : ℝ)) ∧
    ((fun f : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).im -
      T ^ (α + 1) * σj * σk * etaCausalMat H₁ H₂ ρ j k * psdImagAsympMain α (f * T)) =O[atTop]
      fun f : ℝ ↦ f ^ (-4 : ℝ)) := by
  have ht : Tendsto (fun f : ℝ ↦ f * T) atTop atTop := Tendsto.atTop_mul_const hT tendsto_id
  obtain ⟨hre, him⟩ := psd_asymp_causal_omegaTilde hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k
    hsum hT
  refine ⟨((hre.comp_tendsto ht).trans (isBigO_rpow_mul_const_right hT)).congr'
      (Eventually.of_forall fun f ↦ by
        simp only [Function.comp_apply, mul_div_cancel_right₀ _ hT.ne']) .rfl,
    ((him.comp_tendsto ht).trans (isBigO_rpow_mul_const_right hT)).congr'
      (Eventually.of_forall fun f ↦ by
        simp only [Function.comp_apply, mul_div_cancel_right₀ _ hT.ne']) .rfl⟩

/-- High-frequency PSD asymptotics (`thm:psd_asymptotics`, well-balanced 2D fBm) as `f → ∞` at
fixed horizon `T > 0` (`ωtilde = f * T`). -/
theorem psd_asymp_wb_freq
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    {T : ℝ} (hT : 0 < T) :
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
    ((fun f : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).re -
      T ^ (α + 1) * σj * σk * rhoWBMat H₁ H₂ ρ j k * psdRealAsympMain α (f * T)) =O[atTop]
      fun f : ℝ ↦ f ^ (-4 : ℝ)) ∧
    ∀ f : ℝ, f ≠ 0 → (∫ ω, trajPSD Z j k f T ω ∂P).im = 0 := by
  have ht : Tendsto (fun f : ℝ ↦ f * T) atTop atTop := Tendsto.atTop_mul_const hT tendsto_id
  obtain ⟨hre, him⟩ := psd_asymp_wb_omegaTilde hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k hT
  refine ⟨((hre.comp_tendsto ht).trans (isBigO_rpow_mul_const_right hT)).congr'
      (Eventually.of_forall fun f ↦ by
        simp only [Function.comp_apply, mul_div_cancel_right₀ _ hT.ne']) .rfl,
    fun f hf ↦ by simpa [mul_div_cancel_right₀ _ hT.ne'] using him (f * T) (mul_ne_zero hf hT.ne')⟩

/-! ### 4. Long-Horizon `T → ∞` Dichotomy at Fixed Frequency `f > 0` -/

/-- Long-horizon `T → ∞` real-part PSD asymptotics (causal 2D fBm, `H_j + H_k > 1`) at fixed
frequency `f > 0`. -/
theorem psd_long_horizon_gt_one_causal
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    (hα₁ : 1 < (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂))
    {f : ℝ} (hf : 0 < f) :
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let ρjk := rhoCausalMat H₁ H₂ ρ j k
    let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
    (fun T : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).re -
      (σj * σk * ρjk / f ^ 2 * T ^ (α - 1) +
        psdAsympConst α * σj * σk * ρjk / f ^ (α + 1))) =o[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  have hα := hurst_sum_mem_Ioo hH₁ hH₂ j k
  refine ((psdReal_long_horizon_core hα.1 hα.2 hf (p := 0) (by linarith [hα.2])
    (by norm_num)).const_mul_left ((if j = 0 then σ₁ else σ₂) * (if k = 0 then σ₁ else σ₂) *
      rhoCausalMat H₁ H₂ ρ j k)).congr' ?_ (Eventually.of_forall fun T ↦ by simp)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [(integral_trajPSD_causal_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k
    (.inl hα₁.ne') hT hf.ne').2]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul]; ring

/-- Long-horizon `T → ∞` real-part PSD asymptotics (well-balanced 2D fBm) at fixed frequency
`f > 0`, giving the `o(1)` expansion for all `H₁, H₂ ∈ (0, 1)` (in particular `H_j + H_k > 1`). -/
theorem psd_long_horizon_gt_one_wb
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    {f : ℝ} (hf : 0 < f) :
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let ρjk := rhoWBMat H₁ H₂ ρ j k
    let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
    (fun T : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).re -
      (σj * σk * ρjk / f ^ 2 * T ^ (α - 1) +
        psdAsympConst α * σj * σk * ρjk / f ^ (α + 1))) =o[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
  have hα := hurst_sum_mem_Ioo hH₁ hH₂ j k
  refine ((psdReal_long_horizon_core hα.1 hα.2 hf (p := 0) (by linarith [hα.2])
    (by norm_num)).const_mul_left ((if j = 0 then σ₁ else σ₂) * (if k = 0 then σ₁ else σ₂) *
      rhoWBMat H₁ H₂ ρ j k)).congr' ?_ (Eventually.of_forall fun T ↦ by simp)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [(integral_trajPSD_wb_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k hT hf.ne').2,
    Complex.ofReal_re]; ring

/-- Long-horizon `T → ∞` real-part PSD asymptotics (causal 2D fBm, `H_j + H_k < 1`) at fixed
frequency `f > 0`. -/
theorem psd_long_horizon_lt_one_causal
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    (hα₁ : (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) < 1)
    {f : ℝ} (hf : 0 < f) :
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let ρjk := rhoCausalMat H₁ H₂ ρ j k
    let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
    (fun T : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).re -
      (psdAsympConst α * σj * σk * ρjk / f ^ (α + 1) +
        σj * σk * ρjk / f ^ 2 * T ^ (α - 1))) =o[atTop] fun T : ℝ ↦ T ^ (α - 1) := by
  have hα := hurst_sum_mem_Ioo hH₁ hH₂ j k
  refine ((psdReal_long_horizon_core hα.1 hα.2 hf
    (p := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) - 1) (by linarith)
    (by linarith [hα.1])).const_mul_left ((if j = 0 then σ₁ else σ₂) *
      (if k = 0 then σ₁ else σ₂) * rhoCausalMat H₁ H₂ ρ j k)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [(integral_trajPSD_causal_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k
    (.inl hα₁.ne) hT hf.ne').2]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul]; ring

/-- Long-horizon `T → ∞` real-part PSD asymptotics (well-balanced 2D fBm) at fixed frequency
`f > 0`, giving the `o(T^(H_j + H_k - 1))` expansion for all `H₁, H₂ ∈ (0, 1)` (in particular
`H_j + H_k < 1`). -/
theorem psd_long_horizon_lt_one_wb
    (hmod : ∀ j t, Z j t =ᵐ[P] wb2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    {f : ℝ} (hf : 0 < f) :
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let ρjk := rhoWBMat H₁ H₂ ρ j k
    let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
    (fun T : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).re -
      (psdAsympConst α * σj * σk * ρjk / f ^ (α + 1) +
        σj * σk * ρjk / f ^ 2 * T ^ (α - 1))) =o[atTop] fun T : ℝ ↦ T ^ (α - 1) := by
  have hα := hurst_sum_mem_Ioo hH₁ hH₂ j k
  refine ((psdReal_long_horizon_core hα.1 hα.2 hf
    (p := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) - 1) (by linarith)
    (by linarith [hα.1])).const_mul_left ((if j = 0 then σ₁ else σ₂) *
      (if k = 0 then σ₁ else σ₂) * rhoWBMat H₁ H₂ ρ j k)).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [(integral_trajPSD_wb_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k hT hf.ne').2,
    Complex.ofReal_re]; ring

/-- Long-horizon `T → ∞` imaginary-part PSD limit (causal 2D fBm) at fixed frequency `f > 0`. -/
theorem psd_long_horizon_im_causal
    (hmod : ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ σ₁ σ₂ ρ j t) (j k : Fin 2)
    (hsum : (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂) ≠ 1 ∨ j = k)
    {f : ℝ} (hf : 0 < f) :
    let σj := if j = 0 then σ₁ else σ₂; let σk := if k = 0 then σ₁ else σ₂
    let ηjk := etaCausalMat H₁ H₂ ρ j k
    let α := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
    Tendsto (fun T : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).im) atTop
      (𝓝 (psdAsympConst α * Real.cot (Real.pi * α / 2) * σj * σk * ηjk / f ^ (α + 1))) := by
  have hα := hurst_sum_mem_Ioo hH₁ hH₂ j k
  let α : ℝ := (if j = 0 then H₁ else H₂) + (if k = 0 then H₁ else H₂)
  let c : ℝ := (if j = 0 then σ₁ else σ₂) * (if k = 0 then σ₁ else σ₂) * etaCausalMat H₁ H₂ ρ j k
  let L : ℝ := psdAsympConst α * Real.cot (Real.pi * α / 2) * c / f ^ (α + 1)
  have hdiff_o : (fun T : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).im - L) =o[atTop]
      fun _ : ℝ ↦ (1 : ℝ) := by
    refine ((psdImag_long_horizon_core hα.1 hα.2 hf).const_mul_left c).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [(integral_trajPSD_causal_eq hB₁ hB₂ hind hH₁ hH₂ σ₁ σ₂ hρ hcont hmod j k hsum hT hf.ne').2]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, one_mul, zero_add]; dsimp only [L, α, c]; ring
  have hlim : Tendsto (fun T : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).im - L + L) atTop (𝓝 L) := by
    simpa only [zero_add] using ((by simpa using hdiff_o.tendsto_div_nhds_zero :
      Tendsto (fun T : ℝ ↦ (∫ ω, trajPSD Z j k f T ω ∂P).im - L) atTop (𝓝 0)).add_const L)
  rw [show L = psdAsympConst α * Real.cot (Real.pi * α / 2) * (if j = 0 then σ₁ else σ₂) *
      (if k = 0 then σ₁ else σ₂) * etaCausalMat H₁ H₂ ρ j k / f ^ (α +
        1) by dsimp only [L, c]; ring]
    at hlim
  exact hlim.congr fun T ↦ by ring

end ProcessAsymptotics

/-! ### 5. Genuine-Process Errata Witnesses -/

/-- Genuine-process witness for the leading real-part constant discrepancy in `thm:psd_asymptotics`:
at `H₁ = H₂ = 1/4`, `σ₁ = σ₂ = 1`, `ρ = 0`, `T = 1`, `j = k = 0`, the true leading coefficient of
`ωtilde ^ (-3/2)` is `psdAsympConst (1 / 2) = Γ(3/2) sin(π/4)`, which strictly differs from the
printed `psdAsympConstPaper (1 / 2) = Γ(1/2) sin(π/4)`. -/
theorem erratum_thm_psd_asymptotics_re_const :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → ℝ → Ω → ℝ),
      let hH : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Z j · ω)) ∧
          ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH hH 1 1 0 j t) ∧
      Tendsto (fun ωtilde : ℝ ↦ ωtilde ^ (3 / 2 : ℝ) *
        (∫ ω, trajPSD Z 0 0 ωtilde 1 ω ∂P).re) atTop (𝓝 (psdAsympConst (1 / 2))) ∧
      psdAsympConst (1 / 2) ≠ psdAsympConstPaper (1 / 2) := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
  have hH : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Z, hcont, hmod, _, _, _⟩ := exists_continuous_causal2DFbm hB₁ hB₂ hind hH hH 1 1 hρ
  have hre := (psd_asymp_causal_omegaTilde hB₁ hB₂ hind hH hH 1 1 hρ hcont hmod 0 0 (.inr rfl)
    zero_lt_one).1
  simp only [↓reduceIte, rhoCausalMat_diag, Real.one_rpow, one_mul, mul_one, div_one,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] at hre
  have hrem_zero := tendsto_rpow_mul_isBigO_neg (a := 3 / 2) hre (by norm_num)
  have hmain_lim : Tendsto (fun ωtilde : ℝ ↦ ωtilde ^ (3 / 2 : ℝ) *
      psdRealAsympMain (1 / 2) ωtilde) atTop (𝓝 (psdAsympConst (1 / 2))) := by
    have h1 : Tendsto (fun ω : ℝ ↦ ω ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]; exact tendsto_rpow_neg_atTop (by norm_num)
    have h2 := tendsto_bdd_mul_rpow_neg (g := fun ω ↦ -((1 / 2 : ℝ) * Real.sin ω)) (C := 1 / 2)
      (p := -3 / 2) (fun ω ↦ by
        rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one ω)) (by norm_num)
    have h3 := tendsto_bdd_mul_rpow_neg
      (g := fun ω ↦ -(psdAsympConst (1 / 2) *
        (((1 / 2 : ℝ) + Real.cos ω) * Real.cot (Real.pi * (1 / 2) / 2) + Real.sin ω)))
      (C := |psdAsympConst (1 / 2)| * ((|(1 / 2 : ℝ)| + 1) * |Real.cot (Real.pi * (1 / 2) / 2)| +
        1))
      (p := -1) (fun ω ↦ by
        rw [abs_neg, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |((1 / 2 : ℝ) + Real.cos ω) * Real.cot (Real.pi * (1 / 2) / 2) + Real.sin ω|
            ≤ |(1 / 2 : ℝ) + Real.cos ω| * |Real.cot (Real.pi * (1 / 2) / 2)| + |Real.sin ω| := by
              simpa only [abs_mul] using abs_add_le
                (((1 / 2 : ℝ) + Real.cos ω) * Real.cot (Real.pi * (1 / 2) / 2)) (Real.sin ω)
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (abs_add_cos_le _ _) (abs_nonneg _))
              (Real.abs_sin_le_one ω)) (by norm_num)
    have hsum := ((h1.add h2).add (tendsto_const_nhds (x := psdAsympConst (1 / 2)))).add h3
    rw [zero_add, zero_add, add_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    have hp1 : ω ^ (3 / 2 : ℝ) * ω ^ (-2 : ℝ) = ω ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hω]; norm_num
    have hp2 : ω ^ (3 / 2 : ℝ) * ω ^ (-3 : ℝ) = ω ^ (-3 / 2 : ℝ) := by
      rw [← Real.rpow_add hω]; norm_num
    have hp3 : ω ^ (3 / 2 : ℝ) * ω ^ (-((1 / 2 : ℝ) + 1)) = 1 := by
      rw [← Real.rpow_add hω, show (3 / 2 : ℝ) + -(1 / 2 + 1) = 0 by norm_num, Real.rpow_zero]
    have hp4 : ω ^ (3 / 2 : ℝ) * ω ^ (-((1 / 2 : ℝ) + 2)) = ω ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hω]; norm_num
    symm; rw [psdRealAsympMain_apply]
    linear_combination hp1 - (1 / 2 : ℝ) * Real.sin ω * hp2 + psdAsympConst (1 / 2) * hp3 -
      psdAsympConst (1 / 2) * (((1 / 2 : ℝ) + Real.cos ω) * Real.cot (Real.pi * (1 / 2) / 2) +
        Real.sin ω) * hp4
  refine ⟨Ω, mΩ, P, hP, Z, ⟨B₁, B₂, hB₁, hB₂, hind, hcont, hmod⟩, ?_, ?_⟩
  · have h := hrem_zero.add hmain_lim; rw [zero_add] at h; exact h.congr fun ωtilde ↦ by ring
  · rw [psdAsympConst_def, psdAsympConstPaper_def, Real.Gamma_add_one (by norm_num)]
    have hpos : 0 < Real.Gamma (1 / 2) * Real.sin (Real.pi * (1 / 2) / 2) :=
      mul_pos (Real.Gamma_pos_of_pos (by norm_num))
        (sin_pi_half_mul_pos (by norm_num) (by norm_num))
    intro heq; linarith

/-- Genuine-process witness for the imaginary-part leading-order discrepancy in
`thm:psd_asymptotics`: at `H₁ = 1/2`, `H₂ = 3/4`, `σ₁ = σ₂ = 1`, `ρ = 1`, `T = 1`, `j = 0`,
`k = 1`, the true imaginary part satisfies `ωtilde ^ 2 * Im⟨S_{01}(ωtilde, 1)⟩ → 0`, whereas the
printed `2 / ωtilde^2` term would give the nonzero limit `2 * eta12Causal (1 / 2) (3 / 4) 1`. -/
theorem erratum_thm_psd_asymptotics_im_order :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → ℝ → Ω → ℝ),
      let hH₁ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Z j · ω)) ∧
          ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 1 j t) ∧
      Tendsto (fun ωtilde : ℝ ↦ ωtilde ^ (2 : ℝ) *
        (∫ ω, trajPSD Z 0 1 ωtilde 1 ω ∂P).im) atTop (𝓝 0) ∧
      2 * eta12Causal (1 / 2) (3 / 4) 1 ≠ 0 := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
  have hH₁ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hρ : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨Z, hcont, hmod, _, _, _⟩ := exists_continuous_causal2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ
  let α : ℝ := 5 / 4; let η : ℝ := eta12Causal (1 / 2) (3 / 4) 1
  have him := (psd_asymp_causal_omegaTilde hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ hcont hmod 0 1
    (.inl (by norm_num)) zero_lt_one).2
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, etaCausalMat_zero_one, Real.one_rpow,
    one_mul, div_one, show (1 / 2 : ℝ) + 3 / 4 = α by norm_num [α] ] at him
  have hrem_zero := tendsto_rpow_mul_isBigO_neg (a := 2) him (by norm_num)
  have hmain_zero : Tendsto (fun ωtilde : ℝ ↦ ωtilde ^ (2 : ℝ) *
      (η * psdImagAsympMain α ωtilde)) atTop (𝓝 0) := by
    have h1 := tendsto_bdd_mul_rpow_neg (g := fun ω ↦ -(α * (1 + Real.cos ω))) (C := |α| * 2)
      (p := -1) (fun ω ↦ by
        rw [abs_neg, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        linarith [abs_add_cos_le 1 ω, show |(1 : ℝ)| = 1 by norm_num]) (by norm_num)
    have h2 : Tendsto (fun ω : ℝ ↦ (psdAsympConst α * Real.cot (Real.pi * α / 2)) *
        ω ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
      rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num]
      simpa only [mul_zero] using (tendsto_const_nhds
        (x := psdAsympConst α * Real.cot (Real.pi * α / 2))).mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4))
    have h3 := tendsto_bdd_mul_rpow_neg
      (g := fun ω ↦ psdAsympConst α * (α + Real.cos ω - Real.sin ω * Real.cot (Real.pi * α / 2)))
      (C := |psdAsympConst α| * ((|α| + 1) + |Real.cot (Real.pi * α / 2)|)) (p := -5 / 4)
      (fun ω ↦ by
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |α + Real.cos ω - Real.sin ω * Real.cot (Real.pi * α / 2)|
            ≤ |α + Real.cos ω| + |Real.sin ω| * |Real.cot (Real.pi * α / 2)| := by
              simpa only [abs_mul] using abs_sub (α + Real.cos ω)
                (Real.sin ω * Real.cot (Real.pi * α / 2))
          _ ≤ _ := add_le_add (abs_add_cos_le _ _)
              (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))) (by norm_num)
    have hsum := ((h1.add h2).add h3).const_mul η
    rw [zero_add, zero_add, mul_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
    have hp1 : ω ^ (2 : ℝ) * ω ^ (-3 : ℝ) = ω ^ (-1 : ℝ) := by rw [← Real.rpow_add hω]; norm_num
    have hp2 : ω ^ (2 : ℝ) * ω ^ (-(α + 1)) = ω ^ (-1 / 4 : ℝ) := by
      rw [← Real.rpow_add hω]; norm_num [α]
    have hp3 : ω ^ (2 : ℝ) * ω ^ (-(α + 2)) = ω ^ (-5 / 4 : ℝ) := by
      rw [← Real.rpow_add hω]; norm_num [α]
    symm; rw [psdImagAsympMain_apply]
    linear_combination η * (-(α * (1 + Real.cos ω)) * hp1 +
      psdAsympConst α * Real.cot (Real.pi * α / 2) * hp2 +
      psdAsympConst α * (α + Real.cos ω - Real.sin ω * Real.cot (Real.pi * α / 2)) * hp3)
  refine ⟨Ω, mΩ, P, hP, Z, ⟨B₁, B₂, hB₁, hB₂, hind, hcont, hmod⟩, ?_,
    mul_ne_zero two_ne_zero ((eta12Causal_ne_zero_iff hH₁ hH₂ 1).mpr ⟨one_ne_zero, by norm_num⟩)⟩
  have h := hrem_zero.add hmain_zero; rw [zero_add] at h
  exact h.congr fun ωtilde ↦ by dsimp only [η]; ring

/-- Genuine-process witnesses for the long-horizon remark discrepancies (`T → ∞` at fixed `f = 1`):
(a) at `H₁ = H₂ = 1/4`, `σ₁ = σ₂ = 1`, `ρ = 0`, `j = k = 0`, the true limit of
`Re⟨S_{00}(1, T)⟩` is `psdAsympConst (1 / 2) ≠ 1`;
(b) at `H₁ = 1/2`, `H₂ = 3/4`, `σ₁ = σ₂ = 1`, `ρ = 0`, `j = 0`, `k = 1`, the true real cross-PSD
vanishes identically for all `T > 0`, refuting an unscaled `ρ`-independent second term. -/
theorem erratum_remark_long_horizon_lt_one :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → ℝ → Ω → ℝ),
      let hH : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Z j · ω)) ∧
          ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH hH 1 1 0 j t) ∧
      Tendsto (fun T : ℝ ↦ (∫ ω, trajPSD Z 0 0 1 T ω ∂P).re) atTop
        (𝓝 (psdAsympConst (1 / 2))) ∧
      psdAsympConst (1 / 2) ≠ 1) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : Fin 2 → ℝ → Ω → ℝ),
      let hH₁ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      let hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      (∃ (B₁ B₂ : ℝ → Ω → ℝ) (hB₁ : IsTwoSidedFBM (1 / 2) B₁ P)
          (hB₂ : IsTwoSidedFBM (1 / 2) B₂ P),
          IndepFun (fun ω s ↦ B₁ s ω) (fun ω s ↦ B₂ s ω) P ∧
          (∀ j ω, Continuous (Z j · ω)) ∧
          ∀ j t, Z j t =ᵐ[P] causal2DFbmL2 hB₁ hB₂ hH₁ hH₂ 1 1 0 j t) ∧
      ∀ T : ℝ, 0 < T → (∫ ω, trajPSD Z 0 1 1 T ω ∂P).re = 0) := by
  obtain ⟨Ω, mΩ, P, hP, B₁, B₂, hB₁, hB₂, hind⟩ := exists_indep_twoSidedFBM_half
  have hρ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · have hH : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨Z, hcont, hmod, _, _, _⟩ := exists_continuous_causal2DFbm hB₁ hB₂ hind hH hH 1 1 hρ
    have hlt := psd_long_horizon_lt_one_causal hB₁ hB₂ hind hH hH 1 1 hρ hcont hmod 0 0
      (by norm_num) zero_lt_one
    simp only [↓reduceIte, rhoCausalMat_diag, one_mul, mul_one, one_pow, div_one, Real.one_rpow,
      show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at hlt
    have hTpow : Tendsto (fun T : ℝ ↦ T ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]; exact tendsto_rpow_neg_atTop (by norm_num)
    have hdiff_zero : Tendsto (fun T : ℝ ↦ (∫ ω, trajPSD Z 0 0 1 T ω ∂P).re -
        (psdAsympConst (1 / 2) + T ^ (-1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (hlt.trans (isLittleO_rpow_rpow_of_lt (by norm_num : (-1 / 2 : ℝ) < 0))
        ).tendsto_div_nhds_zero
    refine ⟨Ω, mΩ, P, hP, Z, ⟨B₁, B₂, hB₁, hB₂, hind, hcont, hmod⟩, ?_, ?_⟩
    · have h := hdiff_zero.add ((tendsto_const_nhds (x := psdAsympConst (1 / 2))).add hTpow)
      rw [zero_add, add_zero] at h; exact h.congr fun T ↦ by ring
    · rw [psdAsympConst_def, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        show Real.pi * (1 / 2) / 2 = Real.pi / 4 by ring, Real.sin_pi_div_four]
      have hsq : ((1 / 2 : ℝ) * Real.sqrt Real.pi * (Real.sqrt 2 / 2)) ^ 2 < 1 := by
        calc ((1 / 2 : ℝ) * Real.sqrt Real.pi * (Real.sqrt 2 / 2)) ^ 2
            = (Real.sqrt Real.pi) ^ 2 * (Real.sqrt 2) ^ 2 / 16 := by ring
          _ = Real.pi * 2 / 16 := by rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num)]
          _ < 4 * 2 / 16 := by linarith [Real.pi_lt_four]
          _ < 1 := by norm_num
      intro heq; rw [heq] at hsq; norm_num at hsq
  · have hH₁ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hH₂ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨Z, hcont, hmod, _, _, _⟩ := exists_continuous_causal2DFbm hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ
    refine ⟨Ω, mΩ, P, hP, Z, ⟨B₁, B₂, hB₁, hB₂, hind, hcont, hmod⟩, fun T hT ↦ ?_⟩
    rw [(integral_trajPSD_causal_eq hB₁ hB₂ hind hH₁ hH₂ 1 1 hρ hcont hmod 0 1
      (.inl (by norm_num)) hT one_ne_zero).2]
    simp [rho12Causal_def]

end Papers.arxiv_2509_07537
