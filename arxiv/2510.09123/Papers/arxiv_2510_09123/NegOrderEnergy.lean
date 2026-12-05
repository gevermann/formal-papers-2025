module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennaro Auricchio, Giuseppe Toscani,
   "Energy distance and evolution problems: a promising tool for kinetic equations",
   arXiv:2510.09123, https://arxiv.org/abs/2510.09123v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2510_09123.EnergyDistance

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Negative-Order Energy Distance and Stein–Weiss Riesz Kernel Identity

This module formalizes the negative-order energy distance `E_{-(2-α)}(f, g)` (`n ≥ 2`, `0 < α < 2`)
and its Fourier representation from Section 4 of Auricchio and Toscani, *"Energy distance and
evolution problems: a promising tool for kinetic equations"* (`arXiv:2510.09123`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2510_09123.rieszKernelNeg`, `Papers.arxiv_2510_09123.rieszKernelFourier`,
  `Papers.arxiv_2510_09123.tendsto_integral_rieszKernelNeg_mul_exp_fourier`,
  `Papers.arxiv_2510_09123.negOrderEnergyConst`,
  `Papers.arxiv_2510_09123.energyDistConst_div_negOrderEnergyConst`: the singular interaction
  kernel `W_α(x) = ‖x‖^{-(2 - α)}`, its regularized Stein–Weiss Fourier transform `Ŵ_α(ξ)`, the
  negative-order Fourier constant `d_{n,α}`, and `c_{n,α} / d_{n,α} = α (n - 2 + α)`.
* `Papers.arxiv_2510_09123.negEnergyDistDensity`,
  `Papers.arxiv_2510_09123.negEnergyDistDensity_eq_three_terms`,
  `Papers.arxiv_2510_09123.negEnergyDistDensity_eq_fourier`,
  `Papers.arxiv_2510_09123.negEnergyDistDensity_nonneg`: the negative-order energy distance
  `E_{-(2-α)}(f, g)`, its three-term expansion, its Fourier representation
  `d_{n,α} ∫ |f̂(ξ) - ĝ(ξ)|² / |ξ|^{n-2+α} dξ`, and its nonnegativity.

## Source correspondence

- `Energy-RM.tex`, Section 4 (`\label{sec:RN}`, lines 519–545):
  - Eq. `(4.10)`–`(4.14)`: `rieszKernelNeg`, `rieszKernelFourier`,
    `tendsto_integral_rieszKernelNeg_mul_exp_fourier`, `negOrderEnergyConst`,
    `negEnergyDistDensity`, `negEnergyDistDensity_eq_fourier`, `negEnergyDistDensity_nonneg`,
    `negEnergyDistDensity_eq_three_terms`.
- `Energy-RM.tex`, Section 5 (`\label{sec:heat}`, line 578):
  - Ratio `c_{n,α} / d_{n,α}` in Eq. `(5.3)`:
    `energyDistConst_div_negOrderEnergyConst`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Metric Set Filter InnerProductSpace
open scoped Real ENNReal RealInnerProductSpace FourierTransform Topology

namespace Papers.arxiv_2510_09123

noncomputable section

section NegOrderEnergy

/-- The Riesz-type singular kernel `W_α(x) = ‖x‖ ^ (-(2 - α))`. -/
def rieszKernelNeg {E : Type*} [NormedAddCommGroup E] (α : ℝ) (x : E) : ℝ :=
  ‖x‖ ^ (-(2 - α))

lemma rieszKernelNeg_def {E : Type*} [NormedAddCommGroup E] (α : ℝ) (x : E) :
    rieszKernelNeg α x = ‖x‖ ^ (-(2 - α)) := rfl

/-- Stein–Weiss Fourier transform value of the Riesz kernel `W_α`:
`Ŵ_α(ξ) = π^{n/2} 2^{n - 2 + α} Γ((n - 2 + α) / 2) / Γ((2 - α) / 2) * |ξ|^{-(n - 2 + α)}`. -/
def rieszKernelFourier (n : ℕ) (α : ℝ) (ξNorm : ℝ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) - 2 + α) *
    Real.Gamma (((n : ℝ) - 2 + α) / 2) / Real.Gamma ((2 - α) / 2) *
    ξNorm ^ (-((n : ℝ) - 2 + α))

/-- Negative-order energy distance Fourier normalizing constant:
`d_{n, α} = 2^α / (4 π^{n/2}) * Γ((n - 2 + α) / 2) / Γ((2 - α) / 2)`. -/
def negOrderEnergyConst (n : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ α / (4 * Real.pi ^ ((n : ℝ) / 2)) *
    Real.Gamma (((n : ℝ) - 2 + α) / 2) / Real.Gamma ((2 - α) / 2)

lemma negOrderEnergyConst_def (n : ℕ) (α : ℝ) :
    negOrderEnergyConst n α =
      (2 : ℝ) ^ α / (4 * Real.pi ^ ((n : ℝ) / 2)) *
        Real.Gamma (((n : ℝ) - 2 + α) / 2) / Real.Gamma ((2 - α) / 2) := rfl

/-- Positivity of `d_{n, α}` for `n ≥ 2` and `0 < α < 2`. -/
theorem negOrderEnergyConst_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < negOrderEnergyConst n α := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < ((n : ℝ) - 2 + α) / 2 := by linarith
  have h2 : 0 < (2 - α) / 2 := by linarith
  have := Real.Gamma_pos_of_pos h1
  have := Real.Gamma_pos_of_pos h2
  rw [negOrderEnergyConst_def]
  positivity

/-- Relation between `energyDistConst n α` and `negOrderEnergyConst n α` for `n ≥ 2`, `0 < α < 2`:
`c_{n, α} / d_{n, α} = α (n - 2 + α)`. -/
theorem energyDistConst_div_negOrderEnergyConst {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) :
    energyDistConst n α / negOrderEnergyConst n α = α * ((n : ℝ) - 2 + α) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hna : 0 < ((n : ℝ) - 2 + α) / 2 := by linarith
  have h2a : 0 < (2 - α) / 2 := by linarith
  have hΓ1 : Real.Gamma (((n : ℝ) - 2 + α) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hna).ne'
  have hΓ2 : Real.Gamma ((2 - α) / 2) ≠ 0 := (Real.Gamma_pos_of_pos h2a).ne'
  have hΓ_step : Real.Gamma (((n : ℝ) + α) / 2) =
      (((n : ℝ) - 2 + α) / 2) * Real.Gamma (((n : ℝ) - 2 + α) / 2) := by
    have heq : ((n : ℝ) + α) / 2 = ((n : ℝ) - 2 + α) / 2 + 1 := by ring
    rw [heq, Real.Gamma_add_one hna.ne']
  rw [energyDistConst_def, negOrderEnergyConst_def, hΓ_step]
  have hpi : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ α ≠ 0 := by positivity
  field_simp [hΓ1, hΓ2, hpi, h2]
  ring

private lemma ae_ne_prod_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 1 ≤ Module.finrank ℝ E) :
    ∀ᵐ p : E × E, p.1 ≠ p.2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  rw [Measure.volume_eq_prod E E, ae_iff]
  have hset : {p : E × E | ¬ p.1 ≠ p.2} = {p : E × E | p.1 = p.2} := by ext p; simp
  rw [hset, Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have hzero : ∀ x : E, (volume : Measure E) (Prod.mk x ⁻¹' {p : E × E | p.1 = p.2}) = 0 := by
    intro x
    have hpre : Prod.mk x ⁻¹' {p : E × E | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    rw [hpre, measure_singleton]
  simp_rw [hzero]
  simp

private lemma integrable_rexp_neg_mul_sq_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) : Integrable (fun ξ : E ↦ Real.exp (-s * ‖ξ‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (s : ℂ)) (by simpa using hs) 0 0
  have heq : (fun ξ : E ↦ Real.exp (-s * ‖ξ‖ ^ 2)) =
      fun ξ : E ↦ (Complex.exp (-(s : ℂ) * ‖ξ‖ ^ 2 + 0 * (⟪(0 : E), ξ⟫ : ℂ))).re := by
    ext ξ
    rw [zero_mul, add_zero, show -(s : ℂ) * (‖ξ‖ : ℂ) ^ 2 = ((-s * ‖ξ‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [heq]; exact Complex.reCLM.integrable_comp h

private lemma integral_cexp_neg_inner_mul_rexp_neg_mul_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs : 0 < s) (z : E) :
    ∫ ξ : E, Complex.exp (-(Complex.I * (⟪z, ξ⟫ : ℂ))) * (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) =
      (((Real.pi / s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖z‖ ^ 2 / (4 * s)) : ℝ) : ℂ) := by
  have hfour :
      ∫ ξ : E, Complex.exp (-(Complex.I * (⟪z, ξ⟫ : ℂ))) * (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) =
        𝓕 (fun ξ : E ↦ Complex.exp (-(s : ℂ) * ‖ξ‖ ^ 2)) ((2 * Real.pi)⁻¹ • z) := by
    rw [← TauCeti.integral_exp_smul_eq_fourier]
    congr 1 with ξ
    rw [smul_eq_mul, real_inner_comm z ξ, mul_comm Complex.I, Complex.ofReal_exp]
    congr 2; push_cast; ring
  rw [hfour, fourier_gaussian_innerProductSpace (show 0 < (s : ℂ).re from hs)]
  have hpi_s : ((Real.pi : ℂ) / s) ^ (Module.finrank ℝ E / 2 : ℂ) =
      (((Real.pi / s) ^ ((Module.finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]; congr 1; push_cast; rfl
  have hexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * ‖(2 * Real.pi)⁻¹ • z‖ ^ 2 / s) =
      ((Real.exp (-‖z‖ ^ 2 / (4 * s)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
    push_cast
    have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    field_simp [h1, h2]
    ring
  rw [hpi_s, hexp, Complex.ofReal_mul]

private lemma rieszKernelNeg_eq_gamma_integral {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα2 : α < 2) {x : E} (hx : x ≠ 0) :
    rieszKernelNeg α x = (Real.Gamma ((2 - α) / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ ((2 - α) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 * t)) := by
  have hba : 0 < (2 - α) / 2 := by linarith
  have hΓ := Real.Gamma_pos_of_pos hba
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hba hx2, one_div, Real.inv_rpow hx2.le,
    ← Real.rpow_neg hx2.le, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg x),
    Nat.cast_ofNat, rieszKernelNeg_def]
  have hexp : (2 : ℝ) * -((2 - α) / 2) = -(2 - α) := by ring
  rw [hexp, mul_comm (‖x‖ ^ (-(2 - α))), ← mul_assoc, inv_mul_cancel₀ hΓ.ne', one_mul]

private lemma integrableOn_rpow_mul_add_rpow_neg_Ioi {n : ℕ} (hn : 2 ≤ n) {α s : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦
      t ^ ((2 - α) / 2 - 1) * (Real.pi / (t + s)) ^ ((n : ℝ) / 2)) (Ioi 0) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hba : 0 < (2 - α) / 2 := by linarith
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      t ^ ((2 - α) / 2 - 1) * (Real.pi / (t + s)) ^ ((n : ℝ) / 2)) (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const _).mul
      ((measurable_const.div (measurable_id.add_const s)).pow_const _)).aestronglyMeasurable
  have hIoc : IntegrableOn (fun t : ℝ ↦
      t ^ ((2 - α) / 2 - 1) * (Real.pi / (t + s)) ^ ((n : ℝ) / 2)) (Ioc 0 1) := by
    have hi := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (2 - α) / 2 - 1)
      zero_lt_one).mpr (by linarith)
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at hi
    refine (hi.mul_const ((Real.pi / s) ^ ((n : ℝ) / 2))).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
      (Real.rpow_nonneg (by positivity) _))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le _)
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left Real.pi_pos.le hs (by linarith [ht0])) (by positivity)
  have hIoi : IntegrableOn (fun t : ℝ ↦
      t ^ ((2 - α) / 2 - 1) * (Real.pi / (t + s)) ^ ((n : ℝ) / 2)) (Ioi 1) := by
    have hi := (integrableOn_Ioi_rpow_iff (s := -(((n : ℝ) - 2 + α) / 2) - 1) one_pos).mpr
      (by linarith)
    refine (hi.const_mul (Real.pi ^ ((n : ℝ) / 2))).mono'
      (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht0.le _)
      (Real.rpow_nonneg (by positivity) _))]
    have hdiv : (Real.pi / (t + s)) ^ ((n : ℝ) / 2) ≤
        Real.pi ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) := by
      rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, ← Real.div_rpow Real.pi_pos.le ht0.le]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left Real.pi_pos.le ht0 (by linarith)) (by positivity)
    calc t ^ ((2 - α) / 2 - 1) * (Real.pi / (t + s)) ^ ((n : ℝ) / 2)
        ≤ t ^ ((2 - α) / 2 - 1) * (Real.pi ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2))) := by gcongr
      _ = Real.pi ^ ((n : ℝ) / 2) * t ^ (-(((n : ℝ) - 2 + α) / 2) - 1) := by
          rw [mul_left_comm, ← Real.rpow_add ht0]; congr 2; ring
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
  exact hIoc.union hIoi

private lemma tendsto_rpow_mul_exp_neg_div_zero {p A : ℝ} (hA : 0 < A) :
    Tendsto (fun s : ℝ ↦ s ^ p * Real.exp (-A / s)) (𝓝[>] 0) (𝓝 0) := by
  let m : ℕ := ⌈-p⌉₊
  have hcomp : Tendsto (fun u : ℝ ↦ u ^ (-p) * Real.exp (-A * u)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ (A * u) ^ m * Real.exp (-(A * u))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (tendsto_id.const_mul_atTop hA)
    have h1 :
        Tendsto (fun u : ℝ ↦ A⁻¹ ^ m * ((A * u) ^ m * Real.exp (-(A * u)))) atTop (𝓝 0) := by
      simpa using h0.const_mul (A⁻¹ ^ m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu1
      have hpow : u ^ (-p) ≤ u ^ m := by
        rw [← Real.rpow_natCast u m]
        exact Real.rpow_le_rpow_of_exponent_le hu1 (Nat.le_ceil _)
      have hmul : A⁻¹ ^ m * (A * u) ^ m = u ^ m := by
        rw [← mul_pow, inv_mul_cancel_left₀ hA.ne']
      calc u ^ (-p) * Real.exp (-A * u)
          ≤ u ^ m * Real.exp (-A * u) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = A⁻¹ ^ m * ((A * u) ^ m * Real.exp (-(A * u))) := by
            rw [← mul_assoc, hmul, neg_mul]
  refine (hcomp.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  dsimp only [Function.comp_apply]
  rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_neg, div_eq_mul_inv]

private lemma integral_rieszKernelNeg_mul_exp_fourier_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E) {α s : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hs : 0 < s) (ξ : E) :
    ∫ x : E, ((rieszKernelNeg α x * Real.exp (-s * ‖x‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) =
      (((Real.Gamma ((2 - α) / 2))⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ ((2 - α) / 2 - 1) * ((Real.pi / (t + s)) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖ξ‖ ^ 2 / (4 * (t + s)))) : ℝ) : ℂ) := by
  let n := Module.finrank ℝ E
  have hba : 0 < (2 - α) / 2 := by linarith
  have hΓ := Real.Gamma_pos_of_pos hba
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  let F : ℝ × E → ℂ := fun q ↦
    ((q.1 ^ ((2 - α) / 2 - 1) * Real.exp (-(q.1 + s) * ‖q.2‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (-(Complex.I * (⟪q.2, ξ⟫ : ℂ)))
  have hF_meas : AEStronglyMeasurable F ((volume.restrict (Ioi 0)).prod volume) := by
    refine ((Complex.continuous_ofReal.measurable.comp
      ((measurable_fst.pow_const _).mul
        (((measurable_fst.add_const s).neg.mul
          ((continuous_norm.comp continuous_snd).measurable.pow_const 2)).exp))).mul
      (Complex.continuous_exp.measurable.comp ?_)).aestronglyMeasurable
    exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      (continuous_snd.inner continuous_const).measurable)).neg
  have hF_int : Integrable F ((volume.restrict (Ioi 0)).prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hts : 0 < t + s := by linarith
      refine ((integrable_rexp_neg_mul_sq_norm (E := E) hts).const_mul
        (t ^ ((2 - α) / 2 - 1))).mono' ?_ (ae_of_all _ fun x ↦ ?_)
      · dsimp only [F]
        exact ((Complex.continuous_ofReal.comp
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_norm.pow 2))))).mul
          (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp
              (continuous_id.inner continuous_const))).neg)).aestronglyMeasurable
      · dsimp only [F]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
            (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le),
          Complex.norm_exp, show (-(Complex.I * (⟪x, ξ⟫ : ℂ))).re = 0 by simp, Real.exp_zero,
          mul_one]
    · refine (integrableOn_rpow_mul_add_rpow_neg_Ioi hn hα0 hα2 hs).congr_fun ?_
        measurableSet_Ioi
      intro t (ht : 0 < t)
      have hts : 0 < t + s := by linarith
      have hnorm_eq : (fun x : E ↦ ‖F (t, x)‖) =
          fun x : E ↦ t ^ ((2 - α) / 2 - 1) * Real.exp (-(t + s) * ‖x‖ ^ 2) := by
        ext x; dsimp only [F]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
            (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le),
          Complex.norm_exp, show (-(Complex.I * (⟪x, ξ⟫ : ℂ))).re = 0 by simp, Real.exp_zero,
          mul_one]
      dsimp only
      rw [hnorm_eq, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hts]
  have hswap := integral_integral_swap (f := fun t x ↦ F (t, x)) hF_int
  have hlhs : ∫ x : E, ∫ t in Ioi (0 : ℝ), F (t, x) =
      ((Real.Gamma ((2 - α) / 2) : ℝ) : ℂ) * ∫ x : E,
        ((rieszKernelNeg α x * Real.exp (-s * ‖x‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) := by
    rw [← Complex.real_smul, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x (hx : x ≠ 0)
    have hsplit : (fun t : ℝ ↦ F (t, x)) = fun t : ℝ ↦
        ((t ^ ((2 - α) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 * t)) : ℝ) : ℂ) *
          ((Real.exp (-s * ‖x‖ ^ 2) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) := by
      ext t; dsimp only [F]
      rw [← Complex.ofReal_mul]
      congr 1; congr 1
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ congrFun hsplit t),
      integral_mul_const, integral_mul_const, integral_complex_ofReal]
    have hgam := rieszKernelNeg_eq_gamma_integral (E := E) hα2 hx
    have hmul : ∫ t in Ioi (0 : ℝ), t ^ ((2 - α) / 2 - 1) * Real.exp (-(‖x‖ ^ 2 * t)) =
        Real.Gamma ((2 - α) / 2) * rieszKernelNeg α x := by
      rw [hgam, ← mul_assoc, mul_inv_cancel₀ hΓ.ne', one_mul]
    rw [hmul, Complex.real_smul]
    push_cast; ring
  have hrhs : ∫ t in Ioi (0 : ℝ), ∫ x : E, F (t, x) =
      (((∫ t in Ioi (0 : ℝ), t ^ ((2 - α) / 2 - 1) * ((Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
        Real.exp (-‖ξ‖ ^ 2 / (4 * (t + s)))) : ℝ) : ℂ)) := by
    have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫ x : E, F (t, x) =
        (((t ^ ((2 - α) / 2 - 1) * ((Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
          Real.exp (-‖ξ‖ ^ 2 / (4 * (t + s)))) : ℝ) : ℂ)) := by
      intro t (ht : 0 < t)
      have hts : 0 < t + s := by linarith
      have heq : (fun x : E ↦ F (t, x)) = fun x : E ↦
          ((t ^ ((2 - α) / 2 - 1) : ℝ) : ℂ) *
            (Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) *
              (Real.exp (-(t + s) * ‖x‖ ^ 2) : ℂ)) := by
        ext x; dsimp only [F]
        rw [Complex.ofReal_mul, mul_assoc]
        congr 1
        rw [mul_comm]
      rw [heq, integral_const_mul]
      have hneg : ∫ x : E, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) *
            (Real.exp (-(t + s) * ‖x‖ ^ 2) : ℂ) =
          (((Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
            Real.exp (-‖ξ‖ ^ 2 / (4 * (t + s))) : ℝ) : ℂ) := by
        have hswap_in : (fun x : E ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) *
              (Real.exp (-(t + s) * ‖x‖ ^ 2) : ℂ)) =
            fun x : E ↦ Complex.exp (-(Complex.I * (⟪ξ, x⟫ : ℂ))) *
              (Real.exp (-(t + s) * ‖x‖ ^ 2) : ℂ) := by
          ext x; rw [real_inner_comm]
        rw [hswap_in, integral_cexp_neg_inner_mul_rexp_neg_mul_sq hts ξ]
      rw [hneg, ← Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal]
  have heq := hlhs.symm.trans (hswap.symm.trans hrhs)
  have hΓC : (Real.Gamma ((2 - α) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_inv]
  apply mul_left_cancel₀ hΓC
  rw [← mul_assoc, mul_inv_cancel₀ hΓC, one_mul]
  exact heq

/-- Gaussian-regularized Stein–Weiss Fourier transform of `W_α(x) = ‖x‖^{-(2-α)}`
for `n = dim E ≥ 2`, `0 < α < 2`, and `ξ ≠ 0`:
`lim_{s → 0⁺} ∫ ‖x‖^{-(2-α)} exp(-s ‖x‖²) exp(-i ⟪x, ξ⟫) dx = Ŵ_α(ξ)`. -/
theorem tendsto_integral_rieszKernelNeg_mul_exp_fourier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {ξ : E} (hξ : ξ ≠ 0) :
    Tendsto (fun s : ℝ ↦
        ∫ x : E, ((rieszKernelNeg α x * Real.exp (-s * ‖x‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))))
      (𝓝[>] 0)
      (𝓝 ((rieszKernelFourier (Module.finrank ℝ E) α ‖ξ‖ : ℝ) : ℂ)) := by
  let n := Module.finrank ℝ E
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hba : 0 < (2 - α) / 2 := by linarith
  have hna : 0 < ((n : ℝ) - 2 + α) / 2 := by linarith
  have hΓ := Real.Gamma_pos_of_pos hba
  let A : ℝ := ‖ξ‖ ^ 2 / 4
  have hA : 0 < A := by positivity
  let g : ℝ → ℝ → ℝ := fun s t ↦
    t ^ ((2 - α) / 2 - 1) * ((Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
      Real.exp (-‖ξ‖ ^ 2 / (4 * (t + s))))
  have hg_int (s : ℝ) (hs : 0 < s) : IntegrableOn (g s) (Ioi 0) := by
    refine (integrableOn_rpow_mul_add_rpow_neg_Ioi hn hα0 hα2 hs).mono' ?_ ?_
    · exact ((measurable_id.pow_const _).mul
        (((measurable_const.div (measurable_id.add_const s)).pow_const _).mul
          ((measurable_const.div
            ((measurable_id.add_const s).const_mul 4)).exp))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hts : 0 < t + s := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le))]
      have hexp : Real.exp (-‖ξ‖ ^ 2 / (4 * (t + s))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      calc g s t ≤ t ^ ((2 - α) / 2 - 1) * ((Real.pi / (t + s)) ^ ((n : ℝ) / 2) * 1) := by
            dsimp only [g]; gcongr
        _ = t ^ ((2 - α) / 2 - 1) * (Real.pi / (t + s)) ^ ((n : ℝ) / 2) := by ring
  have hIoc_tend : Tendsto (fun s : ℝ ↦ ∫ t in Ioc 0 s, g s t) (𝓝[>] 0) (𝓝 0) := by
    let C0 : ℝ := Real.pi ^ ((n : ℝ) / 2) / ((2 - α) / 2)
    have ht0 : Tendsto (fun s : ℝ ↦ C0 * (s ^ ((2 - α) / 2 - (n : ℝ) / 2) *
        Real.exp (-(A / 2) / s))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_div_zero (p := (2 - α) / 2 - (n : ℝ) / 2)
        (half_pos hA)).const_mul C0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ ?_
      have hts : 0 < t + s := by linarith [ht.1]
      exact mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (mul_nonneg (Real.rpow_nonneg (div_nonneg Real.pi_pos.le hts.le) _) (Real.exp_pos _).le)
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hi1 : IntegrableOn (fun t : ℝ ↦
          t ^ ((2 - α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
            Real.exp (-(A / 2) / s))) (Ioc 0 s) := by
        have hbase := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (2 - α) / 2 - 1)
          hs).mpr (by linarith)
        rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at hbase
        exact hbase.mul_const _
      have hle : ∫ t in Ioc 0 s, g s t ≤ ∫ t in Ioc 0 s,
          t ^ ((2 - α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
            Real.exp (-(A / 2) / s)) := by
        refine setIntegral_mono_on ((hg_int s hs).mono_set Ioc_subset_Ioi_self) hi1
          measurableSet_Ioc fun t ht ↦ ?_
        dsimp only [g]
        have ht0 : 0 < t := ht.1
        have h1 : (Real.pi / (t + s)) ^ ((n : ℝ) / 2) ≤ (Real.pi / s) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_left Real.pi_pos.le hs (by linarith)) (by positivity)
        have h2 : Real.exp (-‖ξ‖ ^ 2 / (4 * (t + s))) ≤ Real.exp (-(A / 2) / s) := by
          refine Real.exp_le_exp.mpr ?_
          rw [show -(A / 2) / s = -‖ξ‖ ^ 2 / (4 * (2 * s)) by simp only [A]; ring]
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2])
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity))
          (Real.rpow_nonneg ht0.le _)
      refine hle.trans_eq ?_
      rw [integral_mul_const, integral_Ioc_eq_integral_Ioo,
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < (2 - α) / 2 - 1)),
        show (2 - α) / 2 - 1 + 1 = (2 - α) / 2 by ring, Real.zero_rpow hba.ne', sub_zero,
        Real.div_rpow Real.pi_pos.le hs.le]
      have hsp : s ^ ((2 - α) / 2) / ((2 - α) / 2) * (Real.pi ^ ((n : ℝ) / 2) /
          s ^ ((n : ℝ) / 2)) = C0 * s ^ ((2 - α) / 2 - (n : ℝ) / 2) := by
        rw [Real.rpow_sub hs]; simp only [C0]; ring
      calc (s ^ ((2 - α) / 2) / ((2 - α) / 2)) *
            (Real.pi ^ ((n : ℝ) / 2) / s ^ ((n : ℝ) / 2) * Real.exp (-(A / 2) / s))
          = (s ^ ((2 - α) / 2) / ((2 - α) / 2) * (Real.pi ^ ((n : ℝ) / 2) /
              s ^ ((n : ℝ) / 2))) * Real.exp (-(A / 2) / s) := by ring
        _ = C0 * (s ^ ((2 - α) / 2 - (n : ℝ) / 2) * Real.exp (-(A / 2) / s)) := by
            rw [hsp, mul_assoc]
  let bound : ℝ → ℝ := fun u ↦
    (2 : ℝ) ^ (α / 2) * Real.pi ^ ((n : ℝ) / 2) *
      (u ^ (-(((n : ℝ) - 2 + α) / 2) - 1) * Real.exp (-A / u))
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have h : IntegrableOn (fun x : ℝ ↦ x ^ (-(((n : ℝ) - 2 + α) / 2 + 1)) * Real.exp (-(A / x)))
        (Ioi 0) := TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi hna hA
    refine IntegrableOn.congr_fun (h.const_mul ((2 : ℝ) ^ (α / 2) * Real.pi ^ ((n : ℝ) / 2)))
      (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [bound]; rw [neg_div]; ring_nf
  have hIoi_eq (s : ℝ) (hs : 0 < s) :
      ∫ t in Ioi s, g s t =
        ∫ u in Ioi (0 : ℝ), if 2 * s < u then (u - s) ^ ((2 - α) / 2 - 1) *
          ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u))) else 0 := by
    have hshift : ∫ t in Ioi s, g s t = ∫ u in Ioi (2 * s),
        (u - s) ^ ((2 - α) / 2 - 1) *
          ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u))) := by
      have hmp := measurePreserving_sub_right (volume : Measure ℝ) s
      have hemb := (MeasurableEquiv.subRight s).measurableEmbedding
      have hpre : (· - s) ⁻¹' Ioi s = Ioi (2 * s) := by
        ext u; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
      rw [← hmp.setIntegral_preimage_emb hemb (g s) (Ioi s), hpre]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        dsimp only [g]; rw [sub_add_cancel]
    rw [hshift, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    congr 1 with u; simp only [indicator, mem_Ioi]; split_ifs with h1 h2 h2 <;> try rfl
    · exact False.elim (h2 (by linarith))
  have hIoi_tend : Tendsto (fun s : ℝ ↦ ∫ t in Ioi s, g s t) (𝓝[>] 0)
      (𝓝 (Real.pi ^ ((n : ℝ) / 2) * ((1 / A) ^ (((n : ℝ) - 2 + α) / 2) *
        Real.Gamma (((n : ℝ) - 2 + α) / 2)))) := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ t in Ioi s, g s t =
        ∫ u in Ioi (0 : ℝ), if 2 * s < u then (u - s) ^ ((2 - α) / 2 - 1) *
          ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u))) else 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hIoi_eq s hs
    rw [tendsto_congr' hev]
    have hlim_val : Real.pi ^ ((n : ℝ) / 2) * ((1 / A) ^ (((n : ℝ) - 2 + α) / 2) *
          Real.Gamma (((n : ℝ) - 2 + α) / 2)) =
        ∫ u in Ioi (0 : ℝ), u ^ ((2 - α) / 2 - 1) *
          ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u))) := by
      rw [← TauCeti.integral_rpow_mul_exp_neg_div_Ioi hna hA, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have hdiv : Real.pi ^ ((n : ℝ) / 2) * u ^ (-((n : ℝ) / 2)) =
          (Real.pi / u) ^ ((n : ℝ) / 2) := by
        rw [Real.div_rpow Real.pi_pos.le hu.le, div_eq_mul_inv, Real.rpow_neg hu.le]
        rfl
      have he : (2 - α) / 2 - 1 + -((n : ℝ) / 2) = -(((n : ℝ) - 2 + α) / 2 + 1) := by ring
      have hexpA : -(A / u) = -‖ξ‖ ^ 2 / (4 * u) := by simp only [A]; ring
      calc Real.pi ^ ((n : ℝ) / 2) * (u ^ (-(((n : ℝ) - 2 + α) / 2 + 1)) * Real.exp (-(A / u)))
          = Real.pi ^ ((n : ℝ) / 2) *
              (u ^ (((2 - α) / 2 - 1) + (-((n : ℝ) / 2))) * Real.exp (-(A / u))) := by rw [he]
        _ = Real.pi ^ ((n : ℝ) / 2) *
              ((u ^ ((2 - α) / 2 - 1) * u ^ (-((n : ℝ) / 2))) * Real.exp (-(A / u))) := by
            rw [Real.rpow_add hu]
        _ = u ^ ((2 - α) / 2 - 1) *
              ((Real.pi ^ ((n : ℝ) / 2) * u ^ (-((n : ℝ) / 2))) * Real.exp (-(A / u))) := by ring
        _ = u ^ ((2 - α) / 2 - 1) *
              ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u))) := by
            rw [hdiv, hexpA]
    rw [hlim_val]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      refine (Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_
        measurable_const).aestronglyMeasurable
      exact ((measurable_id.sub_const s).pow_const _).mul
        (((measurable_const.div measurable_id).pow_const _).mul
          ((measurable_const.div (measurable_id.const_mul 4)).exp))
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      split_ifs with hsu
      · have hus : 0 < u - s := by linarith
        have hu2 : u / 2 ≤ u - s := by linarith [hsu]
        have hpow_le : (u - s) ^ ((2 - α) / 2 - 1) ≤
            (2 : ℝ) ^ (α / 2) * u ^ ((2 - α) / 2 - 1) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < u / 2) hu2
            (by linarith : (2 - α) / 2 - 1 ≤ 0)
          refine h1.trans_eq ?_
          rw [show (2 - α) / 2 - 1 = -(α / 2) by ring, div_eq_mul_inv,
            Real.mul_rpow hu.le (by positivity), Real.inv_rpow zero_le_two,
            Real.rpow_neg zero_le_two, inv_inv, Real.rpow_neg hu.le]
          ring
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hus.le _)
          (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le))]
        have he : ((2 - α) / 2 - 1) + (-((n : ℝ) / 2)) = -(((n : ℝ) - 2 + α) / 2) - 1 := by ring
        have hexpA : -‖ξ‖ ^ 2 / (4 * u) = -A / u := by simp only [A]; ring
        have hdiv_u : (Real.pi / u) ^ ((n : ℝ) / 2) =
            Real.pi ^ ((n : ℝ) / 2) * u ^ (-((n : ℝ) / 2)) := by
          rw [Real.div_rpow Real.pi_pos.le hu.le, div_eq_mul_inv, Real.rpow_neg hu.le]
        calc (u - s) ^ ((2 - α) / 2 - 1) *
              ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u)))
            ≤ ((2 : ℝ) ^ (α / 2) * u ^ ((2 - α) / 2 - 1)) *
                ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u))) := by gcongr
          _ = ((2 : ℝ) ^ (α / 2) * u ^ ((2 - α) / 2 - 1)) *
                ((Real.pi ^ ((n : ℝ) / 2) * u ^ (-((n : ℝ) / 2))) * Real.exp (-A / u)) := by
              rw [hdiv_u, hexpA]
          _ = (2 : ℝ) ^ (α / 2) * Real.pi ^ ((n : ℝ) / 2) *
                ((u ^ ((2 - α) / 2 - 1) * u ^ (-((n : ℝ) / 2))) * Real.exp (-A / u)) := by
              ring
          _ = bound u := by rw [← Real.rpow_add hu, he]
      · rw [norm_zero]; dsimp only [bound]
        exact mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hev_u : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          (if 2 * s < u then (u - s) ^ ((2 - α) / 2 - 1) *
            ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u))) else 0) =
          (u - s) ^ ((2 - α) / 2 - 1) *
            ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u))) := by
        filter_upwards [Ioo_mem_nhdsGT (half_pos hu)] with s hs
        rw [ite_eq_left (by linarith [hs.2])]
      rw [tendsto_congr' hev_u]
      have hcont : ContinuousAt (fun s : ℝ ↦ (u - s) ^ ((2 - α) / 2 - 1) *
            ((Real.pi / u) ^ ((n : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / (4 * u)))) 0 :=
        ((continuousAt_const.sub continuousAt_id).rpow_const
          (Or.inl (by simp [hu.ne']))).mul continuousAt_const
      simpa only [sub_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_tend : Tendsto (fun s : ℝ ↦ ∫ t in Ioi 0, g s t) (𝓝[>] 0)
      (𝓝 (Real.pi ^ ((n : ℝ) / 2) * ((1 / A) ^ (((n : ℝ) - 2 + α) / 2) *
        Real.Gamma (((n : ℝ) - 2 + α) / 2)))) := by
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∫ t in Ioi 0, g s t = (∫ t in Ioc 0 s, g s t) + (∫ t in Ioi s, g s t) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [← Ioc_union_Ioi_eq_Ioi hs.le,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((hg_int s hs).mono_set Ioc_subset_Ioi_self)
          ((hg_int s hs).mono_set (Ioi_subset_Ioi hs.le))]
    rw [tendsto_congr' hev]
    simpa only [zero_add] using hIoc_tend.add hIoi_tend
  have heq_f : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∫ x : E, ((rieszKernelNeg α x * Real.exp (-s * ‖x‖ ^ 2) : ℝ) : ℂ) *
        Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))) =
      (((Real.Gamma ((2 - α) / 2))⁻¹ * ∫ t in Ioi 0, g s t : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact integral_rieszKernelNeg_mul_exp_fourier_eq hn hα0 hα2 hs ξ
  rw [tendsto_congr' heq_f]
  have hpow_A : (1 / A) ^ (((n : ℝ) - 2 + α) / 2) =
      (2 : ℝ) ^ ((n : ℝ) - 2 + α) * ‖ξ‖ ^ (-((n : ℝ) - 2 + α)) := by
    have h1A : 1 / A = (2 / ‖ξ‖) ^ (2 : ℕ) := by simp only [A]; field_simp; ring
    rw [h1A, ← Real.rpow_natCast (2 / ‖ξ‖) 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, Real.div_rpow zero_le_two (norm_nonneg ξ),
      div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg ξ)]
  have hlim_c : Tendsto (fun s : ℝ ↦
        (((Real.Gamma ((2 - α) / 2))⁻¹ * ∫ t in Ioi 0, g s t : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (((Real.Gamma ((2 - α) / 2))⁻¹ * (Real.pi ^ ((n : ℝ) / 2) *
        ((1 / A) ^ (((n : ℝ) - 2 + α) / 2) *
          Real.Gamma (((n : ℝ) - 2 + α) / 2))) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hsum_tend.const_mul (Real.Gamma ((2 - α) / 2))⁻¹)
  have heq_c : ((Real.Gamma ((2 - α) / 2))⁻¹ * (Real.pi ^ ((n : ℝ) / 2) *
      ((1 / A) ^ (((n : ℝ) - 2 + α) / 2) * Real.Gamma (((n : ℝ) - 2 + α) / 2)))) =
      rieszKernelFourier n α ‖ξ‖ := by
    rw [hpow_A, rieszKernelFourier]; ring
  rwa [heq_c] at hlim_c

/-- Negative-order energy distance of order `-(2 - α)` between two densities `f, g : E → ℝ`:
`E_{-(2-α)}(f, g) = ∫_{E × E} ‖x - y‖^{-(2 - α)} (f(y) - g(y)) (f(x) - g(x)) dx dy`. -/
def negEnergyDistDensity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) (f g : E → ℝ) : ℝ :=
  ∫ p : E × E, ‖p.1 - p.2‖ ^ (-(2 - α)) * ((f p.2 - g p.2) * (f p.1 - g p.1))

lemma negEnergyDistDensity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) (f g : E → ℝ) :
    negEnergyDistDensity α f g =
      ∫ p : E × E, ‖p.1 - p.2‖ ^ (-(2 - α)) * ((f p.2 - g p.2) * (f p.1 - g p.1)) := rfl

@[simp]
theorem negEnergyDistDensity_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) (f : E → ℝ) : negEnergyDistDensity α f f = 0 := by
  simp [negEnergyDistDensity_def]

theorem negEnergyDistDensity_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) (f g : E → ℝ) :
    negEnergyDistDensity α f g = negEnergyDistDensity α g f := by
  rw [negEnergyDistDensity_def, negEnergyDistDensity_def]
  congr 1 with p; ring

/-- Product integrability of `‖p.1 - p.2‖ ^ s * (h₁ p.1 * h₂ p.2)` for `-(finrank ℝ E) < s ≤ 0`
when `h₁` is integrable and `h₂` is bounded and integrable. -/
theorem integrable_norm_sub_rpow_mul_prod_of_nonpos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : ℝ} (hs_lo : -(Module.finrank ℝ E : ℝ) < s) (hs_hi : s ≤ 0) {h₁ h₂ : E → ℝ}
    (hh₁ : Integrable h₁) (hh₂ : Integrable h₂) (hM : ∃ M : ℝ, ∀ y : E, |h₂ y| ≤ M) :
    Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ s * (h₁ p.1 * h₂ p.2)) := by
  obtain ⟨M, hM⟩ := hM
  have hM0 : 0 ≤ M := (abs_nonneg (h₂ 0)).trans (hM 0)
  let B : E → ℝ := (ball (0 : E) 1).indicator fun w ↦ ‖w‖ ^ s
  have hB_int : Integrable B :=
    (TauCeti.integrableOn_norm_rpow_ball (E := E) (mu := volume) hs_lo
      (R := 1)).integrable_indicator measurableSet_ball
  have hB_meas : Measurable B :=
    (continuous_norm.measurable.pow_const s).indicator measurableSet_ball
  have hB_nn (z : E) : 0 ≤ B z :=
    indicator_nonneg (fun w _ ↦ Real.rpow_nonneg (norm_nonneg w) s) z
  have h_near : Integrable (fun p : E × E ↦ (M * |h₁ p.1|) * B (p.1 - p.2)) := by
    rw [Measure.volume_eq_prod E E]
    have hm : AEStronglyMeasurable (fun p : E × E ↦ (M * |h₁ p.1|) * B (p.1 - p.2))
        (volume.prod volume) :=
      ((hh₁.norm.const_mul M).aestronglyMeasurable.comp_fst).mul
        (hB_meas.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    rw [integrable_prod_iff hm]
    refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
    · have hsub : Integrable (fun y : E ↦ B (x - y)) := hB_int.comp_sub_left x
      exact hsub.const_mul (M * |h₁ x|)
    · have hnorm_x : (fun x : E ↦ ∫ y : E, ‖(M * |h₁ x|) * B (x - y)‖) =
          fun x ↦ (∫ z : E, B z) * (M * |h₁ x|) := by
        ext x
        have heq : (fun y : E ↦ ‖(M * |h₁ x|) * B (x - y)‖) =
            fun y ↦ (M * |h₁ x|) * B (x - y) := by
          ext y
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM0 (abs_nonneg _)) (hB_nn _))]
        rw [heq, integral_const_mul, integral_sub_left_eq_self B volume x, mul_comm]
      rw [hnorm_x]
      exact (hh₁.norm.const_mul M).const_mul (∫ z : E, B z)
  have h_far : Integrable (fun p : E × E ↦ |h₁ p.1| * |h₂ p.2|) := by
    rw [Measure.volume_eq_prod E E]
    convert hh₁.norm.mul_prod hh₂.norm
  have hm_f : AEStronglyMeasurable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ s * (h₁ p.1 * h₂ p.2))
      volume :=
    ((continuous_fst.sub continuous_snd).norm.measurable.pow_const s).aestronglyMeasurable.mul
      (hh₁.aestronglyMeasurable.comp_fst.mul hh₂.aestronglyMeasurable.comp_snd)
  refine (h_near.add h_far).mono' hm_f (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) s), abs_mul]
  have hK : ‖p.1 - p.2‖ ^ s ≤ B (p.1 - p.2) + 1 := by
    by_cases hmem : p.1 - p.2 ∈ ball (0 : E) 1
    · rw [show B (p.1 - p.2) = ‖p.1 - p.2‖ ^ s from indicator_of_mem hmem _]
      linarith
    · rw [show B (p.1 - p.2) = 0 from indicator_of_notMem hmem _, zero_add]
      rw [mem_ball_zero_iff, not_lt] at hmem
      exact Real.rpow_le_one_of_one_le_of_nonpos hmem hs_hi
  calc ‖p.1 - p.2‖ ^ s * (|h₁ p.1| * |h₂ p.2|)
      ≤ (B (p.1 - p.2) + 1) * (|h₁ p.1| * |h₂ p.2|) := by gcongr
    _ = B (p.1 - p.2) * (|h₁ p.1| * |h₂ p.2|) + |h₁ p.1| * |h₂ p.2| := by ring
    _ ≤ B (p.1 - p.2) * (|h₁ p.1| * M) + |h₁ p.1| * |h₂ p.2| := by
        gcongr
        · exact hB_nn _
        · exact hM p.2
    _ = (M * |h₁ p.1|) * B (p.1 - p.2) + |h₁ p.1| * |h₂ p.2| := by ring

/-- Three-term expansion of `E_{-(2-α)}(f, g)`:
`∫ ‖x - y‖^{-(2-α)} f(x) f(y) + ∫ ‖x - y‖^{-(2-α)} g(x) g(y) - 2 ∫ ‖x - y‖^{-(2-α)} f(x) g(y)`. -/
theorem negEnergyDistDensity_eq_three_terms {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} {f g : E → ℝ}
    (iff_ : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * f p.2)))
    (igg : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * (g p.1 * g p.2)))
    (ifg : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * g p.2))) :
    negEnergyDistDensity α f g =
      (∫ p : E × E, ‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * f p.2)) +
        (∫ p : E × E, ‖p.1 - p.2‖ ^ (-(2 - α)) * (g p.1 * g p.2)) -
        2 * (∫ p : E × E, ‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * g p.2)) := by
  have igf : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * (g p.1 * f p.2)) := by
    rw [Measure.volume_eq_prod E E] at ifg ⊢
    have hswap := (Measure.measurePreserving_swap (μ := (volume : Measure E))
      (ν := (volume : Measure E))).integrable_comp_of_integrable ifg
    refine hswap.congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply, Prod.swap]
    rw [norm_sub_rev, mul_comm (f p.2)]
  have hswap : ∫ p : E × E, ‖p.1 - p.2‖ ^ (-(2 - α)) * (g p.1 * f p.2) =
      ∫ p : E × E, ‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * g p.2) := by
    rw [Measure.volume_eq_prod E E,
      ← integral_prod_swap (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * g p.2))]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [norm_sub_rev, mul_comm])
  have h12 : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * f p.2) +
      ‖p.1 - p.2‖ ^ (-(2 - α)) * (g p.1 * g p.2)) := iff_.add igg
  have h34 : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * g p.2) +
      ‖p.1 - p.2‖ ^ (-(2 - α)) * (g p.1 * f p.2)) := ifg.add igf
  have hdecomp :
      (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * ((f p.2 - g p.2) * (f p.1 - g p.1))) =
      fun p : E × E ↦
        (‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * f p.2) +
          ‖p.1 - p.2‖ ^ (-(2 - α)) * (g p.1 * g p.2)) -
        (‖p.1 - p.2‖ ^ (-(2 - α)) * (f p.1 * g p.2) +
          ‖p.1 - p.2‖ ^ (-(2 - α)) * (g p.1 * f p.2)) := by
    ext p; ring
  rw [negEnergyDistDensity_def, hdecomp, integral_sub h12 h34, integral_add iff_ igg,
    integral_add ifg igf, hswap]
  ring

private lemma integral_rpow_mul_exp_neg_div_Ioi_norm {n : ℕ} {α : ℝ}
    (hα2 : α < 2) (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
        ((Real.pi / s) ^ ((n : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * s)))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
          ((Real.pi / s) ^ ((n : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * s))) =
        Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (2 - α) * Real.Gamma ((2 - α) / 2) *
          r ^ (-(2 - α)) := by
  have h1a : 0 < (2 - α) / 2 := by linarith
  have h4r : 0 < r ^ 2 / 4 := by positivity
  have hi : IntegrableOn (fun t : ℝ ↦
      t ^ (-((2 - α) / 2 + 1)) * Real.exp (-(r ^ 2 / 4 / t))) (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi h1a h4r
  have hev := TauCeti.integral_rpow_mul_exp_neg_div_Ioi h1a h4r
  have heq : EqOn (fun s : ℝ ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
        ((Real.pi / s) ^ ((n : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * s))))
      (fun s : ℝ ↦ Real.pi ^ ((n : ℝ) / 2) *
        (s ^ (-((2 - α) / 2 + 1)) * Real.exp (-(r ^ 2 / 4 / s)))) (Ioi 0) := by
    intro s (hs : 0 < s)
    have hpow : (Real.pi / s) ^ ((n : ℝ) / 2) =
        Real.pi ^ ((n : ℝ) / 2) * s ^ (-((n : ℝ) / 2)) := by
      rw [Real.div_rpow Real.pi_pos.le hs.le, Real.rpow_neg hs.le, div_eq_mul_inv]
    have hexp1 : ((n : ℝ) - 2 + α) / 2 - 1 + -((n : ℝ) / 2) = -((2 - α) / 2 + 1) := by ring
    have hexp2 : -r ^ 2 / (4 * s) = -(r ^ 2 / 4 / s) := by ring
    calc s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
          ((Real.pi / s) ^ ((n : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * s)))
        = Real.pi ^ ((n : ℝ) / 2) *
            ((s ^ (((n : ℝ) - 2 + α) / 2 - 1) * s ^ (-((n : ℝ) / 2))) *
              Real.exp (-r ^ 2 / (4 * s))) := by rw [hpow]; ring
      _ = Real.pi ^ ((n : ℝ) / 2) *
            (s ^ (-((2 - α) / 2 + 1)) * Real.exp (-(r ^ 2 / 4 / s))) := by
          rw [← Real.rpow_add hs, hexp1, hexp2]
  refine ⟨IntegrableOn.congr_fun (hi.const_mul (Real.pi ^ ((n : ℝ) / 2)))
    heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hev]
  have hrpow : (1 / (r ^ 2 / 4)) ^ ((2 - α) / 2) = (2 : ℝ) ^ (2 - α) * r ^ (-(2 - α)) := by
    rw [one_div, inv_div, Real.div_rpow (by positivity) (sq_nonneg r),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
      ← Real.rpow_mul zero_le_two, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, div_eq_mul_inv, Real.rpow_neg hr.le]
  rw [hrpow]; ring

/-- Gaussian subordination identity for the negative-order energy distance:
for any `n = dim E ≥ 2`, `0 < α < 2`, and `h = f - g ∈ L¹(E)` with
`∫_{E × E} ‖x - y‖^{-(2 - α)} |h(x)| |h(y)| dx dy < ∞`, the weighted Fourier transform
`‖ĥ(ξ)‖² / ‖ξ‖^{n - 2 + α}` is integrable and
`E_{-(2-α)}(f, g) = d_{n,α} ∫_E ‖f̂(ξ) - ĝ(ξ)‖² / ‖ξ‖^{n - 2 + α} dξ`. -/
theorem negEnergyDistDensity_eq_fourier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h_abs : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * |(f p.1 - g p.1) *
      (f p.2 - g p.2)|)) :
    Integrable (fun ξ : E ↦
        ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
          ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) - 2 + α)) ∧
      negEnergyDistDensity α f g = negOrderEnergyConst (Module.finrank ℝ E) α *
        ∫ ξ : E, ‖paperCharFunDensity f ξ - paperCharFunDensity g ξ‖ ^ 2 /
          ‖ξ‖ ^ ((Module.finrank ℝ E : ℝ) - 2 + α) := by
  set n := Module.finrank ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  set h : E → ℝ := fun x ↦ f x - g x
  have hh : Integrable h := hf.sub hg
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hna_pos : 0 < ((n : ℝ) - 2 + α) / 2 := by linarith
  have hΓna : 0 < Real.Gamma (((n : ℝ) - 2 + α) / 2) := Real.Gamma_pos_of_pos hna_pos
  have hΓ2a : 0 < Real.Gamma ((2 - α) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hchar_sub (ξ : E) :
      paperCharFunDensity f ξ - paperCharFunDensity g ξ = paperCharFunDensity h ξ := by
    rw [paperCharFunDensity_def, paperCharFunDensity_def, paperCharFunDensity_def]
    have hi (u : E → ℝ) (hu : Integrable u) :
        Integrable (fun x : E ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (u x : ℂ)) := by
      refine (hu.norm.mono' ?_ (ae_of_all _ fun x ↦ ?_))
      · exact (by fun_prop : Continuous fun x : E ↦
          Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      · rw [norm_mul, Complex.norm_exp]
        simp [Complex.norm_real, Real.norm_eq_abs]
    rw [← integral_sub (hi f hf) (hi g hg)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [h, Complex.ofReal_sub]; ring
  have hcont_h : Continuous (paperCharFunDensity h) := by
    refine continuous_of_dominated (bound := fun x ↦ ‖h x‖) ?_ ?_ hh.norm ?_
    · intro ξ
      exact (by fun_prop : Continuous fun x : E ↦
        Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ)))).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hh.aestronglyMeasurable)
    · intro ξ; refine ae_of_all _ fun x ↦ ?_
      rw [norm_mul, Complex.norm_exp]; simp [Complex.norm_real]
    · exact ae_of_all _ fun x ↦ by fun_prop
  have hnorm_h (ξ : E) : ‖paperCharFunDensity h ξ‖ ≤ ∫ x, |h x| := by
    rw [paperCharFunDensity_def]
    calc ‖∫ x : E, Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (h x : ℂ)‖
        ≤ ∫ x : E, ‖Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (h x : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x : E, |h x| := by
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only; rw [norm_mul, Complex.norm_exp]; simp [Complex.norm_real]
  have hgauss_s {s : ℝ} (hs : 0 < s) :
      ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) =
        (Real.pi / s) ^ ((n : ℝ) / 2) *
          ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) * (h p.1 * h p.2) := by
    have hint_s := integrable_rexp_neg_mul_sq_norm (E := E) hs
    let F : (E × E) × E → ℂ := fun q ↦
      Complex.exp (-(Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))) *
        ((h q.1.1 : ℂ) * (h q.1.2 : ℂ)) * (Real.exp (-s * ‖q.2‖ ^ 2) : ℂ)
    have hh_prod : Integrable (fun p : E × E ↦ |h p.1 * h p.2|) (volume.prod volume) := by
      convert hh.norm.mul_prod hh.norm using 2
      simp [abs_mul]
    have hF_int : Integrable F := by
      rw [Measure.volume_eq_prod (E × E) E]
      refine (hh_prod.mul_prod hint_s).mono' ?_ (ae_of_all _ fun q ↦ ?_)
      · have hm1 : AEStronglyMeasurable (fun q : (E × E) × E ↦
            Complex.exp (-(Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ)))) :=
          (by fun_prop : Continuous fun q : (E × E) × E ↦
            Complex.exp (-(Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ)))).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun q : (E × E) × E ↦ (h q.1.1 : ℂ) * (h q.1.2 : ℂ)) :=
          ((Complex.continuous_ofReal.comp_aestronglyMeasurable
            hh.aestronglyMeasurable).comp_fst.comp_fst).mul
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable
              hh.aestronglyMeasurable).comp_snd.comp_fst)
        have hm3 : AEStronglyMeasurable (fun q : (E × E) × E ↦ (Real.exp (-s * ‖q.2‖ ^ 2) : ℂ)) :=
          (by fun_prop : Continuous fun q : (E × E) × E ↦
            (Real.exp (-s * ‖q.2‖ ^ 2) : ℂ)).aestronglyMeasurable
        exact (hm1.mul hm2).mul hm3
      · rw [norm_mul, norm_mul, Complex.norm_exp]
        have hre : (-(Complex.I * (⟪q.1.1 - q.1.2, q.2⟫ : ℂ))).re = 0 := by simp
        rw [hre, Real.exp_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
    have hswap : ∫ p : E × E, ∫ ξ : E, F (p, ξ) = ∫ ξ : E, ∫ p : E × E, F (p, ξ) := by
      rw [Measure.volume_eq_prod (E × E) E] at hF_int
      exact (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
    have hleft :
        ∫ p : E × E, ∫ ξ : E, F (p, ξ) =
          (((Real.pi / s) ^ ((n : ℝ) / 2) *
            ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) * (h p.1 * h p.2) : ℝ) : ℂ) := by
      have hinner (p : E × E) : ∫ ξ : E, F (p, ξ) =
          (((Real.pi / s) ^ ((n : ℝ) / 2) *
            (Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) * (h p.1 * h p.2)) : ℝ) : ℂ) := by
        have hrew : (fun ξ : E ↦ F (p, ξ)) = fun ξ ↦
            ((h p.1 : ℂ) * (h p.2 : ℂ)) *
              (Complex.exp (-(Complex.I * (⟪p.1 - p.2, ξ⟫ : ℂ))) *
                (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ)) := by
          ext ξ; dsimp only [F]; ring
        rw [hrew, integral_const_mul, integral_cexp_neg_inner_mul_rexp_neg_mul_sq hs (p.1 - p.2)]
        push_cast; ring
      simp_rw [hinner, Complex.ofReal_mul]
      rw [integral_const_mul]
      have heq_c :
          (∫ x : E × E, ((Real.exp (-‖x.1 - x.2‖ ^ 2 / (4 * s)) : ℝ) : ℂ) *
              (((h x.1 : ℂ) * (h x.2 : ℂ)))) =
            ((∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) * (h p.1 * h p.2) : ℝ) : ℂ) := by
        simp_rw [← Complex.ofReal_mul]
        exact integral_complex_ofReal
      rw [heq_c, ← Complex.ofReal_mul]
    have hright :
        ∫ ξ : E, ∫ p : E × E, F (p, ξ) =
          ∫ ξ : E, ((‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      have hsplit : (fun p : E × E ↦ F (p, ξ)) = fun p ↦
          ((Complex.exp (-(Complex.I * (⟪p.1, ξ⟫ : ℂ))) * (h p.1 : ℂ)) *
            (Complex.exp (Complex.I * (⟪p.2, ξ⟫ : ℂ)) * (h p.2 : ℂ))) *
            (Real.exp (-s * ‖ξ‖ ^ 2) : ℂ) := by
        ext p; dsimp only [F]
        rw [inner_sub_left, Complex.ofReal_sub, mul_sub, neg_sub, sub_eq_add_neg,
          add_comm (Complex.I * (⟪p.2, ξ⟫ : ℂ)), Complex.exp_add, neg_mul]
        ring
      dsimp only
      rw [hsplit, integral_mul_const, Measure.volume_eq_prod E E,
        integral_prod_mul (fun x : E ↦ Complex.exp (-(Complex.I * (⟪x, ξ⟫ : ℂ))) * (h x : ℂ))
          (fun y : E ↦ Complex.exp (Complex.I * (⟪y, ξ⟫ : ℂ)) * (h y : ℂ))]
      have hconj : ∫ y : E, Complex.exp (Complex.I * (⟪y, ξ⟫ : ℂ)) * (h y : ℂ) =
          starRingEnd ℂ (paperCharFunDensity h ξ) := by
        rw [paperCharFunDensity_def, ← integral_conj]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [map_mul, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
          Complex.conj_ofReal]
        ring_nf
      rw [← paperCharFunDensity_def, hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_mul, Complex.ofReal_pow]
    have heq := congrArg Complex.re (hright.symm.trans (hswap.symm.trans hleft))
    rwa [integral_complex_ofReal, Complex.ofReal_re, Complex.ofReal_re] at heq
  let K : ℝ := Real.pi ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (2 - α) * Real.Gamma ((2 - α) / 2)
  have hK_pos : 0 < K := by positivity
  have hK_rel : Real.Gamma (((n : ℝ) - 2 + α) / 2) / K = negOrderEnergyConst n α := by
    rw [negOrderEnergyConst_def]; simp only [K]
    have h2 : (2 : ℝ) ^ (2 - α) = 4 / (2 : ℝ) ^ α := by
      rw [Real.rpow_sub two_pos]; norm_num
    rw [h2]
    field_simp [hΓ2a.ne', Real.pi_ne_zero]
  have hne : ∀ᵐ p : E × E, p.1 ≠ p.2 := ae_ne_prod_volume (by omega)
  have hside_RHS :
      IntegrableOn (fun s : ℝ ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
          ((Real.pi / s) ^ ((n : ℝ) / 2) *
            ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) * (h p.1 * h p.2))) (Ioi 0) ∧
        ∫ s in Ioi (0 : ℝ), s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
            ((Real.pi / s) ^ ((n : ℝ) / 2) *
              ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) * (h p.1 * h p.2)) =
          K * negEnergyDistDensity α f g := by
    have h_joint_int : Integrable (Function.uncurry fun (s : ℝ) (p : E × E) ↦
        s ^ (((n : ℝ) - 2 + α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
          Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))) * (h p.1 * h p.2))
        ((volume.restrict (Ioi 0)).prod (volume : Measure (E × E))) := by
      have hm : AEStronglyMeasurable (Function.uncurry fun (s : ℝ) (p : E × E) ↦
          s ^ (((n : ℝ) - 2 + α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
            Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))) * (h p.1 * h p.2))
          ((volume.restrict (Ioi 0)).prod (volume : Measure (E × E))) := by
        have hm1 : Measurable fun q : ℝ × (E × E) ↦
            q.1 ^ (((n : ℝ) - 2 + α) / 2 - 1) * ((Real.pi / q.1) ^ ((n : ℝ) / 2) *
              Real.exp (-‖q.2.1 - q.2.2‖ ^ 2 / (4 * q.1))) := by fun_prop
        have hm2 : AEStronglyMeasurable (fun q : ℝ × (E × E) ↦ h q.2.1 * h q.2.2)
            ((volume.restrict (Ioi 0)).prod (volume : Measure (E × E))) := by
          have hm_hh : AEStronglyMeasurable (fun p : E × E ↦ h p.1 * h p.2) volume :=
            hh.aestronglyMeasurable.comp_fst.mul hh.aestronglyMeasurable.comp_snd
          exact hm_hh.comp_snd
        exact hm1.aestronglyMeasurable.mul hm2
      rw [integrable_prod_iff' hm]
      refine ⟨?_, ?_⟩
      · filter_upwards [hne] with p hp
        have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
        dsimp only [Function.uncurry]
        exact (integral_rpow_mul_exp_neg_div_Ioi_norm hα2 ‖p.1 - p.2‖ hr).1.mul_const _
      · refine (h_abs.const_mul K).congr ?_
        filter_upwards [hne] with p hp
        have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
        obtain ⟨_, hev_s⟩ :=
          integral_rpow_mul_exp_neg_div_Ioi_norm hα2 ‖p.1 - p.2‖ hr
        have hpos_s : EqOn (fun s : ℝ ↦ ‖s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
              ((Real.pi / s) ^ ((n : ℝ) / 2) * Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))) *
              (h p.1 * h p.2)‖)
            (fun s : ℝ ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
              ((Real.pi / s) ^ ((n : ℝ) / 2) * Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))) *
              |h p.1 * h p.2|) (Ioi 0) := by
          intro s (hs : 0 < s)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _)
            (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le))]
        dsimp only [Function.uncurry]
        rw [setIntegral_congr_fun measurableSet_Ioi hpos_s, integral_mul_const, hev_s]
        simp only [K, h]; ring
    refine ⟨h_joint_int.integral_prod_left.congr (ae_of_all _ fun s ↦ ?_), ?_⟩
    · simp only [Function.uncurry_apply_pair, mul_assoc, integral_const_mul]
    · have hswap2 := integral_integral_swap h_joint_int
      have hleft_eq :
          ∫ s in Ioi (0 : ℝ), s ^ (((n : ℝ) - 2 + α) / 2 - 1) * ((Real.pi / s) ^ ((n : ℝ) / 2) *
              ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) * (h p.1 * h p.2)) =
            ∫ s in Ioi (0 : ℝ), ∫ p : E × E, s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
              ((Real.pi / s) ^ ((n : ℝ) / 2) * Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))) *
              (h p.1 * h p.2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        simp_rw [mul_assoc, integral_const_mul]
      rw [hleft_eq, hswap2]
      have hcongr : (fun p : E × E ↦ ∫ s in Ioi (0 : ℝ), s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
            ((Real.pi / s) ^ ((n : ℝ) / 2) * Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s))) *
            (h p.1 * h p.2)) =ᵐ[volume]
          fun p : E × E ↦
            K * (‖p.1 - p.2‖ ^ (-(2 - α)) * ((f p.2 - g p.2) * (f p.1 - g p.1))) := by
        filter_upwards [hne] with p hp
        have hr : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
        rw [integral_mul_const,
          (integral_rpow_mul_exp_neg_div_Ioi_norm hα2 ‖p.1 - p.2‖ hr).2]
        simp only [K, h]; ring
      rw [integral_congr_ae hcongr, integral_const_mul, negEnergyDistDensity_def]
  have h_eq_s : EqOn
      (fun s : ℝ ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
        ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2))
      (fun s : ℝ ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
        ((Real.pi / s) ^ ((n : ℝ) / 2) *
          ∫ p : E × E, Real.exp (-‖p.1 - p.2‖ ^ 2 / (4 * s)) * (h p.1 * h p.2))) (Ioi 0) :=
    fun s (hs : 0 < s) ↦ by dsimp only; rw [hgauss_s hs]
  have hi_LHS : IntegrableOn (fun s : ℝ ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
      ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) (Ioi 0) :=
    hside_RHS.1.congr_fun h_eq_s.symm measurableSet_Ioi
  have hev_LHS : ∫ s in Ioi (0 : ℝ), s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
      ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) =
      K * negEnergyDistDensity α f g := by
    rw [setIntegral_congr_fun measurableSet_Ioi h_eq_s, hside_RHS.2]
  have hnn_LHS : ∀ᵐ s ∂(volume.restrict (Ioi 0)), 0 ≤ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
      ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (Real.rpow_nonneg hs.le _)
      (integral_nonneg fun ξ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have h_tonelli_LHS :
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
          ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) =
        ENNReal.ofReal (Real.Gamma (((n : ℝ) - 2 + α) / 2)) *
          ∫⁻ ξ : E, ENNReal.ofReal (‖paperCharFunDensity h ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α)) := by
    have hinner_s : ∀ s ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
          ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) =
          ∫⁻ ξ : E, ENNReal.ofReal (s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
            ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) := by
      intro s (hs : 0 < s)
      have hint_s := integrable_rexp_neg_mul_sq_norm (E := E) hs
      have hint_ξ : Integrable (fun ξ : E ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
          ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) := by
        refine (hint_s.const_mul (s ^ (((n : ℝ) - 2 + α) / 2 - 1) * (∫ x, |h x|) ^ 2)).mono'
          ((((by fun_prop : Continuous fun _ : E ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1)).mul
            ((continuous_norm.comp hcont_h).pow 2)).mul (by fun_prop))).aestronglyMeasurable
          (ae_of_all _ fun ξ ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg _))
          (Real.exp_pos _).le)]
        have hsq : ‖paperCharFunDensity h ξ‖ ^ 2 ≤ (∫ x, |h x|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hnorm_h ξ) 2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hs.le _)) (Real.exp_pos _).le
      have hpull_s : s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
          ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) =
          ∫ ξ : E, s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
            ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) := by
        rw [← integral_const_mul]; congr 1 with ξ; ring
      rw [hpull_s, ofReal_integral_eq_lintegral_ofReal hint_ξ (ae_of_all _ fun ξ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg _)) (Real.exp_pos _).le)]
    have hm : Measurable (fun q : ℝ × E ↦ ENNReal.ofReal (q.1 ^ (((n : ℝ) - 2 + α) / 2 - 1) *
        ‖paperCharFunDensity h q.2‖ ^ 2 * Real.exp (-q.1 * ‖q.2‖ ^ 2))) := by
      have hcont : Continuous (fun q : ℝ × E ↦ ‖paperCharFunDensity h q.2‖ ^ 2) :=
        (continuous_norm.comp (hcont_h.comp continuous_snd)).pow 2
      exact ENNReal.measurable_ofReal.comp
        (((measurable_fst.pow_const _).mul hcont.measurable).mul
          ((measurable_fst.neg.mul
            ((continuous_norm.comp continuous_snd).measurable.pow_const 2)).exp))
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_s, lintegral_lintegral_swap hm.aemeasurable]
    have hinner_ξ : ∀ᵐ ξ ∂(volume : Measure E),
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
            ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) =
          ENNReal.ofReal (Real.Gamma (((n : ℝ) - 2 + α) / 2)) *
            ENNReal.ofReal (‖paperCharFunDensity h ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α)) := by
      have hsing : (volume : Measure E) ({0} : Set E) = 0 := measure_singleton (0 : E)
      filter_upwards [compl_mem_ae_iff.mpr hsing] with ξ (hξ : ξ ≠ 0)
      have hr : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
      have hi_s : IntegrableOn (fun s : ℝ ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
          ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2)) (Ioi 0) :=
        IntegrableOn.congr_fun
          ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hna_pos hr).const_mul
            (‖paperCharFunDensity h ξ‖ ^ 2))
          (fun s _ ↦ by rw [neg_mul, mul_comm s]; ring) measurableSet_Ioi
      have heval_s : ∫ s in Ioi (0 : ℝ), s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
          ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2) =
          Real.Gamma (((n : ℝ) - 2 + α) / 2) *
            (‖paperCharFunDensity h ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α)) := by
        have heq_f : EqOn
            (fun s : ℝ ↦ s ^ (((n : ℝ) - 2 + α) / 2 - 1) *
              ‖paperCharFunDensity h ξ‖ ^ 2 * Real.exp (-s * ‖ξ‖ ^ 2))
            (fun s : ℝ ↦ ‖paperCharFunDensity h ξ‖ ^ 2 *
              (s ^ (((n : ℝ) - 2 + α) / 2 - 1) * Real.exp (-(‖ξ‖ ^ 2 * s)))) (Ioi 0) :=
          fun s _ ↦ by dsimp only; rw [neg_mul, mul_comm s]; ring
        rw [setIntegral_congr_fun measurableSet_Ioi heq_f, integral_const_mul,
          Real.integral_rpow_mul_exp_neg_mul_Ioi hna_pos hr]
        have hrpow : (1 / ‖ξ‖ ^ 2) ^ (((n : ℝ) - 2 + α) / 2) = (‖ξ‖ ^ ((n : ℝ) - 2 + α))⁻¹ := by
          rw [one_div, Real.inv_rpow (sq_nonneg ‖ξ‖), ← Real.rpow_natCast ‖ξ‖ 2,
            ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
        rw [hrpow, div_eq_mul_inv]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hi_s, heval_s, ← ENNReal.ofReal_mul hΓna.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (sq_nonneg _)) (Real.exp_pos _).le
    rw [lintegral_congr_ae hinner_ξ, lintegral_const_mul]
    exact ENNReal.measurable_ofReal.comp
      (((continuous_norm.comp hcont_h).pow 2).measurable.div
        (continuous_norm.measurable.pow_const _))
  have h_eq_lint : ENNReal.ofReal (K * negEnergyDistDensity α f g) =
      ENNReal.ofReal (Real.Gamma (((n : ℝ) - 2 + α) / 2)) *
        ∫⁻ ξ : E, ENNReal.ofReal (‖paperCharFunDensity h ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α)) := by
    rw [← hev_LHS, ofReal_integral_eq_lintegral_ofReal hi_LHS hnn_LHS, h_tonelli_LHS]
  have hlt_top : ∫⁻ ξ : E, ENNReal.ofReal (‖paperCharFunDensity h ξ‖ ^ 2 /
      ‖ξ‖ ^ ((n : ℝ) - 2 + α)) < (∞ : ℝ≥0∞) := by
    have hprod_lt : ENNReal.ofReal (Real.Gamma (((n : ℝ) - 2 + α) / 2)) *
        ∫⁻ ξ : E, ENNReal.ofReal (‖paperCharFunDensity h ξ‖ ^ 2 /
          ‖ξ‖ ^ ((n : ℝ) - 2 + α)) < (∞ : ℝ≥0∞) := by
      rw [← h_eq_lint]; exact ENNReal.ofReal_lt_top
    have hγ_ne : ENNReal.ofReal (Real.Gamma (((n : ℝ) - 2 + α) / 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hΓna).ne'
    rcases ENNReal.mul_lt_top_iff.mp hprod_lt with ⟨_, h⟩ | h | h
    · exact h
    · exact (hγ_ne h).elim
    · simp [h]
  have hnn_fourier : ∀ᵐ ξ ∂(volume : Measure E),
      0 ≤ ‖paperCharFunDensity h ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α) :=
    ae_of_all _ fun ξ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hint_fourier : Integrable (fun ξ : E ↦
      ‖paperCharFunDensity h ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α)) := by
    refine ⟨(((continuous_norm.comp hcont_h).pow 2).measurable.div
      (continuous_norm.measurable.pow_const _)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn_fourier]
    exact hlt_top
  simp_rw [hchar_sub]
  refine ⟨hint_fourier, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fourier hnn_fourier,
    ← ENNReal.ofReal_mul hΓna.le] at h_eq_lint
  have heq_nn :=
    (ENNReal.ofReal_eq_ofReal_iff (hev_LHS ▸ integral_nonneg_of_ae hnn_LHS)
      (mul_nonneg hΓna.le (integral_nonneg fun ξ ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))).mp h_eq_lint
  calc negEnergyDistDensity α f g
      = (Real.Gamma (((n : ℝ) - 2 + α) / 2) / K) *
          ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α) := by
        rw [div_mul_eq_mul_div, ← heq_nn]; field_simp [hK_pos.ne']
    _ = negOrderEnergyConst n α *
          ∫ ξ : E, ‖paperCharFunDensity h ξ‖ ^ 2 / ‖ξ‖ ^ ((n : ℝ) - 2 + α) := by
        rw [hK_rel]

/-- Nonnegativity of `E_{-(2-α)}(f, g)` for `n ≥ 2` and `0 < α < 2`. -/
theorem negEnergyDistDensity_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hn : 2 ≤ Module.finrank ℝ E) {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {f g : E → ℝ} (hf : Integrable f) (hg : Integrable g)
    (h_abs : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-(2 - α)) * |(f p.1 - g p.1) *
      (f p.2 - g p.2)|)) :
    0 ≤ negEnergyDistDensity α f g := by
  rw [(negEnergyDistDensity_eq_fourier hn hα0 hα2 hf hg h_abs).2]
  refine mul_nonneg (negOrderEnergyConst_pos hn hα0 hα2).le ?_
  exact integral_nonneg fun ξ ↦ div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

end NegOrderEnergy

end

end Papers.arxiv_2510_09123
