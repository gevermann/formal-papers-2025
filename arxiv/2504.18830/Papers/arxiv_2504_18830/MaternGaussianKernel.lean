module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François-Xavier Briol, Alexandra Gessner,
   Toni Karvonen, Maren Mahsereci, "A Dictionary of Closed-Form Kernel Mean Embeddings",
   arXiv:2504.18830 (v1), https://arxiv.org/abs/2504.18830v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2504_18830.MaternUniformKernel
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Half-Integer Matérn Kernels: Univariate Gaussian Mean Embeddings

Closed-form kernel mean embeddings $K_P^{1/2}$, $K_P^{3/2}$, and $K_P^{5/2}$ against the
univariate Gaussian measure $\mathcal{N}(\mu, \sigma^2)$ (Section 3.2 of Briol, Gessner,
Karvonen, and Mahsereci, `arXiv:2504.18830v1`, Equations `(29)`–`(31)`, stated for arbitrary
mean $\mu \in \mathbb{R}$ as in the printed formulas).

## Main declarations

* `Papers.arxiv_2504_18830.matern12Kernel_mean_gaussian`: closed-form univariate Gaussian mean
  embedding of `matern12Kernel` (Equation `(29)`).
* `Papers.arxiv_2504_18830.matern32Kernel_mean_gaussian`: closed-form univariate Gaussian mean
  embedding of `matern32Kernel` (Equation `(30)`).
* `Papers.arxiv_2504_18830.matern52Kernel_mean_gaussian`: closed-form univariate Gaussian mean
  embedding of `matern52Kernel` (Equation `(31)`).

## Source correspondence

* Equations `(29)`–`(31)` (`eq:Kp_matern12_gauss`–`eq:Kp_matern52_gauss`, `main.tex:373-391`):
  `matern12Kernel_mean_gaussian`, `matern32Kernel_mean_gaussian`, `matern52Kernel_mean_gaussian`.

## Formalization Notes

None.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2504_18830

public section

section GaussianEmbeddings

private noncomputable abbrev stdNormalCDF : ℝ → ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

private lemma tendsto_stdNormalCDF_atBot :
    Tendsto stdNormalCDF atBot (𝓝 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ t * (√2)⁻¹) atBot atBot :=
    Tendsto.atBot_mul_const (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) tendsto_id
  have herf : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf (t / √2)) atBot (𝓝 (-1)) := by
    simp_rw [div_eq_mul_inv]
    exact TauCeti.Real.tendsto_erf_atBot.comp hdiv
  have hlin : Tendsto (fun t : ℝ ↦ (1 + TauCeti.Real.erf (t / √2)) / 2)
      atBot (𝓝 ((1 + -1) / 2)) :=
    (tendsto_const_nhds.add herf).div_const 2
  have h0 : ((1 + -1) / 2 : ℝ) = 0 := by norm_num
  rw [h0] at hlin
  refine hlin.congr' ?_
  filter_upwards with t
  exact (TauCeti.Probability.cdf_gaussianReal_zero_one t).symm

private lemma tendsto_gaussianPDFReal_atBot (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (ProbabilityTheory.gaussianPDFReal m (Real.toNNReal (σ ^ 2))) atBot (𝓝 0) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  have hshift : Tendsto (fun y : ℝ ↦ y - m) atBot atBot :=
    tendsto_id.atBot_add tendsto_const_nhds
  have hsq : Tendsto (fun y : ℝ ↦ (y - m) ^ 2) atBot atTop := by
    have hneg_shift : Tendsto (fun y : ℝ ↦ -(y - m)) atBot atTop :=
      Filter.tendsto_neg_atBot_atTop.comp hshift
    exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hneg_shift).congr
      (fun y ↦ neg_sq (y - m))
  have hneg : Tendsto (fun y : ℝ ↦ -(y - m) ^ 2 / (2 * σ ^ 2)) atBot atBot := by
    have hmul : Tendsto (fun y : ℝ ↦ (y - m) ^ 2 * (-(2 * σ ^ 2)⁻¹)) atBot atBot :=
      Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr (inv_pos.mpr (by positivity))) hsq
    simpa [div_eq_mul_inv, neg_div] using hmul
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-(y - m) ^ 2 / (2 * σ ^ 2))) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hform : ProbabilityTheory.gaussianPDFReal m v =
      fun y ↦ (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-(y - m) ^ 2 / (2 * σ ^ 2)) := by
    ext y
    rw [ProbabilityTheory.gaussianPDFReal_def, hv]
  rw [hform]
  simpa using hexp.const_mul (√(2 * π * σ ^ 2))⁻¹

private lemma tendsto_sub_mul_gaussianPDFReal_atBot (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun y : ℝ ↦ (y - m) * ProbabilityTheory.gaussianPDFReal m (Real.toNNReal (σ ^ 2)) y)
      atBot (𝓝 0) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  have hdiv : Tendsto (fun y : ℝ ↦ (y - m) * σ⁻¹) atBot atBot :=
    Tendsto.atBot_mul_const (inv_pos.mpr hσ) (tendsto_id.atBot_add tendsto_const_nhds)
  have hcocomp : Tendsto (fun y : ℝ ↦ (y - m) / σ) atBot (cocompact ℝ) := by
    simp_rw [div_eq_mul_inv]
    exact hdiv.mono_right atBot_le_cocompact
  have h01 := TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp hcocomp
  have heq : (fun y : ℝ ↦ (y - m) * ProbabilityTheory.gaussianPDFReal m v y) =
      fun y ↦ ((y - m) / σ) * ProbabilityTheory.gaussianPDFReal 0 1 ((y - m) / σ) := by
    ext y
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v y, hv,
      Real.sqrt_sq hσ.le]
    field_simp [hσ.ne']
  rw [heq]
  exact h01

private lemma integrable_pow_mul_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    Integrable (fun y : ℝ ↦
      (y - m) ^ k * ProbabilityTheory.gaussianPDFReal m (Real.toNNReal (σ ^ 2)) y) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  have hbase : Integrable (fun u : ℝ ↦ u ^ k * Real.exp (-(2 * σ ^ 2)⁻¹ * u ^ 2)) := by
    have hb : 0 < (2 * σ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
    have hs : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    simpa [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hs
  have hshift := hbase.comp_sub_right m
  have heq : (fun y : ℝ ↦ (y - m) ^ k * ProbabilityTheory.gaussianPDFReal m v y) =
      fun y ↦ (√(2 * π * σ ^ 2))⁻¹ * ((y - m) ^ k * Real.exp (-(2 * σ ^ 2)⁻¹ * (y - m) ^ 2)) := by
    ext y
    rw [ProbabilityTheory.gaussianPDFReal_def, hv]
    dsimp only
    have hexp : -(y - m) ^ 2 / (2 * σ ^ 2) = -(2 * σ ^ 2)⁻¹ * (y - m) ^ 2 := by ring
    rw [hexp]
    ring
  rw [heq]
  exact hshift.const_mul _

private lemma integral_Iic_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ y in Iic x, ProbabilityTheory.gaussianPDFReal m (Real.toNNReal (σ ^ 2)) y =
      stdNormalCDF ((x - m) / σ) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  have hderiv : ∀ y ∈ Iic x,
      HasDerivAt (fun t ↦ stdNormalCDF ((t - m) / σ))
        (ProbabilityTheory.gaussianPDFReal m v y) y := by
    intro y _
    have hlin : HasDerivAt (fun t : ℝ ↦ (t - m) / σ) σ⁻¹ y := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const m).mul_const σ⁻¹
    refine ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      ((y - m) / σ)).comp y hlin).congr_deriv ?_
    rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def, hv]
    dsimp only
    rw [sub_zero, NNReal.coe_one, mul_one, mul_one]
    have hsqrt : √(2 * π * σ ^ 2) = √(2 * π) * σ := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_sq hσ.le]
    have hexp : -((y - m) / σ) ^ 2 / 2 = -(y - m) ^ 2 / (2 * σ ^ 2) := by
      field_simp [hσ.ne']
    rw [hsqrt, hexp]
    field_simp [hσ.ne', Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2 * π)]
  have htend : Tendsto (fun t ↦ stdNormalCDF ((t - m) / σ)) atBot (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ (t - m) * σ⁻¹) atBot atBot :=
      Tendsto.atBot_mul_const (inv_pos.mpr hσ) (tendsto_id.atBot_add tendsto_const_nhds)
    simp_rw [div_eq_mul_inv]
    exact tendsto_stdNormalCDF_atBot.comp hdiv
  rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv
    (ProbabilityTheory.integrable_gaussianPDFReal m v).integrableOn htend, sub_zero]

private lemma integral_Iic_sub_mul_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ y in Iic x, (y - m) * ProbabilityTheory.gaussianPDFReal m (Real.toNNReal (σ ^ 2)) y =
      -(σ / √(2 * π)) * Real.exp (-(x - m) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  have hderiv : ∀ y ∈ Iic x,
      HasDerivAt (fun t ↦ -σ ^ 2 * ProbabilityTheory.gaussianPDFReal m v t)
        ((y - m) * ProbabilityTheory.gaussianPDFReal m v y) y := by
    intro y _
    refine ((TauCeti.Probability.hasDerivAt_gaussianPDFReal m v y).const_mul
      (-σ ^ 2)).congr_deriv ?_
    rw [hv]
    field_simp [hσ.ne']
  have hint : IntegrableOn
      (fun y ↦ (y - m) * ProbabilityTheory.gaussianPDFReal m v y) (Iic x) := by
    simpa using (integrable_pow_mul_gaussianPDFReal m hσ 1).integrableOn
  have htend : Tendsto (fun t ↦ -σ ^ 2 * ProbabilityTheory.gaussianPDFReal m v t) atBot (𝓝 0) := by
    simpa using (tendsto_gaussianPDFReal_atBot m hσ).const_mul (-σ ^ 2)
  rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend, sub_zero,
    ProbabilityTheory.gaussianPDFReal_def, hv,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_sq hσ.le]
  field_simp [hσ.ne', Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2 * π)]

private lemma integral_Iic_sub_sq_mul_gaussianPDFReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ y in Iic x, (y - m) ^ 2 * ProbabilityTheory.gaussianPDFReal m (Real.toNNReal (σ ^ 2)) y =
      σ ^ 2 * stdNormalCDF ((x - m) / σ) -
        (σ * (x - m) / √(2 * π)) * Real.exp (-(x - m) ^ 2 / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  let F : ℝ → ℝ := fun t ↦
    σ ^ 2 * stdNormalCDF ((t - m) / σ) -
      σ ^ 2 * (t - m) * ProbabilityTheory.gaussianPDFReal m v t
  have hderiv : ∀ y ∈ Iic x,
      HasDerivAt F ((y - m) ^ 2 * ProbabilityTheory.gaussianPDFReal m v y) y := by
    intro y _
    have h1 : HasDerivAt (fun t ↦ σ ^ 2 * stdNormalCDF ((t - m) / σ))
        (σ ^ 2 * ProbabilityTheory.gaussianPDFReal m v y) y := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (t - m) / σ) σ⁻¹ y := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const m).mul_const σ⁻¹
      refine (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
        ((y - m) / σ)).comp y hlin).const_mul (σ ^ 2)).congr_deriv ?_
      rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def, hv]
      dsimp only
      rw [sub_zero, NNReal.coe_one, mul_one, mul_one]
      have hsqrt : √(2 * π * σ ^ 2) = √(2 * π) * σ := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_sq hσ.le]
      have hexp : -((y - m) / σ) ^ 2 / 2 = -(y - m) ^ 2 / (2 * σ ^ 2) := by
        field_simp [hσ.ne']
      rw [hsqrt, hexp]
      field_simp [hσ.ne', Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2 * π)]
    have h2 : HasDerivAt (fun t ↦ σ ^ 2 * (t - m) * ProbabilityTheory.gaussianPDFReal m v t)
        (σ ^ 2 * 1 * ProbabilityTheory.gaussianPDFReal m v y +
          σ ^ 2 * (y - m) * (-(y - m) / (v : ℝ) * ProbabilityTheory.gaussianPDFReal m v y)) y := by
      have hl : HasDerivAt (fun t : ℝ ↦ σ ^ 2 * (t - m)) (σ ^ 2 * 1) y :=
        ((hasDerivAt_id y).sub_const m).const_mul (σ ^ 2)
      exact hl.mul (TauCeti.Probability.hasDerivAt_gaussianPDFReal m v y)
    refine (h1.sub h2).congr_deriv ?_
    rw [hv]
    field_simp [hσ.ne']
    ring
  have hint : IntegrableOn
      (fun y ↦ (y - m) ^ 2 * ProbabilityTheory.gaussianPDFReal m v y) (Iic x) :=
    (integrable_pow_mul_gaussianPDFReal m hσ 2).integrableOn
  have htend : Tendsto F atBot (𝓝 0) := by
    have ht1 : Tendsto (fun t ↦ σ ^ 2 * stdNormalCDF ((t - m) / σ)) atBot (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ ↦ (t - m) * σ⁻¹) atBot atBot :=
        Tendsto.atBot_mul_const (inv_pos.mpr hσ) (tendsto_id.atBot_add tendsto_const_nhds)
      rw [← mul_zero (σ ^ 2)]
      simp_rw [div_eq_mul_inv]
      exact (tendsto_stdNormalCDF_atBot.comp hdiv).const_mul (σ ^ 2)
    have ht2 : Tendsto
        (fun t ↦ σ ^ 2 * (t - m) * ProbabilityTheory.gaussianPDFReal m v t) atBot (𝓝 0) := by
      simpa [mul_assoc] using (tendsto_sub_mul_gaussianPDFReal_atBot m hσ).const_mul (σ ^ 2)
    simpa [F] using ht1.sub ht2
  rw [MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend, sub_zero]
  dsimp [F]
  rw [ProbabilityTheory.gaussianPDFReal_def, hv,
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_sq hσ.le]
  field_simp [hσ.ne', Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2 * π)]

private lemma gaussian_complete_square (μ σ c x y : ℝ) (hσ : 0 < σ) :
    ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) y * Real.exp (-c * (x - y)) =
      Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2) *
        ProbabilityTheory.gaussianPDFReal (μ + c * σ ^ 2) (Real.toNNReal (σ ^ 2)) y := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : (v : ℝ) = σ ^ 2 := Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def, hv]
  have hexp : -(y - μ) ^ 2 / (2 * σ ^ 2) + -c * (x - y) =
      (c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2 + -(y - (μ + c * σ ^ 2)) ^ 2 / (2 * σ ^ 2) := by
    field_simp [hσ.ne']
    ring
  calc
    (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2)) * Real.exp (-c * (x - y)) =
        (√(2 * π * σ ^ 2))⁻¹ *
          Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2) + -c * (x - y)) := by
      rw [Real.exp_add]
      ring
    _ = (√(2 * π * σ ^ 2))⁻¹ *
          Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2 +
            -(y - (μ + c * σ ^ 2)) ^ 2 / (2 * σ ^ 2)) := by rw [hexp]
    _ = Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2) *
          ((√(2 * π * σ ^ 2))⁻¹ * Real.exp (-(y - (μ + c * σ ^ 2)) ^ 2 / (2 * σ ^ 2))) := by
      rw [Real.exp_add]
      ring

private lemma integral_Iic_gaussian_tilted_poly (μ σ c a₀ a₁ a₂ x : ℝ) (hσ : 0 < σ) :
    ∫ y in Iic x,
      ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) y *
        ((a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) * Real.exp (-c * (x - y))) =
      let m := μ + c * σ ^ 2
      Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2) *
        ((a₀ + a₁ * (x - m) + a₂ * ((x - m) ^ 2 + σ ^ 2)) * stdNormalCDF ((x - m) / σ) +
          (a₁ + 2 * a₂ * (x - m)) * (σ / √(2 * π)) * Real.exp (-(x - m) ^ 2 / (2 * σ ^ 2)) -
          a₂ * (σ * (x - m) / √(2 * π)) * Real.exp (-(x - m) ^ 2 / (2 * σ ^ 2))) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  let m : ℝ := μ + c * σ ^ 2
  let E : ℝ := Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2)
  have hrewrite : ∀ y : ℝ,
      ProbabilityTheory.gaussianPDFReal μ v y *
        ((a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) * Real.exp (-c * (x - y))) =
      E * ((a₀ + a₁ * (x - m) + a₂ * (x - m) ^ 2) * ProbabilityTheory.gaussianPDFReal m v y +
        (-(a₁ + 2 * a₂ * (x - m))) * ((y - m) * ProbabilityTheory.gaussianPDFReal m v y) +
        a₂ * ((y - m) ^ 2 * ProbabilityTheory.gaussianPDFReal m v y)) := by
    intro y
    have hsq := gaussian_complete_square μ σ c x y hσ
    have hpoly : a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2 =
        (a₀ + a₁ * (x - m) + a₂ * (x - m) ^ 2) +
          (-(a₁ + 2 * a₂ * (x - m))) * (y - m) + a₂ * (y - m) ^ 2 := by
      have hxm : x - y = (x - m) - (y - m) := by ring
      rw [hxm]
      ring
    calc
      ProbabilityTheory.gaussianPDFReal μ v y *
          ((a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) * Real.exp (-c * (x - y))) =
          (ProbabilityTheory.gaussianPDFReal μ v y * Real.exp (-c * (x - y))) *
            (a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) := by ring
      _ = E * ProbabilityTheory.gaussianPDFReal m v y *
            (a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) := by rw [hsq]
      _ = E * ((a₀ + a₁ * (x - m) + a₂ * (x - m) ^ 2) * ProbabilityTheory.gaussianPDFReal m v y +
            (-(a₁ + 2 * a₂ * (x - m))) * ((y - m) * ProbabilityTheory.gaussianPDFReal m v y) +
            a₂ * ((y - m) ^ 2 * ProbabilityTheory.gaussianPDFReal m v y)) := by
          rw [hpoly]
          ring
  change ∫ y in Iic x,
      ProbabilityTheory.gaussianPDFReal μ v y *
        ((a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) * Real.exp (-c * (x - y))) = _
  simp_rw [hrewrite]
  have hi0 : IntegrableOn (ProbabilityTheory.gaussianPDFReal m v) (Iic x) :=
    (ProbabilityTheory.integrable_gaussianPDFReal m v).integrableOn
  have hi1 : IntegrableOn (fun y ↦ (y - m) * ProbabilityTheory.gaussianPDFReal m v y) (Iic x) := by
    simpa using (integrable_pow_mul_gaussianPDFReal m hσ 1).integrableOn
  have hi2 : IntegrableOn (fun y ↦ (y - m) ^ 2 * ProbabilityTheory.gaussianPDFReal m v y) (Iic x) :=
    (integrable_pow_mul_gaussianPDFReal m hσ 2).integrableOn
  rw [integral_const_mul]
  have h12 : (∫ a in Iic x,
      ((a₀ + a₁ * (x - m) + a₂ * (x - m) ^ 2) * ProbabilityTheory.gaussianPDFReal m v a +
        -(a₁ + 2 * a₂ * (x - m)) * ((a - m) * ProbabilityTheory.gaussianPDFReal m v a)) +
        a₂ * ((a - m) ^ 2 * ProbabilityTheory.gaussianPDFReal m v a)) =
      (∫ a in Iic x,
        ((a₀ + a₁ * (x - m) + a₂ * (x - m) ^ 2) * ProbabilityTheory.gaussianPDFReal m v a +
          -(a₁ + 2 * a₂ * (x - m)) * ((a - m) * ProbabilityTheory.gaussianPDFReal m v a))) +
      (∫ a in Iic x, a₂ * ((a - m) ^ 2 * ProbabilityTheory.gaussianPDFReal m v a)) :=
    integral_add ((hi0.const_mul _).add (hi1.const_mul _)) (hi2.const_mul _)
  have h01 : (∫ a in Iic x,
      ((a₀ + a₁ * (x - m) + a₂ * (x - m) ^ 2) * ProbabilityTheory.gaussianPDFReal m v a +
        -(a₁ + 2 * a₂ * (x - m)) * ((a - m) * ProbabilityTheory.gaussianPDFReal m v a))) =
      (∫ a in Iic x,
        (a₀ + a₁ * (x - m) + a₂ * (x - m) ^ 2) * ProbabilityTheory.gaussianPDFReal m v a) +
      (∫ a in Iic x,
        -(a₁ + 2 * a₂ * (x - m)) * ((a - m) * ProbabilityTheory.gaussianPDFReal m v a)) :=
    integral_add (hi0.const_mul _) (hi1.const_mul _)
  rw [h12, h01, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Iic_gaussianPDFReal m hσ x,
    integral_Iic_sub_mul_gaussianPDFReal m hσ x,
    integral_Iic_sub_sq_mul_gaussianPDFReal m hσ x]
  dsimp only [E, m]
  ring

private lemma integral_gaussian_tilted_abs_poly (μ σ c a₀ a₁ a₂ x : ℝ) (hσ : 0 < σ) :
    ∫ y,
      (a₀ + a₁ * (|x - y|) + a₂ * (|x - y|) ^ 2) * Real.exp (-c * |x - y|)
        ∂ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2)) =
      let m₁ := μ - c * σ ^ 2
      let m₂ := μ + c * σ ^ 2
      Real.exp ((c ^ 2 * σ ^ 2 + 2 * c * (x - μ)) / 2) *
          ((a₀ + a₁ * (m₁ - x) + a₂ * ((m₁ - x) ^ 2 + σ ^ 2)) *
              stdNormalCDF ((m₁ - x) / σ) +
            (a₁ + a₂ * (m₁ - x)) * (σ / √(2 * π)) *
              Real.exp (-(m₁ - x) ^ 2 / (2 * σ ^ 2))) +
        Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2) *
          ((a₀ + a₁ * (x - m₂) + a₂ * ((x - m₂) ^ 2 + σ ^ 2)) *
              stdNormalCDF ((x - m₂) / σ) +
            (a₁ + a₂ * (x - m₂)) * (σ / √(2 * π)) *
              Real.exp (-(x - m₂) ^ 2 / (2 * σ ^ 2))) := by
  let v : ℝ≥0 := Real.toNNReal (σ ^ 2)
  have hv : v ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ))
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
  simp only [smul_eq_mul]
  let f : ℝ → ℝ := fun y ↦
    ProbabilityTheory.gaussianPDFReal μ v y *
      ((a₀ + a₁ * |x - y| + a₂ * |x - y| ^ 2) * Real.exp (-c * |x - y|))
  have hint_left : IntegrableOn f (Iic x) := by
    have hcongr : EqOn f (fun y ↦
        ProbabilityTheory.gaussianPDFReal μ v y *
          ((a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) * Real.exp (-c * (x - y)))) (Iic x) := by
      intro y hy
      dsimp only [f]
      rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Iic
    let m₂ := μ + c * σ ^ 2
    have hsq_eq : ∀ y : ℝ,
        ProbabilityTheory.gaussianPDFReal μ v y *
          ((a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) * Real.exp (-c * (x - y))) =
        Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2) *
          ((a₀ + a₁ * (x - m₂) + a₂ * (x - m₂) ^ 2) * ProbabilityTheory.gaussianPDFReal m₂ v y +
            (-(a₁ + 2 * a₂ * (x - m₂))) * ((y - m₂) * ProbabilityTheory.gaussianPDFReal m₂ v y) +
            a₂ * ((y - m₂) ^ 2 * ProbabilityTheory.gaussianPDFReal m₂ v y)) := by
      intro y
      have hsq1 := gaussian_complete_square μ σ c x y hσ
      calc
        ProbabilityTheory.gaussianPDFReal μ v y *
            ((a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) * Real.exp (-c * (x - y))) =
            (ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) y *
              Real.exp (-c * (x - y))) * (a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) := by ring
        _ = Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2) *
              ProbabilityTheory.gaussianPDFReal m₂ (Real.toNNReal (σ ^ 2)) y *
              (a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) := by rw [hsq1]
        _ = Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2) *
              ((a₀ + a₁ * (x - m₂) + a₂ * (x - m₂) ^ 2) * ProbabilityTheory.gaussianPDFReal m₂ v y +
                (-(a₁ + 2 * a₂ * (x - m₂))) *
                  ((y - m₂) * ProbabilityTheory.gaussianPDFReal m₂ v y) +
                a₂ * ((y - m₂) ^ 2 * ProbabilityTheory.gaussianPDFReal m₂ v y)) := by
            have hxm : x - y = (x - m₂) - (y - m₂) := by ring
            dsimp only [v, m₂]
            rw [hxm]
            ring
    simp_rw [hsq_eq]
    have hint1 : Integrable (fun y ↦ (y - m₂) * ProbabilityTheory.gaussianPDFReal m₂ v y) := by
      simpa using integrable_pow_mul_gaussianPDFReal m₂ hσ 1
    refine (((ProbabilityTheory.integrable_gaussianPDFReal m₂ v).const_mul _).add
      (hint1.const_mul _)).add
      ((integrable_pow_mul_gaussianPDFReal m₂ hσ 2).const_mul _) |>.const_mul _ |>.integrableOn
  have hint_right : IntegrableOn f (Iic x)ᶜ := by
    rw [Set.compl_Iic]
    have hcongr : EqOn f (fun y ↦
        ProbabilityTheory.gaussianPDFReal μ v y *
          ((a₀ + a₁ * (y - x) + a₂ * (y - x) ^ 2) * Real.exp (-c * (y - x)))) (Ioi x) := by
      intro y hy
      dsimp only [f]
      rw [abs_of_neg (sub_neg.mpr hy), neg_sub]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioi
    let m₁ := μ - c * σ ^ 2
    have hsq_eq : ∀ y : ℝ,
        ProbabilityTheory.gaussianPDFReal μ v y *
          ((a₀ + a₁ * (y - x) + a₂ * (y - x) ^ 2) * Real.exp (-c * (y - x))) =
        Real.exp ((c ^ 2 * σ ^ 2 + 2 * c * (x - μ)) / 2) *
          ((a₀ + a₁ * (m₁ - x) + a₂ * (m₁ - x) ^ 2) * ProbabilityTheory.gaussianPDFReal m₁ v y +
            (a₁ + 2 * a₂ * (m₁ - x)) * ((y - m₁) * ProbabilityTheory.gaussianPDFReal m₁ v y) +
            a₂ * ((y - m₁) ^ 2 * ProbabilityTheory.gaussianPDFReal m₁ v y)) := by
      intro y
      have hsq1 : ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) y *
            Real.exp (-c * (y - x)) =
          Real.exp ((c ^ 2 * σ ^ 2 + 2 * c * (x - μ)) / 2) *
            ProbabilityTheory.gaussianPDFReal m₁ (Real.toNNReal (σ ^ 2)) y := by
        have hneg : -c * (y - x) = -(-c) * (x - y) := by ring
        rw [hneg, gaussian_complete_square μ σ (-c) x y hσ]
        have hm1 : μ + -c * σ ^ 2 = m₁ := by dsimp only [m₁]; ring
        have he1 : ((-c) ^ 2 * σ ^ 2 - 2 * -c * (x - μ)) / 2 =
            (c ^ 2 * σ ^ 2 + 2 * c * (x - μ)) / 2 := by ring
        rw [hm1, he1]
      calc
        ProbabilityTheory.gaussianPDFReal μ v y *
            ((a₀ + a₁ * (y - x) + a₂ * (y - x) ^ 2) * Real.exp (-c * (y - x))) =
            (ProbabilityTheory.gaussianPDFReal μ (Real.toNNReal (σ ^ 2)) y *
              Real.exp (-c * (y - x))) * (a₀ + a₁ * (y - x) + a₂ * (y - x) ^ 2) := by ring
        _ = Real.exp ((c ^ 2 * σ ^ 2 + 2 * c * (x - μ)) / 2) *
              ProbabilityTheory.gaussianPDFReal m₁ (Real.toNNReal (σ ^ 2)) y *
              (a₀ + a₁ * (y - x) + a₂ * (y - x) ^ 2) := by rw [hsq1]
        _ = Real.exp ((c ^ 2 * σ ^ 2 + 2 * c * (x - μ)) / 2) *
              ((a₀ + a₁ * (m₁ - x) + a₂ * (m₁ - x) ^ 2) * ProbabilityTheory.gaussianPDFReal m₁ v y +
                (a₁ + 2 * a₂ * (m₁ - x)) *
                  ((y - m₁) * ProbabilityTheory.gaussianPDFReal m₁ v y) +
                a₂ * ((y - m₁) ^ 2 * ProbabilityTheory.gaussianPDFReal m₁ v y)) := by
            have hyx : y - x = (m₁ - x) + (y - m₁) := by ring
            dsimp only [v, m₁]
            rw [hyx]
            ring
    simp_rw [hsq_eq]
    have hint1 : Integrable (fun y ↦ (y - m₁) * ProbabilityTheory.gaussianPDFReal m₁ v y) := by
      simpa using integrable_pow_mul_gaussianPDFReal m₁ hσ 1
    refine (((ProbabilityTheory.integrable_gaussianPDFReal m₁ v).const_mul _).add
      (hint1.const_mul _)).add
      ((integrable_pow_mul_gaussianPDFReal m₁ hσ 2).const_mul _) |>.const_mul _ |>.integrableOn
  have hf_int : Integrable f := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := x)]
    exact hint_left.union (by simpa [Set.compl_Iic] using hint_right)
  have hsplit := integral_add_compl (measurableSet_Iic (a := x)) hf_int
  change ∫ y, f y = _
  rw [← hsplit, Set.compl_Iic]
  have hIic : ∫ y in Iic x, f y =
      let m₂ := μ + c * σ ^ 2
      Real.exp ((c ^ 2 * σ ^ 2 - 2 * c * (x - μ)) / 2) *
        ((a₀ + a₁ * (x - m₂) + a₂ * ((x - m₂) ^ 2 + σ ^ 2)) *
            stdNormalCDF ((x - m₂) / σ) +
          (a₁ + a₂ * (x - m₂)) * (σ / √(2 * π)) *
            Real.exp (-(x - m₂) ^ 2 / (2 * σ ^ 2))) := by
    have hcongr : ∫ y in Iic x, f y = ∫ y in Iic x,
        ProbabilityTheory.gaussianPDFReal μ v y *
          ((a₀ + a₁ * (x - y) + a₂ * (x - y) ^ 2) * Real.exp (-c * (x - y))) := by
      refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
      dsimp only [f]
      rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    rw [hcongr, integral_Iic_gaussian_tilted_poly μ σ c a₀ a₁ a₂ x hσ]
    dsimp only
    ring
  have hIoi : ∫ y in Ioi x, f y =
      let m₁ := μ - c * σ ^ 2
      Real.exp ((c ^ 2 * σ ^ 2 + 2 * c * (x - μ)) / 2) *
        ((a₀ + a₁ * (m₁ - x) + a₂ * ((m₁ - x) ^ 2 + σ ^ 2)) *
            stdNormalCDF ((m₁ - x) / σ) +
          (a₁ + a₂ * (m₁ - x)) * (σ / √(2 * π)) *
            Real.exp (-(m₁ - x) ^ 2 / (2 * σ ^ 2))) := by
    have hneg_eq : ∫ y in Ioi x, f y = ∫ y in Iic (-x),
        ProbabilityTheory.gaussianPDFReal (-μ) v y *
          ((a₀ + a₁ * (-x - y) + a₂ * (-x - y) ^ 2) * Real.exp (-c * (-x - y))) := by
      have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioi x = Iio (-x) := by
        ext t; simp
      have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioi x)
      rw [hpre, ← integral_Iic_eq_integral_Iio] at hcomp
      rw [← hcomp]
      refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
      dsimp only [f]
      rw [TauCeti.Probability.gaussianPDFReal_neg, sub_neg_eq_add,
        show x + y = -(-x - y) by ring, abs_neg, abs_of_nonneg (by linarith [mem_Iic.mp hy])]
    rw [hneg_eq, integral_Iic_gaussian_tilted_poly (-μ) σ c a₀ a₁ a₂ (-x) hσ]
    have hm1 : -x - (-μ + c * σ ^ 2) = (μ - c * σ ^ 2) - x := by ring
    have he1 : (c ^ 2 * σ ^ 2 - 2 * c * (-x - -μ)) / 2 =
        (c ^ 2 * σ ^ 2 + 2 * c * (x - μ)) / 2 := by ring
    dsimp only
    rw [hm1, he1]
    ring
  rw [hIic, hIoi, add_comm]

/-- Closed-form kernel mean embedding of `matern12Kernel` against the univariate Gaussian
measure $\mathcal{N}(\mu, \sigma^2)$. -/
theorem matern12Kernel_mean_gaussian {ℓ μ σ : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (x : ℝ) :
    let Φ : ℝ → ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    kernelMeanEmbedding (matern12Kernel ℓ)
        (ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))) x =
      Real.exp ((σ ^ 2 + 2 * ℓ * (x - μ)) / (2 * ℓ ^ 2)) *
          Φ ((μ - σ ^ 2 / ℓ - x) / σ) +
        Real.exp ((σ ^ 2 - 2 * ℓ * (x - μ)) / (2 * ℓ ^ 2)) *
          Φ ((x - μ - σ ^ 2 / ℓ) / σ) := by
  dsimp only
  have hk : ∀ y : ℝ, matern12Kernel ℓ x y =
      (1 + 0 * |x - y| + 0 * |x - y| ^ 2) * Real.exp (-(1 / ℓ) * |x - y|) := by
    intro y
    rw [matern12Kernel_def]
    ring_nf
  simp_rw [kernelMeanEmbedding_def, hk]
  rw [integral_gaussian_tilted_abs_poly μ σ (1 / ℓ) 1 0 0 x hσ]
  dsimp only [stdNormalCDF]
  have hm1 : μ - 1 / ℓ * σ ^ 2 = μ - σ ^ 2 / ℓ := by ring
  have hm2 : μ + 1 / ℓ * σ ^ 2 = μ + σ ^ 2 / ℓ := by ring
  have hxm2 : x - (μ + σ ^ 2 / ℓ) = x - μ - σ ^ 2 / ℓ := by ring
  have he1 : ((1 / ℓ) ^ 2 * σ ^ 2 + 2 * (1 / ℓ) * (x - μ)) / 2 =
      (σ ^ 2 + 2 * ℓ * (x - μ)) / (2 * ℓ ^ 2) := by
    field_simp [hℓ.ne']
  have he2 : ((1 / ℓ) ^ 2 * σ ^ 2 - 2 * (1 / ℓ) * (x - μ)) / 2 =
      (σ ^ 2 - 2 * ℓ * (x - μ)) / (2 * ℓ ^ 2) := by
    field_simp [hℓ.ne']
  rw [hm1, hm2, hxm2, he1, he2]
  ring

/-- Closed-form kernel mean embedding of `matern32Kernel` against the univariate Gaussian
measure $\mathcal{N}(\mu, \sigma^2)$. -/
theorem matern32Kernel_mean_gaussian {ℓ μ σ : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (x : ℝ) :
    let Φ : ℝ → ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    let μ₁ := μ - √3 * σ ^ 2 / ℓ
    let μ₂ := μ + √3 * σ ^ 2 / ℓ
    kernelMeanEmbedding (matern32Kernel ℓ)
        (ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))) x =
      Real.exp ((3 * σ ^ 2 + 2 * √3 * ℓ * (x - μ)) / (2 * ℓ ^ 2)) *
          ((1 - √3 * (x - μ₁) / ℓ) * Φ ((μ₁ - x) / σ) +
            √(3 * σ ^ 2 / (2 * π * ℓ ^ 2)) * Real.exp (-(μ₁ - x) ^ 2 / (2 * σ ^ 2))) +
        Real.exp ((3 * σ ^ 2 - 2 * √3 * ℓ * (x - μ)) / (2 * ℓ ^ 2)) *
          ((1 + √3 * (x - μ₂) / ℓ) * Φ ((x - μ₂) / σ) +
            √(3 * σ ^ 2 / (2 * π * ℓ ^ 2)) * Real.exp (-(x - μ₂) ^ 2 / (2 * σ ^ 2))) := by
  dsimp only
  have hk : ∀ y : ℝ, matern32Kernel ℓ x y =
      (1 + (√3 / ℓ) * |x - y| + 0 * |x - y| ^ 2) * Real.exp (-(√3 / ℓ) * |x - y|) := by
    intro y
    rw [matern32Kernel_def]
    ring_nf
  simp_rw [kernelMeanEmbedding_def, hk]
  rw [integral_gaussian_tilted_abs_poly μ σ (√3 / ℓ) 1 (√3 / ℓ) 0 x hσ]
  dsimp only [stdNormalCDF]
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hm1 : μ - √3 / ℓ * σ ^ 2 = μ - √3 * σ ^ 2 / ℓ := by ring
  have hm2 : μ + √3 / ℓ * σ ^ 2 = μ + √3 * σ ^ 2 / ℓ := by ring
  have he1 : ((√3 / ℓ) ^ 2 * σ ^ 2 + 2 * (√3 / ℓ) * (x - μ)) / 2 =
      (3 * σ ^ 2 + 2 * √3 * ℓ * (x - μ)) / (2 * ℓ ^ 2) := by
    rw [div_pow, hsq3]
    field_simp [hℓ.ne']
  have he2 : ((√3 / ℓ) ^ 2 * σ ^ 2 - 2 * (√3 / ℓ) * (x - μ)) / 2 =
      (3 * σ ^ 2 - 2 * √3 * ℓ * (x - μ)) / (2 * ℓ ^ 2) := by
    rw [div_pow, hsq3]
    field_simp [hℓ.ne']
  have hcoeff : ∀ z : ℝ,
      (√3 / ℓ + 0 * z) * (σ / √(2 * π)) = √(3 * σ ^ 2 / (2 * π * ℓ ^ 2)) := by
    intro z
    rw [zero_mul, add_zero, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hσ.le,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), Real.sqrt_sq hℓ.le]
    ring
  rw [hm1, hm2, he1, he2, hcoeff, hcoeff]
  field_simp [hℓ.ne']
  ring

/-- Closed-form kernel mean embedding of `matern52Kernel` against the univariate Gaussian
measure $\mathcal{N}(\mu, \sigma^2)$. -/
theorem matern52Kernel_mean_gaussian {ℓ μ σ : ℝ} (hℓ : 0 < ℓ) (hσ : 0 < σ) (x : ℝ) :
    let Φ : ℝ → ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    let μ₃ := μ - √5 * σ ^ 2 / ℓ
    let μ₄ := μ + √5 * σ ^ 2 / ℓ
    kernelMeanEmbedding (matern52Kernel ℓ)
        (ProbabilityTheory.gaussianReal μ (Real.toNNReal (σ ^ 2))) x =
      Real.exp ((5 * σ ^ 2 + 2 * √5 * ℓ * (x - μ)) / (2 * ℓ ^ 2)) *
          ((1 - √5 * (x - μ₃) / ℓ +
              5 * (x ^ 2 - 2 * μ₃ * x + μ₃ ^ 2 + σ ^ 2) / (3 * ℓ ^ 2)) *
            Φ ((μ₃ - x) / σ) +
            (√5 / ℓ + 5 * (μ₃ - x) / (3 * ℓ ^ 2)) * (σ / √(2 * π)) *
              Real.exp (-(μ₃ - x) ^ 2 / (2 * σ ^ 2))) +
        Real.exp ((5 * σ ^ 2 - 2 * √5 * ℓ * (x - μ)) / (2 * ℓ ^ 2)) *
          ((1 + √5 * (x - μ₄) / ℓ +
              5 * (x ^ 2 - 2 * μ₄ * x + μ₄ ^ 2 + σ ^ 2) / (3 * ℓ ^ 2)) *
            Φ ((x - μ₄) / σ) +
            (√5 / ℓ + 5 * (x - μ₄) / (3 * ℓ ^ 2)) * (σ / √(2 * π)) *
              Real.exp (-(x - μ₄) ^ 2 / (2 * σ ^ 2))) := by
  dsimp only
  have hk : ∀ y : ℝ, matern52Kernel ℓ x y =
      (1 + (√5 / ℓ) * |x - y| + (5 / (3 * ℓ ^ 2)) * |x - y| ^ 2) *
        Real.exp (-(√5 / ℓ) * |x - y|) := by
    intro y
    rw [matern52Kernel_def]
    ring_nf
  simp_rw [kernelMeanEmbedding_def, hk]
  rw [integral_gaussian_tilted_abs_poly μ σ (√5 / ℓ) 1 (√5 / ℓ) (5 / (3 * ℓ ^ 2)) x hσ]
  dsimp only [stdNormalCDF]
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hm3 : μ - √5 / ℓ * σ ^ 2 = μ - √5 * σ ^ 2 / ℓ := by ring
  have hm4 : μ + √5 / ℓ * σ ^ 2 = μ + √5 * σ ^ 2 / ℓ := by ring
  have he3 : ((√5 / ℓ) ^ 2 * σ ^ 2 + 2 * (√5 / ℓ) * (x - μ)) / 2 =
      (5 * σ ^ 2 + 2 * √5 * ℓ * (x - μ)) / (2 * ℓ ^ 2) := by
    rw [div_pow, hsq5]
    field_simp [hℓ.ne']
  have he4 : ((√5 / ℓ) ^ 2 * σ ^ 2 - 2 * (√5 / ℓ) * (x - μ)) / 2 =
      (5 * σ ^ 2 - 2 * √5 * ℓ * (x - μ)) / (2 * ℓ ^ 2) := by
    rw [div_pow, hsq5]
    field_simp [hℓ.ne']
  rw [hm3, hm4, he3, he4]
  field_simp [hℓ.ne']
  ring

end GaussianEmbeddings

end

end Papers.arxiv_2504_18830
