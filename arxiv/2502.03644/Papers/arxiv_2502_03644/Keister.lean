module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred J. Hickernell, Nathan Kirk, Aleksei G.
   Sorokin, "Quasi-Monte Carlo Methods: What, Why, and How?", arXiv:2502.03644,
   https://arxiv.org/abs/2502.03644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy
public import PaperLib.Probability.MonteCarlo.Multilevel.Basic

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Keister Integral Reformulations, Midpoint Grids, and Simple Monte Carlo Error

This module formalizes Section 2 ("An Illustration of Quasi-Monte Carlo") of Fred J. Hickernell,
Nathan Kirk, and Aleksei G. Sorokin, *Quasi-Monte Carlo Methods: What, Why, and How?*
(`arXiv:2502.03644`):

- **Keister integral & spherical reduction**: `keisterIntegrand`, `keisterIntegral`,
  `integrable_keisterIntegrand`, `integrableOn_keisterRadial`, `keisterIntegral_eq_radial`
  ($2 \pi^{d/2} / \Gamma(d/2)$ for $d \ge 1$), and `keisterIntegral_zero`.
- **Gaussian & unit-cube reformulations**: `keisterGaussianMeasure`, `keisterGaussianIntegrand`,
  `keisterGaussianMeasure_eq_withDensity`, `rnDeriv_keisterGaussianMeasure`,
  `keisterIntegral_eq_gaussianExpectation`, `keisterUniformTransform`,
  `measurePreserving_keisterUniformTransform`, `keisterUniformIntegrand`,
  `keisterIntegral_eq_uniformCubeExpectation`, `keisterIntegral_eq_setIntegral_Icc`,
  `cubatureMean`, and `keisterSampleMean`.
- **Cartesian midpoint grids & simple i.i.d. MC**: `midpointGrid1D`, `midpointGridSet`,
  `card_midpointGridSet`, `midpointGridSet_subset_Ioo`, `card_image_restrict_midpointGridSet`,
  `disjoint_midpointGridSet_succ`, `integral_cubatureMean_uniformCubeSeqMeasure`,
  `meanSquaredError_cubatureMean_uniformCubeSeqMeasure`,
  `sqrt_meanSquaredError_cubatureMean_uniformCubeSeqMeasure`,
  `sqrt_meanSquaredError_keisterSampleMean_uniformCubeSeqMeasure`,
  `ae_injOn_restrict_uniformCubeSeqMeasure`, and `ae_card_image_restrict_uniformCubeSeqMeasure`.

## Main declarations

- `keisterIntegrand`, `keisterIntegral`, `integrable_keisterIntegrand`,
  `integrableOn_keisterRadial`, `keisterIntegral_eq_radial`, `keisterIntegral_zero`.
- `keisterGaussianMeasure`, `keisterGaussianIntegrand`, `keisterGaussianMeasure_eq_withDensity`,
  `rnDeriv_keisterGaussianMeasure`, `integrable_keisterGaussianIntegrand`,
  `keisterIntegral_eq_gaussianExpectation`.
- `keisterUniformTransform`, `measurePreserving_keisterUniformTransform`,
  `keisterUniformIntegrand`, `keisterUniformIntegrand_eq`, `integrable_keisterUniformIntegrand`,
  `memLp_keisterUniformIntegrand`, `keisterIntegral_eq_uniformCubeExpectation`,
  `keisterIntegral_eq_setIntegral_Icc`, `cubatureMean`, `keisterSampleMean`.
- `midpointGrid1D`, `midpointGridSet`, `card_midpointGrid1D`, `card_midpointGridSet`,
  `card_midpointGridSet_two_six`, `midpointGridSet_subset_Ioo`, `image_restrict_midpointGridSet`,
  `card_image_restrict_midpointGridSet`, `card_image_restrict_midpointGridSet_two_six`,
  `disjoint_midpointGridSet_succ`.
- `integral_cubatureMean_uniformCubeSeqMeasure`, `variance_cubatureMean_uniformCubeSeqMeasure`,
  `meanSquaredError_cubatureMean_uniformCubeSeqMeasure`,
  `sqrt_meanSquaredError_cubatureMean_uniformCubeSeqMeasure`,
  `sqrt_meanSquaredError_keisterSampleMean_uniformCubeSeqMeasure`,
  `ae_injOn_restrict_uniformCubeSeqMeasure`, `ae_card_image_restrict_uniformCubeSeqMeasure`.

## Source correspondence

- `HickernellMCQMC2024_QMCTutorialarxiv.tex`,
  Section 2 (`\label{sec:practice}`, `arXiv:2502.03644`):
  - `\label{eq:keisterA}`: `keisterIntegrand`, `keisterIntegral`, `integrable_keisterIntegrand`,
    `keisterIntegral_zero`.
  - `\label{eq:keisterExact}`: `integrableOn_keisterRadial`, `keisterIntegral_eq_radial`.
  - `\label{eq:sample_mean}`: `cubatureMean`, `cubatureMean_def`, `cubatureMean_apply`,
    `cubatureMean_add`, `cubatureMean_sub`, `cubatureMean_const_mul`, `cubatureMean_const`.
  - `\label{eq:keisterB}`: `keisterGaussianMeasure`, `keisterGaussianIntegrand`,
    `keisterGaussianMeasure_eq_withDensity`, `rnDeriv_keisterGaussianMeasure`,
    `integrable_keisterGaussianIntegrand`, `keisterIntegral_eq_gaussianExpectation`.
  - `\label{eq:keisterC}`: `keisterUniformTransform`, `measurePreserving_keisterUniformTransform`,
    `keisterUniformIntegrand`, `keisterUniformIntegrand_eq`, `integrable_keisterUniformIntegrand`,
    `memLp_keisterUniformIntegrand`, `keisterIntegral_eq_uniformCubeExpectation`,
    `keisterIntegral_eq_setIntegral_Icc`.
  - `\label{eq:sample_mean_Keister}`: `keisterSampleMean`, `keisterSampleMean_eq`.
  - Cartesian grid properties: `midpointGrid1D`,
    `midpointGridSet`, `card_midpointGrid1D`, `card_midpointGridSet`,
    `card_midpointGridSet_two_six`, `midpointGridSet_subset_Ioo`,
    `image_restrict_midpointGridSet`, `card_image_restrict_midpointGridSet`,
    `card_image_restrict_midpointGridSet_two_six`, `disjoint_midpointGridSet_succ`.
  - `\label{eq:IIDerror}` and i.i.d. projection properties:
    `integral_cubatureMean_uniformCubeSeqMeasure`,
    `estimatorBias_cubatureMean_uniformCubeSeqMeasure`,
    `variance_cubatureMean_uniformCubeSeqMeasure`,
    `meanSquaredError_cubatureMean_uniformCubeSeqMeasure`,
    `sqrt_meanSquaredError_cubatureMean_uniformCubeSeqMeasure`,
    `integral_keisterSampleMean_uniformCubeSeqMeasure`,
    `meanSquaredError_keisterSampleMean_uniformCubeSeqMeasure`,
    `sqrt_meanSquaredError_keisterSampleMean_uniformCubeSeqMeasure`,
    `ae_injOn_restrict_uniformCubeSeqMeasure`, `ae_card_image_restrict_uniformCubeSeqMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2502_03644

/-! ### 1. Keister Integral and Spherical Coordinates -/

/-- The $d$-dimensional Keister integrand $\cos(\lVert \boldsymbol{t} \rVert_2)
\exp(-\lVert \boldsymbol{t} \rVert_2^2)$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def keisterIntegrand (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.cos ‖t‖ * Real.exp (-‖t‖ ^ 2)

theorem keisterIntegrand_def (d : ℕ) :
    keisterIntegrand d = fun t ↦ Real.cos ‖t‖ * Real.exp (-‖t‖ ^ 2) := by rfl

@[simp, grind =] theorem keisterIntegrand_apply (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    keisterIntegrand d t = Real.cos ‖t‖ * Real.exp (-‖t‖ ^ 2) := by rfl

/-- The $d$-dimensional Keister integral
$\mu_d = \int_{\mathbb{R}^d} \cos(\lVert \boldsymbol{t} \rVert_2)
\exp(-\lVert \boldsymbol{t} \rVert_2^2)\,\mathrm{d}\boldsymbol{t}$. -/
noncomputable def keisterIntegral (d : ℕ) : ℝ :=
  ∫ t : EuclideanSpace ℝ (Fin d), keisterIntegrand d t

theorem keisterIntegral_def (d : ℕ) :
    keisterIntegral d = ∫ t : EuclideanSpace ℝ (Fin d), keisterIntegrand d t := by rfl

/-- For $d \ge 1$, the radial Keister integrand $r \mapsto \cos(r) \exp(-r^2) r^{d-1}$ is Lebesgue
integrable on $(0, \infty)$. -/
theorem integrableOn_keisterRadial {d : ℕ} (hd : 1 ≤ d) :
    IntegrableOn (fun r : ℝ ↦ Real.cos r * Real.exp (-r ^ 2) * r ^ (d - 1)) (Set.Ioi 0) volume := by
  have hs : -1 < ((d : ℝ) - 1) := by linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr hd]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one hs).mono'
    (((Real.continuous_cos.mul (Real.continuous_exp.comp (continuous_pow 2).neg)).mul
      (continuous_pow (d - 1))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hrpow : r ^ (d - 1) = r ^ ((d : ℝ) - 1) := by
    rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hr _),
    hrpow, neg_one_mul, mul_comm _ (r ^ ((d : ℝ) - 1))]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.exp_pos _).le
    (Real.abs_cos_le_one r)) (Real.rpow_nonneg hr.le _)

private lemma volume_euclideanSpace_fin_zero :
    (volume : Measure (EuclideanSpace ℝ (Fin 0))) = Measure.dirac 0 := by
  rw [← (PiLp.volume_preserving_toLp (Fin 0)).map_eq, Measure.volume_pi_eq_dirac 0,
    Measure.map_dirac' (PiLp.volume_preserving_toLp (Fin 0)).measurable 0]
  rfl

/-- The $d$-dimensional Keister integrand is Lebesgue integrable on `EuclideanSpace ℝ (Fin d)` for
every dimension $d \in \mathbb{N}$. -/
theorem integrable_keisterIntegrand (d : ℕ) : Integrable (keisterIntegrand d) volume := by
  rcases d.eq_zero_or_pos with rfl | hd
  · rw [volume_euclideanSpace_fin_zero]; exact integrable_dirac (by simp)
  · have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hd)
    rw [keisterIntegrand_def, integrable_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin d)) volume
      (f := fun r ↦ Real.cos r * Real.exp (-r ^ 2)), finrank_euclideanSpace_fin]
    exact (integrableOn_keisterRadial hd).congr_fun (fun r _ ↦ by rw [smul_eq_mul, mul_comm])
      measurableSet_Ioi

/-- In dimension $d = 0$, the Keister integral equals $1$. -/
@[simp] theorem keisterIntegral_zero : keisterIntegral 0 = 1 := by
  rw [keisterIntegral_def, volume_euclideanSpace_fin_zero, integral_dirac, keisterIntegrand_apply]
  simp

/-- Spherical-coordinate reduction of the Keister integral: for $d \ge 1$,
$\mu_d = \frac{2 \pi^{d/2}}{\Gamma(d/2)} \int_0^\infty \cos(r) \exp(-r^2) r^{d-1}\,\mathrm{d}r$. -/
theorem keisterIntegral_eq_radial {d : ℕ} (hd : 1 ≤ d) :
    keisterIntegral d = (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) *
      ∫ r in Set.Ioi (0 : ℝ), Real.cos r * Real.exp (-r ^ 2) * r ^ (d - 1) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  rw [keisterIntegral_def, keisterIntegrand_def,
    integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin d)) volume
      (fun r ↦ Real.cos r * Real.exp (-r ^ 2)), finrank_euclideanSpace_fin]
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin d))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
      √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
    rw [measureReal_def, EuclideanSpace.volume_ball (Fin d) 0 1, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  have hsurf : (d : ℝ) * (√Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    have hd2 : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    rw [Real.Gamma_add_one hd2.ne', Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le]
    field_simp
  have hint : (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) • (Real.cos r * Real.exp (-r ^ 2))) =
      ∫ r in Set.Ioi (0 : ℝ), Real.cos r * Real.exp (-r ^ 2) * r ^ (d - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [smul_eq_mul, mul_comm]
  rw [hball, hint, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, hsurf]

/-! ### 2. Gaussian Expectation Reformulation -/

/-- Product Gaussian law $\mathcal{N}(\boldsymbol{0}, \mathsf{I}_d / 2)$ on $\mathbb{R}^d$, defined
as the product of $d$ independent $\mathcal{N}(0, 1/2)$ marginals on `Fin d → ℝ`. -/
noncomputable def keisterGaussianMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ gaussianReal 0 (1 / 2)

theorem keisterGaussianMeasure_def (d : ℕ) :
    keisterGaussianMeasure d = Measure.pi fun _ : Fin d ↦ gaussianReal 0 (1 / 2) := by rfl

/-- `keisterGaussianMeasure d` is a probability measure on `Fin d → ℝ`. -/
instance instIsProbabilityMeasureKeisterGaussianMeasure (d : ℕ) :
    IsProbabilityMeasure (keisterGaussianMeasure d) := by
  rw [keisterGaussianMeasure_def]; infer_instance

/-- The Gaussian-space Keister integrand
$g(\boldsymbol{t}) = \pi^{d/2} \cos(\lVert \boldsymbol{t} \rVert_2)$ on `Fin d → ℝ`. -/
noncomputable def keisterGaussianIntegrand (d : ℕ) (t : Fin d → ℝ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) * Real.cos ‖(WithLp.equiv 2 (Fin d → ℝ)).symm t‖

theorem keisterGaussianIntegrand_def (d : ℕ) :
    keisterGaussianIntegrand d =
      fun t ↦ Real.pi ^ ((d : ℝ) / 2) * Real.cos ‖(WithLp.equiv 2 (Fin d → ℝ)).symm t‖ := by rfl

@[simp, grind =] theorem keisterGaussianIntegrand_apply (d : ℕ) (t : Fin d → ℝ) :
    keisterGaussianIntegrand d t =
      Real.pi ^ ((d : ℝ) / 2) * Real.cos ‖(WithLp.equiv 2 (Fin d → ℝ)).symm t‖ := by rfl

private lemma prod_gaussianPDFReal_one_half (d : ℕ) (t : Fin d → ℝ) :
    (∏ j : Fin d, gaussianPDFReal 0 (1 / 2) (t j)) =
      Real.exp (-‖(WithLp.equiv 2 (Fin d → ℝ)).symm t‖ ^ 2) / Real.pi ^ ((d : ℝ) / 2) := by
  have h1d : ∀ x : ℝ, gaussianPDFReal 0 (1 / 2) x = (√Real.pi)⁻¹ * Real.exp (-x ^ 2) := fun x ↦ by
    rw [gaussianPDFReal]
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
    rw [show (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, div_one]
  have hpow : (√Real.pi)⁻¹ ^ d = (Real.pi ^ ((d : ℝ) / 2))⁻¹ := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le]; congr 2; ring
  have hnorm : ∑ j : Fin d, -(t j) ^ 2 = -‖(WithLp.equiv 2 (Fin d → ℝ)).symm t‖ ^ 2 := by
    rw [Finset.sum_neg_distrib, EuclideanSpace.real_norm_sq_eq]; simp
  rw [Finset.prod_congr rfl fun j _ ↦ h1d (t j), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, hpow, hnorm]
  ring

private lemma measurable_keisterGaussianDensity (d : ℕ) :
    Measurable fun t : Fin d → ℝ ↦ ENNReal.ofReal
      (Real.exp (-‖(WithLp.equiv 2 (Fin d → ℝ)).symm t‖ ^ 2) / Real.pi ^ ((d : ℝ) / 2)) :=
  Measurable.ennreal_ofReal <| Measurable.div (Real.continuous_exp.measurable.comp
    (((continuous_norm.comp
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).pow 2).neg.measurable)) measurable_const

/-- Exact Lebesgue density representation of `keisterGaussianMeasure d` on `Fin d → ℝ` with
joint density $\exp(-\lVert \boldsymbol{t} \rVert_2^2) / \pi^{d/2}$. -/
theorem keisterGaussianMeasure_eq_withDensity (d : ℕ) :
    keisterGaussianMeasure d = volume.withDensity fun t : Fin d → ℝ ↦ ENNReal.ofReal
      (Real.exp (-‖(WithLp.equiv 2 (Fin d → ℝ)).symm t‖ ^ 2) / Real.pi ^ ((d : ℝ) / 2)) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hγ : (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 (1 / 2) x)) =
      gaussianReal 0 (1 / 2) := by
    rw [gaussianReal_of_var_ne_zero 0 hv, gaussianPDF_def]
  have : IsProbabilityMeasure (volume.withDensity fun x ↦
      ENNReal.ofReal (gaussianPDFReal 0 (1 / 2) x)) := hγ.symm ▸ inferInstance
  rw [keisterGaussianMeasure_def, show (fun _ : Fin d ↦ gaussianReal 0 (1 / 2)) =
      fun _ : Fin d ↦ volume.withDensity fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 (1 / 2) x) from
      funext fun _ ↦ hγ.symm,
    TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ)) fun _ ↦
      (measurable_gaussianPDFReal 0 (1 / 2)).ennreal_ofReal, ← MeasureTheory.volume_pi]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ gaussianPDFReal_nonneg 0 (1 / 2) (t j),
    prod_gaussianPDFReal_one_half]

/-- Radon–Nikodym derivative of `keisterGaussianMeasure d` with respect to Lebesgue `volume` on
`Fin d → ℝ`. -/
theorem rnDeriv_keisterGaussianMeasure (d : ℕ) :
    (keisterGaussianMeasure d).rnDeriv volume =ᵐ[volume] fun t : Fin d → ℝ ↦ ENNReal.ofReal
      (Real.exp (-‖(WithLp.equiv 2 (Fin d → ℝ)).symm t‖ ^ 2) / Real.pi ^ ((d : ℝ) / 2)) := by
  rw [keisterGaussianMeasure_eq_withDensity d]
  exact Measure.rnDeriv_withDensity volume (measurable_keisterGaussianDensity d)

private lemma memLp_keisterGaussianIntegrand (d : ℕ) :
    MemLp (keisterGaussianIntegrand d) 2 (keisterGaussianMeasure d) := by
  have hcont : Continuous (keisterGaussianIntegrand d) := by
    rw [keisterGaussianIntegrand_def]
    exact continuous_const.mul (Real.continuous_cos.comp
      (continuous_norm.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous))
  refine MemLp.of_bound hcont.aestronglyMeasurable (Real.pi ^ ((d : ℝ) / 2))
    (ae_of_all _ fun t ↦ ?_)
  rw [keisterGaussianIntegrand_apply, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos Real.pi_pos _)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- The Gaussian Keister integrand
$g(\boldsymbol{t}) = \pi^{d/2} \cos(\lVert \boldsymbol{t} \rVert_2)$ is integrable under
`keisterGaussianMeasure d`. -/
theorem integrable_keisterGaussianIntegrand (d : ℕ) :
    Integrable (keisterGaussianIntegrand d) (keisterGaussianMeasure d) :=
  (memLp_keisterGaussianIntegrand d).integrable one_le_two

/-- Gaussian expectation reformulation of the Keister integral:
$\mu_d = \mathbb{E}_{\boldsymbol{T} \sim \mathcal{N}(\boldsymbol{0}, \mathsf{I}_d / 2)}
[\pi^{d/2} \cos(\lVert \boldsymbol{T} \rVert_2)]$. -/
theorem keisterIntegral_eq_gaussianExpectation (d : ℕ) :
    keisterIntegral d = ∫ t, keisterGaussianIntegrand d t ∂keisterGaussianMeasure d := by
  rw [keisterGaussianMeasure_eq_withDensity d,
    integral_withDensity_eq_integral_toReal_smul (measurable_keisterGaussianDensity d)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpoint : ∀ t : Fin d → ℝ,
      (ENNReal.ofReal (Real.exp (-‖(WithLp.equiv 2 (Fin d → ℝ)).symm t‖ ^ 2) /
          Real.pi ^ ((d : ℝ) / 2))).toReal • keisterGaussianIntegrand d t =
        keisterIntegrand d ((WithLp.equiv 2 (Fin d → ℝ)).symm t) := fun t ↦ by
    have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, keisterGaussianIntegrand_apply,
      keisterIntegrand_apply]
    field_simp [hpi]
  simp_rw [hpoint]
  have hmp : MeasurePreserving (@WithLp.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have haesm : AEStronglyMeasurable (keisterIntegrand d)
      (Measure.map (@WithLp.toLp 2 (Fin d → ℝ)) volume) :=
    hmp.map_eq.symm ▸ (integrable_keisterIntegrand d).aestronglyMeasurable
  rw [keisterIntegral_def, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable haesm]
  rfl

/-! ### 3. Inverse-CDF Uniform Cube Reformulation and Cubature Sample Mean -/

/-- Coordinatewise inverse-CDF transformation
$\boldsymbol{x} \mapsto (\Phi^{-1}(x_1), \dots, \Phi^{-1}(x_d)) / \sqrt{2}$ mapping $[0, 1]^d$ to
$\mathbb{R}^d$. -/
noncomputable def keisterUniformTransform (d : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ stdNormalQuantile (x j) / √2

theorem keisterUniformTransform_def (d : ℕ) :
    keisterUniformTransform d = fun x j ↦ stdNormalQuantile (x j) / √2 := by rfl

@[simp, grind =] theorem keisterUniformTransform_apply (d : ℕ) (x : Fin d → ℝ) (j : Fin d) :
    keisterUniformTransform d x j = stdNormalQuantile (x j) / √2 := by rfl

private lemma measurePreserving_stdNormalQuantile_div_sqrt_two :
    MeasurePreserving (fun u : ℝ ↦ stdNormalQuantile u / √2)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (gaussianReal 0 (1 / 2)) := by
  have h1 : MeasurePreserving stdNormalQuantile (volume.restrict (Set.Icc (0 : ℝ) 1))
      (gaussianReal 0 1) := by
    rw [funext stdNormalQuantile_eq_quantile, ← restrict_Ioo_eq_restrict_Icc]
    exact Measure.measurePreserving_quantile (gaussianReal 0 1)
  refine (⟨measurable_id.div_const √2, ?_⟩ :
    MeasurePreserving (· / √2) (gaussianReal 0 1) (gaussianReal 0 (1 / 2))).comp h1
  rw [gaussianReal_map_div_const √2, zero_div]
  congr 1; ext; simp [Real.sq_sqrt zero_le_two]

/-- The coordinatewise inverse-CDF map `keisterUniformTransform d` is measure-preserving from
`ProbabilityTheory.uniformCubeMeasure d` to `keisterGaussianMeasure d`. -/
theorem measurePreserving_keisterUniformTransform (d : ℕ) :
    MeasurePreserving (keisterUniformTransform d) (uniformCubeMeasure d)
      (keisterGaussianMeasure d) := by
  rw [uniformCubeMeasure_def, keisterGaussianMeasure_def, keisterUniformTransform_def]
  exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_stdNormalQuantile_div_sqrt_two

/-- The unit-cube Keister integrand $f(\boldsymbol{x}) = g(\Phi^{-1}(\boldsymbol{x}) / \sqrt{2})$ on
`Fin d → ℝ`. -/
noncomputable def keisterUniformIntegrand (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  keisterGaussianIntegrand d (keisterUniformTransform d x)

theorem keisterUniformIntegrand_def (d : ℕ) :
    keisterUniformIntegrand d = fun x ↦ keisterGaussianIntegrand d (keisterUniformTransform d x) :=
  by rfl

@[simp, grind =] theorem keisterUniformIntegrand_apply (d : ℕ) (x : Fin d → ℝ) :
    keisterUniformIntegrand d x = keisterGaussianIntegrand d (keisterUniformTransform d x) := by rfl

/-- Explicit inverse-CDF formula for `keisterUniformIntegrand`:
$f(\boldsymbol{x}) = \pi^{d/2} \cos(\lVert (\Phi^{-1}(x_1), \dots, \Phi^{-1}(x_d)) \rVert_2 /
\sqrt{2})$. -/
theorem keisterUniformIntegrand_eq (d : ℕ) (x : Fin d → ℝ) :
    keisterUniformIntegrand d x = Real.pi ^ ((d : ℝ) / 2) *
      Real.cos (‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ stdNormalQuantile (x j))‖ / √2) := by
  rw [keisterUniformIntegrand_apply, keisterGaussianIntegrand_apply]; congr 2
  have hsmul : (WithLp.equiv 2 (Fin d → ℝ)).symm (keisterUniformTransform d x) =
      (√2)⁻¹ • (WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ stdNormalQuantile (x j)) := by
    ext j; simp [div_eq_inv_mul]
  rw [hsmul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), div_eq_inv_mul]

/-- The unit-cube Keister integrand belongs to $L^2(\mathcal{U}[0, 1]^d)$. -/
theorem memLp_keisterUniformIntegrand (d : ℕ) :
    MemLp (keisterUniformIntegrand d) 2 (uniformCubeMeasure d) :=
  (memLp_keisterGaussianIntegrand d).comp_measurePreserving
    (measurePreserving_keisterUniformTransform d)

/-- The unit-cube Keister integrand is integrable under `ProbabilityTheory.uniformCubeMeasure d`. -/
theorem integrable_keisterUniformIntegrand (d : ℕ) :
    Integrable (keisterUniformIntegrand d) (uniformCubeMeasure d) :=
  (memLp_keisterUniformIntegrand d).integrable one_le_two

/-- Unit-cube expectation reformulation of the Keister integral:
$\mu_d = \int f(\boldsymbol{x})\,\mathrm{d}\mathcal{U}[0, 1]^d(\boldsymbol{x})$. -/
theorem keisterIntegral_eq_uniformCubeExpectation (d : ℕ) :
    keisterIntegral d = ∫ x, keisterUniformIntegrand d x ∂uniformCubeMeasure d := by
  have hmp := measurePreserving_keisterUniformTransform d
  have haesm : AEStronglyMeasurable (keisterGaussianIntegrand d)
      (Measure.map (keisterUniformTransform d) (uniformCubeMeasure d)) :=
    hmp.map_eq.symm ▸ (integrable_keisterGaussianIntegrand d).aestronglyMeasurable
  rw [keisterIntegral_eq_gaussianExpectation d, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable haesm]
  rfl

/-- Set-integral form of the Keister integral over the closed unit hypercube $[0, 1]^d$:
$\mu_d = \int_{[0, 1]^d} f(\boldsymbol{x})\,\mathrm{d}\boldsymbol{x}$. -/
theorem keisterIntegral_eq_setIntegral_Icc (d : ℕ) :
    keisterIntegral d = ∫ x in Set.Icc (0 : Fin d → ℝ) 1, keisterUniformIntegrand d x := by
  rw [keisterIntegral_eq_uniformCubeExpectation d, uniformCubeMeasure_eq_restrict_Icc]

/-- The $n$-node cubature sample mean $\hat{\mu}_n = n^{-1} \sum_{i=0}^{n-1} f(\boldsymbol{x}_i)$
of $f : (\mathrm{Fin}\,d \to \mathbb{R}) \to \mathbb{R}$ along a node sequence $x$. -/
noncomputable def cubatureMean {d : ℕ} (n : ℕ) (f : (Fin d → ℝ) → ℝ) (x : ℕ → Fin d → ℝ) : ℝ :=
  mcSampleMean n (fun i ↦ f (x i))

/-- Unfolding of `cubatureMean` in terms of `ProbabilityTheory.mcSampleMean`. -/
theorem cubatureMean_def {d : ℕ} (n : ℕ) (f : (Fin d → ℝ) → ℝ) (x : ℕ → Fin d → ℝ) :
    cubatureMean n f x = mcSampleMean n (fun i ↦ f (x i)) := by rfl

@[simp, grind =] theorem cubatureMean_apply {d : ℕ} (n : ℕ) (f : (Fin d → ℝ) → ℝ)
    (x : ℕ → Fin d → ℝ) : cubatureMean n f x = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i) := by rfl

/-- Additivity of `cubatureMean` in the integrand. -/
theorem cubatureMean_add {d : ℕ} (n : ℕ) (f g : (Fin d → ℝ) → ℝ) (x : ℕ → Fin d → ℝ) :
    cubatureMean n (fun u ↦ f u + g u) x = cubatureMean n f x + cubatureMean n g x :=
  mcSampleMean_add n (fun i ↦ f (x i)) (fun i ↦ g (x i))

/-- Linearity of `cubatureMean` under integrand subtraction. -/
theorem cubatureMean_sub {d : ℕ} (n : ℕ) (f g : (Fin d → ℝ) → ℝ) (x : ℕ → Fin d → ℝ) :
    cubatureMean n (fun u ↦ f u - g u) x = cubatureMean n f x - cubatureMean n g x :=
  mcSampleMean_sub n (fun i ↦ f (x i)) (fun i ↦ g (x i))

/-- Homogeneous scalar multiplication for `cubatureMean`. -/
theorem cubatureMean_const_mul {d : ℕ} (n : ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : ℕ → Fin d → ℝ) : cubatureMean n (fun u ↦ c * f u) x = c * cubatureMean n f x :=
  mcSampleMean_const_mul n c (fun i ↦ f (x i))

/-- The cubature sample mean of a constant function equals that constant whenever $n > 0$. -/
theorem cubatureMean_const {d n : ℕ} (hn : 0 < n) (c : ℝ) (x : ℕ → Fin d → ℝ) :
    cubatureMean n (fun _ ↦ c) x = c :=
  mcSampleMean_const hn c

/-- The $n$-node cubature sample mean for the $d$-dimensional Keister integral. -/
noncomputable def keisterSampleMean (d n : ℕ) (x : ℕ → Fin d → ℝ) : ℝ :=
  cubatureMean n (keisterUniformIntegrand d) x

theorem keisterSampleMean_def (d n : ℕ) (x : ℕ → Fin d → ℝ) :
    keisterSampleMean d n x = cubatureMean n (keisterUniformIntegrand d) x := by rfl

@[simp, grind =] theorem keisterSampleMean_apply (d n : ℕ) (x : ℕ → Fin d → ℝ) :
    keisterSampleMean d n x = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, keisterUniformIntegrand d (x i) :=
  by rfl

/-- Explicit inverse-CDF sum formula for `keisterSampleMean`. -/
theorem keisterSampleMean_eq (d n : ℕ) (x : ℕ → Fin d → ℝ) :
    keisterSampleMean d n x = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.pi ^ ((d : ℝ) / 2) *
      Real.cos (‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun j ↦ stdNormalQuantile (x i j))‖ / √2) := by
  rw [keisterSampleMean_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ keisterUniformIntegrand_eq d (x i))

/-! ### 4. Cartesian Midpoint Grids: Sparsity, Projection Collapse, and Non-Extensibility -/

/-- One-dimensional $m$-point midpoint grid $\{(2k + 1)/(2m) : 0 \le k < m\} \subset (0, 1)$. -/
noncomputable def midpointGrid1D (m : ℕ) : Finset ℝ :=
  (Finset.range m).image fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)

theorem midpointGrid1D_def (m : ℕ) :
    midpointGrid1D m =
      (Finset.range m).image fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem mem_midpointGrid1D {m : ℕ} {u : ℝ} :
    u ∈ midpointGrid1D m ↔ ∃ k < m, ((2 * k + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = u := by
  simp [midpointGrid1D_def]

/-- Cartesian $d$-dimensional tensor-product midpoint grid
$\{1/(2m), \dots, (2m - 1)/(2m)\}^d \subset (0, 1)^d$. -/
noncomputable def midpointGridSet (m d : ℕ) : Finset (Fin d → ℝ) :=
  Fintype.piFinset fun _ : Fin d ↦ midpointGrid1D m

theorem midpointGridSet_def (m d : ℕ) :
    midpointGridSet m d = Fintype.piFinset fun _ : Fin d ↦ midpointGrid1D m := by rfl

@[simp, grind =] theorem mem_midpointGridSet {m d : ℕ} {x : Fin d → ℝ} :
    x ∈ midpointGridSet m d ↔ ∀ j : Fin d, x j ∈ midpointGrid1D m := by
  rw [midpointGridSet_def, Fintype.mem_piFinset]

/-- The 1D midpoint grid `midpointGrid1D m` has cardinality $m$. -/
@[simp] theorem card_midpointGrid1D (m : ℕ) : (midpointGrid1D m).card = m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [midpointGrid1D_def]
  · rw [midpointGrid1D_def, Finset.card_image_of_injective, Finset.card_range]
    intro k₁ k₂ hk
    have h2m : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
    have hnat : 2 * k₁ + 1 = 2 * k₂ + 1 := Nat.cast_inj.mp ((div_left_inj₀ h2m).mp hk)
    omega

/-- The $d$-dimensional Cartesian midpoint grid `midpointGridSet m d` has cardinality $m^d$. -/
@[simp] theorem card_midpointGridSet (m d : ℕ) : (midpointGridSet m d).card = m ^ d := by
  rw [midpointGridSet_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_midpointGrid1D]

/-- A two-point six-dimensional Cartesian midpoint grid has $2^6 = 64$ nodes. -/
theorem card_midpointGridSet_two_six : (midpointGridSet 2 6).card = 64 := by
  rw [card_midpointGridSet]; norm_num

/-- Every point of `midpointGridSet m d` lies strictly inside $(0, 1)^d$. -/
theorem midpointGridSet_subset_Ioo (m d : ℕ) :
    (midpointGridSet m d : Set (Fin d → ℝ)) ⊆ Set.pi Set.univ (fun _ ↦ Set.Ioo (0 : ℝ) 1) := by
  intro x hx j _
  obtain ⟨k, hk, hxk⟩ := mem_midpointGrid1D.mp ((mem_midpointGridSet.mp hx) j)
  rw [← hxk]
  have h2m : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  exact ⟨div_pos (by positivity) h2m, (div_lt_one h2m).mpr (by exact_mod_cast (by omega))⟩

/-- Projecting `midpointGridSet m d` ($m \ge 1$) onto any coordinate subset $S$ yields the
$|S|$-dimensional Cartesian midpoint grid on $S$. -/
theorem image_restrict_midpointGridSet {m d : ℕ} (hm : 1 ≤ m) (S : Finset (Fin d)) :
    (midpointGridSet m d).image (fun x (j : S) ↦ x j.val) =
      Fintype.piFinset fun _ : S ↦ midpointGrid1D m := by
  ext y
  simp only [Finset.mem_image, mem_midpointGridSet, Fintype.mem_piFinset]
  refine ⟨fun ⟨x, hx, hxy⟩ j ↦ hxy ▸ hx j.val, fun hy ↦ ?_⟩
  have hc₀ : ((1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) ∈ midpointGrid1D m :=
    mem_midpointGrid1D.mpr ⟨0, hm, by simp⟩
  refine ⟨fun i ↦ if hi : i ∈ S then y ⟨i, hi⟩ else ((1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ),
    fun i ↦ ?_, funext fun j ↦ dite_eq_left j.2⟩
  dsimp only; split_ifs with hi
  · exact hy ⟨i, hi⟩
  · exact hc₀

/-- Projection collapse of Cartesian midpoint grids: for $m \ge 1$, projecting the $m^d$ nodes of
`midpointGridSet m d` onto $S$ leaves only $m^{|S|}$ distinct projected nodes. -/
theorem card_image_restrict_midpointGridSet {m d : ℕ} (hm : 1 ≤ m) (S : Finset (Fin d)) :
    ((midpointGridSet m d).image (fun x (j : S) ↦ x j.val)).card = m ^ S.card := by
  rw [image_restrict_midpointGridSet hm S, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, card_midpointGrid1D]

/-- Any two-dimensional coordinate projection of the $64$-node six-dimensional grid
`midpointGridSet 2 6` contains only $4$ distinct projected nodes. -/
theorem card_image_restrict_midpointGridSet_two_six {S : Finset (Fin 6)} (hS : S.card = 2) :
    ((midpointGridSet 2 6).image (fun x (j : S) ↦ x j.val)).card = 4 := by
  rw [card_image_restrict_midpointGridSet (by norm_num) S, hS]; norm_num

/-- Non-extensibility of Cartesian midpoint grids: in dimension $d \ge 1$, moving from level $m$ to
level $m + 1$ shares zero nodes (`Disjoint (midpointGridSet m d) (midpointGridSet (m + 1) d)`). -/
theorem disjoint_midpointGridSet_succ (m : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    Disjoint (midpointGridSet m d) (midpointGridSet (m + 1) d) := by
  rw [Finset.disjoint_left]
  intro x hxm hxsucc
  obtain ⟨k, hk, hxk⟩ := mem_midpointGrid1D.mp ((mem_midpointGridSet.mp hxm) ⟨0, hd⟩)
  obtain ⟨l, _, hxl⟩ := mem_midpointGrid1D.mp ((mem_midpointGridSet.mp hxsucc) ⟨0, hd⟩)
  have hm_pos : 0 < m := by omega
  have heq_nat : (2 * k + 1) * (2 * (m + 1)) = (2 * l + 1) * (2 * m) := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp (hxk.trans hxl.symm)
  have heq_half : (2 * k + 1) * (m + 1) = (2 * l + 1) * m := by
    have : 2 * ((2 * k + 1) * (m + 1)) = 2 * ((2 * l + 1) * m) := by linarith
    omega
  have hmod1 : ((2 * k + 1) * (m + 1)) % 2 = (m + 1) % 2 := by
    rw [Nat.mul_mod, show (2 * k + 1) % 2 = 1 by omega]; omega
  have hmod2 : ((2 * l + 1) * m) % 2 = m % 2 := by
    rw [Nat.mul_mod, show (2 * l + 1) % 2 = 1 by omega]; omega
  omega

/-! ### 5. Simple Monte Carlo RMSE and Distinct Low-Dimensional Projections -/

/-- For $n \ge 1$ and $f \in L^1(\mathcal{U}[0, 1]^d)$, the i.i.d. cubature sample mean is an
unbiased estimator of $\int f\,\mathrm{d}\mathcal{U}[0, 1]^d$. -/
theorem integral_cubatureMean_uniformCubeSeqMeasure {d n : ℕ} (hn : 1 ≤ n)
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (uniformCubeMeasure d)) :
    ∫ ω, cubatureMean n f ω ∂uniformCubeSeqMeasure d = ∫ x, f x ∂uniformCubeMeasure d := by
  simp_rw [cubatureMean_def]
  refine integral_mcSampleMean_eq hn
    (fun i _ ↦ (measurePreserving_eval_uniformCubeSeqMeasure d i).integrable_comp_of_integrable hf)
    fun i _ ↦ ?_
  have hmp := measurePreserving_eval_uniformCubeSeqMeasure d i
  have haesm : AEStronglyMeasurable f
      (Measure.map (fun ω : ℕ → Fin d → ℝ ↦ ω i) (uniformCubeSeqMeasure d)) :=
    hmp.map_eq.symm ▸ hf.aestronglyMeasurable
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable haesm]

/-- For $n \ge 1$ and $f \in L^1(\mathcal{U}[0, 1]^d)$, `ProbabilityTheory.estimatorBias` of the
i.i.d. cubature sample mean vanishes. -/
theorem estimatorBias_cubatureMean_uniformCubeSeqMeasure {d n : ℕ} (hn : 1 ≤ n)
    {f : (Fin d → ℝ) → ℝ} (hf : Integrable f (uniformCubeMeasure d)) :
    estimatorBias (fun ω ↦ cubatureMean n f ω) (∫ x, f x ∂uniformCubeMeasure d)
      (uniformCubeSeqMeasure d) = 0 := by
  rw [estimatorBias_apply, integral_cubatureMean_uniformCubeSeqMeasure hn hf, sub_self]

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX : X₁ =ᵐ[μ] X₂) (hY : Y₁ =ᵐ[μ] Y₂) :
    cov[X₁, Y₁; μ] = cov[X₂, Y₂; μ] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  exact integral_congr_ae (by filter_upwards [hX, hY] with _ h1 h2; rw [h1, h2])

/-- For $n \ge 1$ and $f \in L^2(\mathcal{U}[0, 1]^d)$, the variance of the $n$-node i.i.d.
cubature sample mean equals $\mathrm{Var}(f(\boldsymbol{X})) / n$. -/
theorem variance_cubatureMean_uniformCubeSeqMeasure {d n : ℕ} (hn : 1 ≤ n)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (uniformCubeMeasure d)) :
    variance (fun ω ↦ cubatureMean n f ω) (uniformCubeSeqMeasure d) =
      variance f (uniformCubeMeasure d) / (n : ℝ) := by
  let g := hf.aemeasurable.mk f
  have hg_meas : Measurable g := hf.aemeasurable.measurable_mk
  have hf_ae : f =ᵐ[uniformCubeMeasure d] g := hf.aemeasurable.ae_eq_mk
  have hobs_ae : ∀ i : ℕ, (fun ω : ℕ → Fin d → ℝ ↦ f (ω i)) =ᵐ[uniformCubeSeqMeasure d]
      fun ω ↦ g (ω i) := fun i ↦
    (measurePreserving_eval_uniformCubeSeqMeasure d i).quasiMeasurePreserving.ae_eq_comp hf_ae
  simp_rw [cubatureMean_def]
  refine variance_mcSampleMean_of_cov_eq_zero hn
    (fun i _ ↦ hf.comp_measurePreserving (measurePreserving_eval_uniformCubeSeqMeasure d i))
    (fun i _ ↦ ?_) (fun i _ j _ hij ↦ ?_)
  · have hmp := measurePreserving_eval_uniformCubeSeqMeasure d i
    rw [variance_congr (hobs_ae i), variance_congr hf_ae, ← hmp.map_eq,
      variance_map hg_meas.aemeasurable hmp.measurable.aemeasurable]; rfl
  · have hgL2 : ∀ k : ℕ, MemLp (fun ω ↦ g (ω k)) 2 (uniformCubeSeqMeasure d) := fun k ↦
      (hf.ae_eq hf_ae).comp_measurePreserving (measurePreserving_eval_uniformCubeSeqMeasure d k)
    rw [covariance_congr_ae (hobs_ae i) (hobs_ae j)]
    exact (((iIndepFun_eval_uniformCubeSeqMeasure d).indepFun hij).comp
      hg_meas hg_meas).covariance_eq_zero (hgL2 i) (hgL2 j)

/-- Mean squared error of the $n$-node i.i.d. cubature sample mean for $n \ge 1$ and
$f \in L^2(\mathcal{U}[0, 1]^d)$:
$\mathbb{E}[(\hat{\mu}_n - \mu)^2] = \mathrm{Var}(f(\boldsymbol{X})) / n$. -/
theorem meanSquaredError_cubatureMean_uniformCubeSeqMeasure {d n : ℕ} (hn : 1 ≤ n)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (uniformCubeMeasure d)) :
    meanSquaredError (fun ω ↦ cubatureMean n f ω) (∫ x, f x ∂uniformCubeMeasure d)
      (uniformCubeSeqMeasure d) = variance f (uniformCubeMeasure d) / (n : ℝ) := by
  have hmem : MemLp (fun ω ↦ cubatureMean n f ω) 2 (uniformCubeSeqMeasure d) := by
    simp_rw [cubatureMean_def]
    exact memLp_mcSampleMean fun i _ ↦
      hf.comp_measurePreserving (measurePreserving_eval_uniformCubeSeqMeasure d i)
  rw [meanSquaredError_eq_variance_add_estimatorBias_sq hmem,
    variance_cubatureMean_uniformCubeSeqMeasure hn hf,
    estimatorBias_cubatureMean_uniformCubeSeqMeasure hn (hf.integrable one_le_two), sq, mul_zero,
    add_zero]

/-- Root mean squared error of simple i.i.d. Monte Carlo cubature for $n \ge 1$ and
$f \in L^2(\mathcal{U}[0, 1]^d)$:
$\sqrt{\mathbb{E}[(\hat{\mu}_n - \mu)^2]} = \sqrt{\mathrm{Var}(f(\boldsymbol{X}))} / \sqrt{n}$. -/
theorem sqrt_meanSquaredError_cubatureMean_uniformCubeSeqMeasure {d n : ℕ} (hn : 1 ≤ n)
    {f : (Fin d → ℝ) → ℝ} (hf : MemLp f 2 (uniformCubeMeasure d)) :
    √(meanSquaredError (fun ω ↦ cubatureMean n f ω) (∫ x, f x ∂uniformCubeMeasure d)
      (uniformCubeSeqMeasure d)) = √(variance f (uniformCubeMeasure d)) / √(n : ℝ) := by
  rw [meanSquaredError_cubatureMean_uniformCubeSeqMeasure hn hf,
    Real.sqrt_div (variance_nonneg f (uniformCubeMeasure d))]

/-- Unbiasedness of `keisterSampleMean d n` for `keisterIntegral d` under i.i.d. uniform
sampling when $n \ge 1$. -/
theorem integral_keisterSampleMean_uniformCubeSeqMeasure {d n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, keisterSampleMean d n ω ∂uniformCubeSeqMeasure d = keisterIntegral d := by
  rw [keisterIntegral_eq_uniformCubeExpectation d]
  exact integral_cubatureMean_uniformCubeSeqMeasure hn (integrable_keisterUniformIntegrand d)

/-- Mean squared error of `keisterSampleMean d n` relative to `keisterIntegral d` under
i.i.d. uniform sampling for $n \ge 1$. -/
theorem meanSquaredError_keisterSampleMean_uniformCubeSeqMeasure {d n : ℕ} (hn : 1 ≤ n) :
    meanSquaredError (keisterSampleMean d n) (keisterIntegral d) (uniformCubeSeqMeasure d) =
      variance (keisterUniformIntegrand d) (uniformCubeMeasure d) / (n : ℝ) := by
  rw [keisterIntegral_eq_uniformCubeExpectation d]
  exact meanSquaredError_cubatureMean_uniformCubeSeqMeasure hn (memLp_keisterUniformIntegrand d)

/-- Root mean squared error of `keisterSampleMean d n` relative to `keisterIntegral d`
under i.i.d. uniform sampling for $n \ge 1$. -/
theorem sqrt_meanSquaredError_keisterSampleMean_uniformCubeSeqMeasure {d n : ℕ} (hn : 1 ≤ n) :
    √(meanSquaredError (keisterSampleMean d n) (keisterIntegral d) (uniformCubeSeqMeasure d)) =
      √(variance (keisterUniformIntegrand d) (uniformCubeMeasure d)) / √(n : ℝ) := by
  rw [keisterIntegral_eq_uniformCubeExpectation d]
  exact sqrt_meanSquaredError_cubatureMean_uniformCubeSeqMeasure hn
    (memLp_keisterUniformIntegrand d)

private lemma ae_coord_ne_uniformCubeSeqMeasure {d : ℕ} {a b : ℕ} (hab : a ≠ b) (j₀ : Fin d) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d, ω a j₀ ≠ ω b j₀ := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ₁ := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  let φ : Fin 2 → ℕ := ![a, b]
  have hφ_inj : Function.Injective φ := fun u v huv ↦ by
    fin_cases u <;> fin_cases v <;> simp [φ, hab, hab.symm] at huv ⊢
  have hmp_seq := measurePreserving_comp_uniformCubeSeqMeasure d hφ_inj
  have hmp_two := measurePreserving_finTwoArrow (uniformCubeMeasure d)
  have hmp_eval : MeasurePreserving (Function.eval j₀) (uniformCubeMeasure d) μ₁ := by
    rw [uniformCubeMeasure_def]; exact measurePreserving_eval (fun _ : Fin d ↦ μ₁) j₀
  have hmp_pair : MeasurePreserving (fun ω : ℕ → Fin d → ℝ ↦ (ω a j₀, ω b j₀))
      (uniformCubeSeqMeasure d) (μ₁.prod μ₁) :=
    (hmp_eval.prod hmp_eval).comp (hmp_two.comp hmp_seq)
  have hdiag : ∀ᵐ p : ℝ × ℝ ∂μ₁.prod μ₁, p.1 ≠ p.2 := by
    rw [ae_iff, show {p : ℝ × ℝ | ¬ p.1 ≠ p.2} = {p : ℝ × ℝ | p.1 = p.2} by ext p; simp,
      Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [Pi.zero_apply, show Prod.mk u ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {u} by ext v; simp [eq_comm],
      measure_singleton]
  exact hmp_pair.quasiMeasurePreserving.ae hdiag

/-- Under `ProbabilityTheory.uniformCubeSeqMeasure d`, in any nonempty coordinate projection
$S \subseteq \{0, \dots, d - 1\}$, the first $n$ projected i.i.d. nodes are almost surely pairwise
distinct. -/
theorem ae_injOn_restrict_uniformCubeSeqMeasure {d : ℕ} (n : ℕ) {S : Finset (Fin d)}
    (hS : S.Nonempty) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d,
      Set.InjOn (fun (i : Fin n) (j : S) ↦ ω i.val j.val) Set.univ := by
  obtain ⟨j₀, hj₀⟩ := hS
  have hall : ∀ᵐ ω ∂uniformCubeSeqMeasure d,
      ∀ i₁ : Fin n, ∀ i₂ : Fin n, i₁ ≠ i₂ → ω i₁.val j₀ ≠ ω i₂.val j₀ := by
    rw [ae_all_iff]; intro i₁; rw [ae_all_iff]; intro i₂
    by_cases hij : i₁ = i₂
    · exact ae_of_all _ fun _ hne ↦ False.elim (hne hij)
    · filter_upwards [ae_coord_ne_uniformCubeSeqMeasure (Fin.val_ne_of_ne hij) j₀] with ω hω _
      exact hω
  filter_upwards [hall] with ω hω i₁ _ i₂ _ heq
  by_contra hij
  exact hω i₁ i₂ hij (congrFun heq ⟨j₀, hj₀⟩)

/-- Under `ProbabilityTheory.uniformCubeSeqMeasure d`, in any nonempty coordinate projection
$S \subseteq \{0, \dots, d - 1\}$, the projected image of the first $n$ i.i.d. nodes almost surely
has full cardinality $n$. -/
theorem ae_card_image_restrict_uniformCubeSeqMeasure {d : ℕ} (n : ℕ) {S : Finset (Fin d)}
    (hS : S.Nonempty) :
    ∀ᵐ ω ∂uniformCubeSeqMeasure d,
      ((Finset.univ : Finset (Fin n)).image (fun i (j : S) ↦ ω i.val j.val)).card = n := by
  filter_upwards [ae_injOn_restrict_uniformCubeSeqMeasure n hS] with ω hinj
  rw [Finset.card_image_of_injOn (fun i _ i' _ h ↦ hinj trivial trivial h), Finset.card_fin]

end Papers.arxiv_2502_03644
