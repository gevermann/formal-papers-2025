module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, "Distributions based
   on Stable Mixtures and Gamma-Stable Convolutions", arXiv:2507.06665,
   https://arxiv.org/abs/2507.06665. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Author: Nomvelo Karabo Sibisi
- Title: Distributions based on Stable Mixtures and Gamma-Stable Convolutions
- Source: arXiv:2507.06665 (v1, 2025-07-09), https://arxiv.org/abs/2507.06665
- Copyright © 2025 Nomvelo Karabo Sibisi, retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/ and
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: provided as-is without warranties of any kind (CC BY 4.0, Section 5).
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: nothing here implies endorsement by the original author or licensor.
-/

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Gamma, Power-Kernel, and Beta Scale-Mixture Preliminaries

This module formalizes (under standard Lean axioms) the Gamma, unnormalized power-kernel,
Dirac-shifted power-kernel, and Beta product-density preliminaries from `arXiv:2507.06665v1`,
built directly on Mathlib's `ProbabilityTheory.gammaPDFReal`, `ProbabilityTheory.gammaMeasure`,
`ProbabilityTheory.betaPDFReal`, `ProbabilityTheory.betaMeasure`, `MeasureTheory.Measure.conv`,
and `ProbabilityTheory.HasLaw` inside `Papers.arxiv_2507_06665`.

## Main declarations

* `powerKernel`, `powerKernel_def`, `powerKernel_of_pos`, `powerKernel_of_nonpos`,
  `powerKernel_zero_right`, `powerKernel_nonneg`, `powerKernel_pos`,
  `continuousOn_powerKernel`, `measurable_powerKernel`, `measurable_uncurry_powerKernel`:
  the unnormalized power density $\rho_\nu(t) = t^{\nu - 1} / \Gamma(\nu)$ on $(0, \infty)$.
* `gammaPDFReal_eq_mul_powerKernel`, `laplace_gammaMeasure`, `laplace_gammaPDFReal`,
  `integrableOn_exp_neg_mul_powerKernel`, `laplace_powerKernel`: factorization of the Gamma
  density via `powerKernel` and Laplace transforms of `gammaMeasure`, `gammaPDFReal`, and
  `powerKernel`.
* `shiftedPowerKernel`, `shiftedPowerKernel_def`, `shiftedPowerKernel_of_gt`,
  `shiftedPowerKernel_of_le`, `shiftedPowerKernel_nonneg`, `measurable_shiftedPowerKernel`,
  `withDensity_powerKernel_conv_dirac`, `integrableOn_exp_neg_mul_shiftedPowerKernel`,
  `laplace_shiftedPowerKernel`, `laplace_shiftedPowerKernel_one`: the Dirac-shifted power density
  $\{\rho_\nu \star \delta_c\}(u) = \rho_\nu(u - c)\mathbf{1}_{(c, \infty)}(u)$, its genuine
  measure-convolution identity with `Measure.dirac c`, and its Laplace transform on $(0, \infty)$.
* `betaPDFReal_eq_gamma_ratio`: Gamma-ratio representation of `betaPDFReal` on $(0, 1)$.
* `betaScaleProductPDFReal`, `betaScaleProductPDF`, `betaScaleProductMeasure`,
  `betaScaleProductPDFReal_eq_setIntegral_Ioi`: multiplicative Beta-scale mixture density
  $\int_0^1 f(t / u)\,\mathrm{beta}(u \mid a, b)\,du / u$ and its change-of-variable equivalence
  with $\int_t^\infty f(u)\,\mathrm{beta}(t / u \mid a, b)\,du / u$.
* `map_mul_fst_prod_betaMeasure`, `IndepFun.hasLaw_mul_fst_betaMeasure_withDensity`,
  `map_mul_prod_withDensity_betaMeasure`, `integrable_betaScaleProductPDFReal`,
  `integral_betaScaleProductPDFReal`, `isProbabilityMeasure_betaScaleProductMeasure`,
  `IndepFun.hasLaw_mul_betaMeasure_withDensity`, `isProbabilityMeasure_betaScaleProduct_gamma_one`:
  joint density of $(U B_{a,b}, U)$ and marginal density of $U B_{a,b}$ for independent
  $U \sim f$ on $(0, \infty)$ and $B_{a,b} \sim \mathrm{Beta}(a, b)$, together with a concrete
  probability-measure witness.

## Source correspondence

In `Integral_Representation_2025.tex`:
* `\label{sec:gamma}`, `\label{eq:gamma}`: `powerKernel`, `gammaPDFReal_eq_mul_powerKernel`.
* `\label{eq:gammaLT}`: `laplace_gammaMeasure`, `laplace_gammaPDFReal`.
* `\label{eq:powerLT}`: `integrableOn_exp_neg_mul_powerKernel`, `laplace_powerKernel`.
* Shifted power kernel `\{\rho_\nu \star \delta_c\}` (Section 1.2 and proof of
  `\label{thm:rho_stable_convolution}`): `shiftedPowerKernel`,
  `withDensity_powerKernel_conv_dirac`, `integrableOn_exp_neg_mul_shiftedPowerKernel`,
  `laplace_shiftedPowerKernel`, `laplace_shiftedPowerKernel_one`.
* `\label{sec:beta}`, `\label{eq:beta}`: `betaPDFReal_eq_gamma_ratio`.
* `\label{eq:jointdensity}`: `map_mul_fst_prod_betaMeasure`,
  `IndepFun.hasLaw_mul_fst_betaMeasure_withDensity`.
* `\label{eq:productdensity}`: `betaScaleProductPDFReal`, `betaScaleProductPDF`,
  `betaScaleProductMeasure`, `betaScaleProductPDFReal_eq_setIntegral_Ioi`,
  `map_mul_prod_withDensity_betaMeasure`, `integrable_betaScaleProductPDFReal`,
  `integral_betaScaleProductPDFReal`, `isProbabilityMeasure_betaScaleProductMeasure`,
  `IndepFun.hasLaw_mul_betaMeasure_withDensity`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2507_06665

/-! ### Unnormalized power kernel and Gamma Laplace transform -/

/-- The unnormalized power density `t ^ (ν - 1) / Γ(ν)` on `(0, ∞)`, vanishing on `(-∞, 0]`. -/
noncomputable def powerKernel (ν t : ℝ) : ℝ :=
  if 0 < t then t ^ (ν - 1) / Real.Gamma ν else 0

/-- Explicit conditional formula defining `powerKernel`. -/
theorem powerKernel_def (ν t : ℝ) :
    powerKernel ν t = if 0 < t then t ^ (ν - 1) / Real.Gamma ν else 0 :=
  rfl

/-- Evaluation of `powerKernel ν t` on `(0, ∞)`. -/
@[simp, grind =]
theorem powerKernel_of_pos {ν t : ℝ} (ht : 0 < t) :
    powerKernel ν t = t ^ (ν - 1) / Real.Gamma ν := by
  rw [powerKernel_def, ite_eq_left ht]

/-- Evaluation of `powerKernel ν t` on `(-∞, 0]`. -/
@[simp, grind =]
theorem powerKernel_of_nonpos {ν t : ℝ} (ht : t ≤ 0) :
    powerKernel ν t = 0 := by
  rw [powerKernel_def, ite_eq_right ht.not_gt]

/-- At the origin, `powerKernel ν 0` vanishes. -/
theorem powerKernel_zero_right (ν : ℝ) :
    powerKernel ν 0 = 0 :=
  powerKernel_of_nonpos le_rfl

/-- For positive shape `ν > 0`, `powerKernel ν` is everywhere nonnegative. -/
theorem powerKernel_nonneg {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    0 ≤ powerKernel ν t := by
  rw [powerKernel_def]
  split_ifs with ht
  · exact div_nonneg (Real.rpow_nonneg ht.le _) (Real.Gamma_pos_of_pos hν).le
  · exact le_rfl

/-- For positive shape `ν > 0` and positive argument `t > 0`, `powerKernel ν t` is strictly
positive. -/
theorem powerKernel_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    0 < powerKernel ν t := by
  rw [powerKernel_of_pos ht]
  exact div_pos (Real.rpow_pos_of_pos ht _) (Real.Gamma_pos_of_pos hν)

/-- For every parameter `ν`, `powerKernel ν` is continuous on the open half-line `(0, ∞)`. -/
@[fun_prop]
theorem continuousOn_powerKernel (ν : ℝ) :
    ContinuousOn (powerKernel ν) (Ioi 0) := by
  refine ContinuousOn.congr (f := fun t : ℝ ↦ t ^ (ν - 1) / Real.Gamma ν) ?_ fun t ht ↦
    powerKernel_of_pos ht
  exact (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).div_const _

/-- The uncurried power kernel `(ν, t) ↦ powerKernel ν t` is jointly Borel measurable on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_uncurry_powerKernel :
    Measurable (Function.uncurry powerKernel) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.2} := measurableSet_Ioi.preimage measurable_snd
  refine Measurable.ite hset ?_ measurable_const
  exact (measurable_snd.pow (measurable_fst.sub_const 1)).div
    (Real.measurable_Gamma.comp measurable_fst)

/-- For every parameter `ν`, `powerKernel ν` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_powerKernel (ν : ℝ) :
    Measurable (powerKernel ν) :=
  measurable_uncurry_powerKernel.comp (Measurable.prodMk measurable_const measurable_id)

/-- On `(0, ∞)`, the Gamma density `gammaPDFReal ν lam t` factors as `lam ^ ν`, the unnormalized
power kernel `powerKernel ν t`, and the exponential factor `exp (-(lam * t))`. -/
theorem gammaPDFReal_eq_mul_powerKernel {ν lam t : ℝ} (ht : 0 < t) :
    gammaPDFReal ν lam t = lam ^ ν * powerKernel ν t * Real.exp (-(lam * t)) := by
  rw [gammaPDFReal, ite_eq_left ht.le, powerKernel_of_pos ht]
  ring

/-- Laplace transform of `gammaMeasure ν lam` for `ν > 0`, `lam > 0`, and `x ≥ 0`:
`∫ t, exp (-(x * t)) ∂gammaMeasure ν lam = lam ^ ν / (lam + x) ^ ν`. -/
theorem laplace_gammaMeasure {ν lam x : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂gammaMeasure ν lam = lam ^ ν / (lam + x) ^ ν := by
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hν hlam (by linarith : -x < lam)
  have hpos : 0 < lam + x := by linarith
  have hratio : 1 - -x / lam = (lam + x) / lam := by
    field_simp [hlam.ne']
    ring
  rw [mgf] at hmgf
  simp only [id_eq, neg_mul] at hmgf
  rw [hmgf, hratio, Real.rpow_neg (div_nonneg hpos.le hlam.le),
    Real.div_rpow hpos.le hlam.le, inv_div]

/-- Laplace transform of the Gamma density `gammaPDFReal ν lam` over `(0, ∞)` for `ν > 0`,
`lam > 0`, and `x ≥ 0`. -/
theorem laplace_gammaPDFReal {ν lam x : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hx : 0 ≤ x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * gammaPDFReal ν lam t =
      lam ^ ν / (lam + x) ^ ν := by
  rw [← laplace_gammaMeasure hν hlam hx,
    TauCeti.Probability.integral_gammaMeasure_eq hν hlam]
  have hcompl : ∀ t ∉ Ici (0 : ℝ), gammaPDFReal ν lam t • Real.exp (-(x * t)) = 0 := by
    intro t ht
    rw [gammaPDFReal, ite_eq_right (show ¬ 0 ≤ t from ht), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- For `ν > 0` and `x > 0`, the damped power kernel `t ↦ exp (-(x * t)) * powerKernel ν t` is
integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_powerKernel {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    IntegrableOn (fun t ↦ Real.exp (-(x * t)) * powerKernel ν t) (Ioi 0) := by
  have hpdf : IntegrableOn (fun t ↦ (x ^ ν)⁻¹ * gammaPDFReal ν x t) (Ioi 0) :=
    ((TauCeti.Probability.integrable_gammaPDFReal hν hx).const_mul (x ^ ν)⁻¹).integrableOn
  refine hpdf.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [gammaPDFReal_eq_mul_powerKernel ht]
  have hxν : x ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx ν).ne'
  field_simp [hxν]

/-- Laplace transform of the unnormalized power kernel `powerKernel ν` over `(0, ∞)` for `ν > 0`
and `x > 0`: `∫ t in Ioi 0, exp (-(x * t)) * powerKernel ν t = x ^ (-ν)`. -/
theorem laplace_powerKernel {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * powerKernel ν t = x ^ (-ν) := by
  have hcongr : ∀ t ∈ Ioi (0 : ℝ),
      Real.exp (-(x * t)) * powerKernel ν t =
        (Real.Gamma ν)⁻¹ * (t ^ (ν - 1) * Real.exp (-(x * t))) := by
    intro t ht
    rw [powerKernel_of_pos ht]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hν hx, one_div, Real.inv_rpow hx.le,
    Real.rpow_neg hx.le]
  field_simp [(Real.Gamma_pos_of_pos hν).ne']

/-! ### Dirac-shifted power kernel and measure convolution -/

/-- The Dirac-shifted power density `(u - c) ^ (ν - 1) / Γ(ν)` for `u > c`, vanishing for
`u ≤ c`. -/
noncomputable def shiftedPowerKernel (ν c u : ℝ) : ℝ :=
  powerKernel ν (u - c)

/-- Definition of `shiftedPowerKernel` as a translate of `powerKernel`. -/
theorem shiftedPowerKernel_def (ν c u : ℝ) :
    shiftedPowerKernel ν c u = powerKernel ν (u - c) :=
  rfl

/-- Evaluation of `shiftedPowerKernel ν c u` above the threshold `c < u`. -/
@[simp, grind =]
theorem shiftedPowerKernel_of_gt {ν c u : ℝ} (hcu : c < u) :
    shiftedPowerKernel ν c u = (u - c) ^ (ν - 1) / Real.Gamma ν := by
  rw [shiftedPowerKernel_def, powerKernel_of_pos (sub_pos.mpr hcu)]

/-- Evaluation of `shiftedPowerKernel ν c u` at or below the threshold `u ≤ c`. -/
@[simp, grind =]
theorem shiftedPowerKernel_of_le {ν c u : ℝ} (huc : u ≤ c) :
    shiftedPowerKernel ν c u = 0 := by
  rw [shiftedPowerKernel_def, powerKernel_of_nonpos (sub_nonpos.mpr huc)]

/-- For positive shape `ν > 0`, `shiftedPowerKernel ν c` is everywhere nonnegative. -/
theorem shiftedPowerKernel_nonneg {ν : ℝ} (hν : 0 < ν) (c u : ℝ) :
    0 ≤ shiftedPowerKernel ν c u :=
  powerKernel_nonneg hν (u - c)

/-- For all parameters `ν` and `c`, `shiftedPowerKernel ν c` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_shiftedPowerKernel (ν c : ℝ) :
    Measurable (shiftedPowerKernel ν c) :=
  (measurable_powerKernel ν).comp (measurable_sub_const c)

/-- Additive convolution of the measure with density `powerKernel ν` and `Measure.dirac c` is the
measure with density `shiftedPowerKernel ν c`. -/
theorem withDensity_powerKernel_conv_dirac (ν c : ℝ) :
    ((volume.withDensity fun t ↦ ENNReal.ofReal (powerKernel ν t)) ∗ Measure.dirac c) =
      volume.withDensity fun u ↦ ENNReal.ofReal (shiftedPowerKernel ν c u) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (powerKernel ν t)
  have _ : SigmaFinite (volume.withDensity g) :=
    SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  rw [Measure.conv_dirac (volume.withDensity g) c]
  exact Measure.map_add_right_withDensity volume g c

private lemma image_add_const_Ioi_zero (c : ℝ) :
    (fun t : ℝ ↦ t + c) '' Ioi 0 = Ioi c := by
  ext u
  simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨t, ht, htu⟩ ↦ by linarith, fun hcu ↦ ⟨u - c, sub_pos.mpr hcu, sub_add_cancel u c⟩⟩

private lemma exp_neg_mul_shiftedPowerKernel_add (ν c x t : ℝ) :
    Real.exp (-(x * (t + c))) * shiftedPowerKernel ν c (t + c) =
      Real.exp (-(c * x)) * (Real.exp (-(x * t)) * powerKernel ν t) := by
  rw [shiftedPowerKernel_def, add_sub_cancel_right,
    show -(x * (t + c)) = -(c * x) + -(x * t) by ring, Real.exp_add, mul_assoc]

/-- For `ν > 0`, `c ≥ 0`, and `x > 0`, `u ↦ exp (-(x * u)) * shiftedPowerKernel ν c u` is
integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_shiftedPowerKernel {ν c x : ℝ}
    (hν : 0 < ν) (hc : 0 ≤ c) (hx : 0 < x) :
    IntegrableOn (fun u ↦ Real.exp (-(x * u)) * shiftedPowerKernel ν c u) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hc, integrableOn_union]
  refine ⟨?_, ?_⟩
  · refine integrableOn_zero.congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
    rw [shiftedPowerKernel_of_le hu.2, mul_zero]
  · rw [← image_add_const_Ioi_zero c,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun t _ ↦ ((hasDerivAt_id' t).add_const c).hasDerivWithinAt)
        (add_left_injective c).injOn]
    simp only [abs_one, one_smul, exp_neg_mul_shiftedPowerKernel_add]
    exact (integrableOn_exp_neg_mul_powerKernel hν hx).const_mul _

/-- Laplace transform of `shiftedPowerKernel ν c` over `(0, ∞)` for `ν > 0`, `c ≥ 0`, and `x > 0`:
`∫ u in Ioi 0, exp (-(x * u)) * shiftedPowerKernel ν c u = x ^ (-ν) * exp (-(c * x))`. -/
theorem laplace_shiftedPowerKernel {ν c x : ℝ} (hν : 0 < ν) (hc : 0 ≤ c) (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * shiftedPowerKernel ν c u =
      x ^ (-ν) * Real.exp (-(c * x)) := by
  have hint := integrableOn_exp_neg_mul_shiftedPowerKernel hν hc hx
  rw [← Ioc_union_Ioi_eq_Ioi hc] at hint ⊢
  rw [integrableOn_union] at hint
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint.1 hint.2]
  have hzero : ∫ u in Ioc 0 c, Real.exp (-(x * u)) * shiftedPowerKernel ν c u = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
      rw [shiftedPowerKernel_of_le hu.2, mul_zero]
  rw [hzero, zero_add, ← image_add_const_Ioi_zero c,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ ((hasDerivAt_id' t).add_const c).hasDerivWithinAt)
      (add_left_injective c).injOn]
  simp only [abs_one, one_smul, exp_neg_mul_shiftedPowerKernel_add]
  rw [integral_const_mul, laplace_powerKernel hν hx, mul_comm]

/-- Specialization of `laplace_shiftedPowerKernel` to unit shift `c = 1`:
`∫ u in Ioi 0, exp (-(x * u)) * shiftedPowerKernel ν 1 u = x ^ (-ν) * exp (-x)`. -/
theorem laplace_shiftedPowerKernel_one {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * shiftedPowerKernel ν 1 u =
      x ^ (-ν) * Real.exp (-x) := by
  simpa only [one_mul] using laplace_shiftedPowerKernel hν zero_le_one hx

/-! ### Beta density Gamma-ratio formula and Beta scale-mixture density -/

/-- For positive shapes `a > 0`, `b > 0` and `t ∈ (0, 1)`, the Beta probability density equals
`(Γ(a + b) / (Γ(a) * Γ(b))) * t ^ (a - 1) * (1 - t) ^ (b - 1)`. -/
theorem betaPDFReal_eq_gamma_ratio {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    betaPDFReal a b t =
      Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b) *
        t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rw [betaPDFReal, ite_eq_left ⟨ht.1, ht.2⟩, beta]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
    (Real.Gamma_pos_of_pos (add_pos ha hb)).ne']

/-- The real-valued multiplicative Beta-scale mixture density
`∫ u in Ioo 0 1, f (t / u) * betaPDFReal a b u / u` on `(0, ∞)`, vanishing on `(-∞, 0]`. -/
noncomputable def betaScaleProductPDFReal (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  if 0 < t then ∫ u in Ioo (0 : ℝ) 1, f (t / u) * betaPDFReal a b u / u else 0

/-- The `ℝ≥0∞`-valued multiplicative Beta-scale mixture density lifting
`betaScaleProductPDFReal`. -/
noncomputable def betaScaleProductPDF (f : ℝ → ℝ) (a b t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (betaScaleProductPDFReal f a b t)

/-- The measure on `ℝ` with density `betaScaleProductPDF f a b` with respect to Lebesgue
measure. -/
noncomputable def betaScaleProductMeasure (f : ℝ → ℝ) (a b : ℝ) : Measure ℝ :=
  volume.withDensity (betaScaleProductPDF f a b)

/-- Explicit conditional formula defining `betaScaleProductPDFReal`. -/
theorem betaScaleProductPDFReal_def (f : ℝ → ℝ) (a b t : ℝ) :
    betaScaleProductPDFReal f a b t =
      if 0 < t then ∫ u in Ioo (0 : ℝ) 1, f (t / u) * betaPDFReal a b u / u else 0 :=
  rfl

/-- Evaluation of `betaScaleProductPDFReal f a b t` on `(0, ∞)`. -/
@[simp, grind =]
theorem betaScaleProductPDFReal_of_pos {f : ℝ → ℝ} {a b t : ℝ} (ht : 0 < t) :
    betaScaleProductPDFReal f a b t =
      ∫ u in Ioo (0 : ℝ) 1, f (t / u) * betaPDFReal a b u / u := by
  rw [betaScaleProductPDFReal_def, ite_eq_left ht]

/-- Evaluation of `betaScaleProductPDFReal f a b t` on `(-∞, 0]`. -/
@[simp, grind =]
theorem betaScaleProductPDFReal_of_nonpos {f : ℝ → ℝ} {a b t : ℝ} (ht : t ≤ 0) :
    betaScaleProductPDFReal f a b t = 0 := by
  rw [betaScaleProductPDFReal_def, ite_eq_right ht.not_gt]

/-- Explicit definition of `betaScaleProductPDF` via `ENNReal.ofReal`. -/
theorem betaScaleProductPDF_def (f : ℝ → ℝ) (a b t : ℝ) :
    betaScaleProductPDF f a b t = ENNReal.ofReal (betaScaleProductPDFReal f a b t) :=
  rfl

/-- Explicit definition of `betaScaleProductMeasure` via `volume.withDensity`. -/
theorem betaScaleProductMeasure_def (f : ℝ → ℝ) (a b : ℝ) :
    betaScaleProductMeasure f a b = volume.withDensity (betaScaleProductPDF f a b) :=
  rfl

/-- For `a > 0`, `b > 0`, and nonnegative `f`, `betaScaleProductPDFReal f a b` is everywhere
nonnegative. -/
theorem betaScaleProductPDFReal_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hf : ∀ u, 0 ≤ f u) (t : ℝ) :
    0 ≤ betaScaleProductPDFReal f a b t := by
  rw [betaScaleProductPDFReal_def]
  split_ifs with ht
  · exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      div_nonneg (mul_nonneg (hf _) (TauCeti.Probability.betaPDFReal_nonneg ha hb u)) hu.1.le
  · exact le_rfl

/-- Whenever `f` is Borel measurable, `betaScaleProductPDFReal f a b` is Borel measurable. -/
@[fun_prop]
theorem measurable_betaScaleProductPDFReal {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    Measurable (betaScaleProductPDFReal f a b) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hprod : StronglyMeasurable
      (fun p : ℝ × ℝ ↦ f (p.1 / p.2) * betaPDFReal a b p.2 / p.2) :=
    (((hf.comp (measurable_fst.div measurable_snd)).mul
      ((measurable_betaPDFReal a b).comp measurable_snd)).div measurable_snd).stronglyMeasurable
  exact hprod.integral_prod_right'.measurable

/-- Whenever `f` is Borel measurable, `betaScaleProductPDF f a b` is Borel measurable. -/
@[fun_prop]
theorem measurable_betaScaleProductPDF {f : ℝ → ℝ} (hf : Measurable f) (a b : ℝ) :
    Measurable (betaScaleProductPDF f a b) :=
  (measurable_betaScaleProductPDFReal hf a b).ennreal_ofReal

/-! ### Change-of-variable equivalence between `(0, 1)` and `(t, ∞)` integral representations -/

private lemma image_const_div_Ioo {t : ℝ} (ht : 0 < t) :
    (fun u : ℝ ↦ t / u) '' Ioo (0 : ℝ) 1 = Ioi t := by
  ext w
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    exact (lt_div_iff₀ hu0).mpr (mul_lt_of_lt_one_right ht hu1)
  · intro htw
    have hw : 0 < w := ht.trans htw
    exact ⟨t / w, ⟨div_pos ht hw, (div_lt_one hw).mpr htw⟩, div_div_cancel₀ ht.ne'⟩

private lemma injOn_const_div_Ioo {t : ℝ} (ht : 0 < t) :
    InjOn (fun u : ℝ ↦ t / u) (Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ _ heq
  have h := congrArg (fun z : ℝ ↦ t / z) heq
  simpa only [div_div_cancel₀ ht.ne'] using h

private lemma hasDerivWithinAt_const_div_Ioo (t : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun v : ℝ ↦ t / v) (-(t / u ^ 2)) (Ioo (0 : ℝ) 1) u := by
  have h := (hasDerivAt_inv hu.1.ne').const_mul t
  simp only [← div_eq_mul_inv, mul_neg] at h
  exact h.hasDerivWithinAt

private lemma setLIntegral_betaScaleProduct_Ioi_eq_Ioo {f : ℝ → ℝ} {a b t : ℝ} (ht : 0 < t) :
    (∫⁻ w in Ioi t, ENNReal.ofReal (f w * betaPDFReal a b (t / w) / w)) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (f (t / u) * betaPDFReal a b u / u) := by
  rw [← image_const_div_Ioo ht,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun u hu ↦ hasDerivWithinAt_const_div_Ioo t hu) (injOn_const_div_Ioo ht)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hjac : 0 ≤ t / u ^ 2 := div_nonneg ht.le (sq_nonneg u)
  rw [abs_neg, abs_of_nonneg hjac, div_div_cancel₀ ht.ne', ← ENNReal.ofReal_mul hjac]
  congr 1
  field_simp [ht.ne', hu.1.ne']

/-- Change-of-variable identity (`u ↦ t / u`) equating the `(0, 1)` and `(t, ∞)` integral forms
of the Beta scale-mixture density for `t > 0`. -/
theorem betaScaleProductPDFReal_eq_setIntegral_Ioi {f : ℝ → ℝ} {a b t : ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    betaScaleProductPDFReal f a b t =
      ∫ u in Ioi t, f u * betaPDFReal a b (t / u) / u := by
  rw [betaScaleProductPDFReal_of_pos ht]
  have hnn_Ioo : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun u ↦ f (t / u) * betaPDFReal a b u / u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact div_nonneg (mul_nonneg (hf_nonneg _)
      (TauCeti.Probability.betaPDFReal_nonneg ha hb u)) hu.1.le
  have hnn_Ioi : 0 ≤ᵐ[volume.restrict (Ioi t)]
      fun w ↦ f w * betaPDFReal a b (t / w) / w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact div_nonneg (mul_nonneg (hf_nonneg _)
      (TauCeti.Probability.betaPDFReal_nonneg ha hb _)) (ht.trans hw).le
  have hmeas_Ioo : AEStronglyMeasurable
      (fun u : ℝ ↦ f (t / u) * betaPDFReal a b u / u) (volume.restrict (Ioo 0 1)) :=
    (((hf_meas.comp (measurable_const.div measurable_id)).mul
      (measurable_betaPDFReal a b)).div measurable_id).aestronglyMeasurable
  have hmeas_Ioi : AEStronglyMeasurable
      (fun w : ℝ ↦ f w * betaPDFReal a b (t / w) / w) (volume.restrict (Ioi t)) :=
    ((hf_meas.mul ((measurable_betaPDFReal a b).comp
      (measurable_const.div measurable_id))).div measurable_id).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn_Ioo hmeas_Ioo,
    integral_eq_lintegral_of_nonneg_ae hnn_Ioi hmeas_Ioi,
    setLIntegral_betaScaleProduct_Ioi_eq_Ioo ht]

/-! ### Joint and marginal pushforward laws for `U * B` and `(U * B, U)` -/

private lemma image_div_const_Ioo {u : ℝ} (hu : 0 < u) :
    (fun t : ℝ ↦ t / u) '' Ioo (0 : ℝ) u = Ioo (0 : ℝ) 1 := by
  ext v
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht0, htu⟩, rfl⟩
    exact ⟨div_pos ht0 hu, (div_lt_one hu).mpr htu⟩
  · rintro ⟨hv0, hv1⟩
    exact ⟨u * v, ⟨mul_pos hu hv0, mul_lt_of_lt_one_right hu hv1⟩,
      mul_div_cancel_left₀ v hu.ne'⟩

private def betaScaleJointPDF (f : ℝ → ℝ) (a b : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (if 0 < q.1 ∧ q.1 < q.2 then f q.2 * (1 / q.2) * betaPDFReal a b (q.1 / q.2) else 0)

private lemma measurable_betaScaleJointPDF {f : ℝ → ℝ} (hf_meas : Measurable f) (a b : ℝ) :
    Measurable (betaScaleJointPDF f a b) := by
  have hset : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} :=
    (measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  refine (Measurable.ite hset ?_ measurable_const).ennreal_ofReal
  exact ((hf_meas.comp measurable_snd).mul (measurable_const.div measurable_snd)).mul
    ((measurable_betaPDFReal a b).comp (measurable_fst.div measurable_snd))

/-- Joint pushforward law of `(u * v, u)` under the product of
`volume.withDensity (fun u ↦ ENNReal.ofReal (f u))` (supported on `[0, ∞)`) and `betaMeasure a b`:
its joint Lebesgue density on `{q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2}` is
`f q.2 * (1 / q.2) * betaPDFReal a b (q.1 / q.2)`. -/
theorem map_mul_fst_prod_betaMeasure {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_zero : ∀ u < 0, f u = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (((volume.withDensity fun u ↦ ENNReal.ofReal (f u)).prod (betaMeasure a b)).map
        (fun p : ℝ × ℝ ↦ (p.1 * p.2, p.1))) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun q : ℝ × ℝ ↦
        ENNReal.ofReal
          (if 0 < q.1 ∧ q.1 < q.2 then f q.2 * (1 / q.2) * betaPDFReal a b (q.1 / q.2)
           else 0)) := by
  let μ : Measure ℝ := volume.withDensity fun u ↦ ENNReal.ofReal (f u)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 * p.2, p.1)
  have hφ : Measurable φ := by fun_prop
  have hJ : Measurable (betaScaleJointPDF f a b) := measurable_betaScaleJointPDF hf_meas a b
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have _ : SigmaFinite μ := SigmaFinite.withDensity_of_ne_top' fun _ ↦ ENNReal.ofReal_ne_top
  change ((μ.prod (betaMeasure a b)).map φ) =
    (volume : Measure (ℝ × ℝ)).withDensity (betaScaleJointPDF f a b)
  ext S hS
  have hInd : Measurable ((φ ⁻¹' S).indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator (hφ hS)
  rw [Measure.map_apply hφ hS, ← lintegral_indicator_one (hφ hS),
    lintegral_prod _ hInd.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hf_meas.ennreal_ofReal hInd.lintegral_prod_right',
    withDensity_apply _ hS, ← lintegral_indicator hS, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hJ.indicator hS).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu_ne
  dsimp only [Pi.mul_apply]
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · rw [hf_zero u hu_neg, ENNReal.ofReal_zero, zero_mul]
    symm
    refine (lintegral_congr fun t ↦ ?_).trans lintegral_zero
    have hfalse : ¬ (0 < t ∧ t < u) := fun ⟨ht0, htu⟩ ↦ (ht0.trans htu).not_gt hu_neg
    simp [betaScaleJointPDF, hfalse]
  · exact absurd rfl hu_ne
  · have hinj : InjOn (fun t : ℝ ↦ t / u) (Ioo (0 : ℝ) u) := fun t₁ _ t₂ _ h ↦ by
      have h' := congrArg (· * u) h
      dsimp only at h'
      rwa [div_mul_cancel₀ _ hu_pos.ne', div_mul_cancel₀ _ hu_pos.ne'] at h'
    have hbeta_meas : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
    have hInd_u : Measurable fun v : ℝ ↦ (φ ⁻¹' S).indicator 1 (u, v) :=
      hInd.comp (Measurable.prodMk measurable_const measurable_id)
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo,
      lintegral_withDensity_eq_lintegral_mul _ hbeta_meas hInd_u,
      ← image_div_const_Ioo hu_pos,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun t _ ↦ ((hasDerivAt_id' t).div_const u).hasDerivWithinAt) hinj]
    have hsplit : ∫⁻ t, S.indicator (betaScaleJointPDF f a b) (t, u) =
        ∫⁻ t in Ioo 0 u, S.indicator (betaScaleJointPDF f a b) (t, u) := by
      have hcompl : ∫⁻ t in (Ioo 0 u)ᶜ, S.indicator (betaScaleJointPDF f a b) (t, u) = 0 := by
        refine (setLIntegral_congr_fun measurableSet_Ioo.compl fun t ht ↦ ?_).trans lintegral_zero
        simp only [mem_compl_iff, mem_Ioo] at ht
        simp [betaScaleJointPDF, ht]
      rw [← lintegral_add_compl (fun t ↦ S.indicator (betaScaleJointPDF f a b) (t, u))
        measurableSet_Ioo, hcompl, add_zero]
    dsimp only [Pi.mul_apply]
    have hmeas_inner : Measurable fun x : ℝ ↦
        ENNReal.ofReal |1 / u| * (betaPDF a b (x / u) * (φ ⁻¹' S).indicator 1 (u, x / u)) :=
      ((hbeta_meas.comp (measurable_id'.div_const u)).mul
        (hInd_u.comp (measurable_id'.div_const u))).const_mul _
    rw [hsplit, ← lintegral_const_mul _ hmeas_inner]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h1u : 0 ≤ 1 / u := div_nonneg zero_le_one hu_pos.le
    have hpair : φ (u, t / u) = (t, u) := by
      simp only [φ]
      ext <;> [exact mul_div_cancel₀ t hu_pos.ne'; rfl]
    by_cases hmem : (t, u) ∈ S
    · have hmem' : (u, t / u) ∈ φ ⁻¹' S := by simpa only [mem_preimage, hpair] using hmem
      rw [indicator_of_mem hmem, indicator_of_mem hmem', Pi.one_apply, mul_one,
        betaScaleJointPDF, ite_eq_left (⟨ht.1, ht.2⟩ : 0 < t ∧ t < u), betaPDF,
        abs_of_nonneg h1u, ← ENNReal.ofReal_mul h1u, ← ENNReal.ofReal_mul (hf_nonneg u)]
      congr 1
      ring
    · have hmem' : (u, t / u) ∉ φ ⁻¹' S := by simpa only [mem_preimage, hpair] using hmem
      simp [indicator_of_notMem hmem, indicator_of_notMem hmem']

/-- Joint law of `(U * B, U)` for independent random variables `U` (with Lebesgue density `f`
vanishing on `(-∞, 0)`) and `B` (with law `betaMeasure a b` for `a, b > 0`). -/
theorem IndepFun.hasLaw_mul_fst_betaMeasure_withDensity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U B : Ω → ℝ}
    {f : ℝ → ℝ} {a b : ℝ}
    (hUB : IndepFun U B P)
    (hU : HasLaw U (volume.withDensity fun u ↦ ENNReal.ofReal (f u)) P)
    (hB : HasLaw B (betaMeasure a b) P)
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_zero : ∀ u < 0, f u = 0)
    (ha : 0 < a) (hb : 0 < b) :
    HasLaw (fun ω ↦ (U ω * B ω, U ω))
      ((volume : Measure (ℝ × ℝ)).withDensity fun q : ℝ × ℝ ↦
        ENNReal.ofReal
          (if 0 < q.1 ∧ q.1 < q.2 then f q.2 * (1 / q.2) * betaPDFReal a b (q.1 / q.2)
           else 0)) P := by
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (U ω, B ω))
      ((volume.withDensity fun u ↦ ENNReal.ofReal (f u)).prod (betaMeasure a b)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hU hB).mp hUB
  exact HasLaw.fun_comp
    ⟨by fun_prop, map_mul_fst_prod_betaMeasure hf_meas hf_nonneg hf_zero ha hb⟩ hprod

private def betaScaleLIntegral (f : ℝ → ℝ) (a b t : ℝ) : ℝ≥0∞ :=
  if 0 < t then ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (f (t / v) * betaPDFReal a b v / v) else 0

private lemma measurable_betaScaleLIntegral {f : ℝ → ℝ} (hf_meas : Measurable f) (a b : ℝ) :
    Measurable (betaScaleLIntegral f a b) := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have hker : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (f (p.1 / p.2) * betaPDFReal a b p.2 / p.2) :=
    (((hf_meas.comp (measurable_fst.div measurable_snd)).mul
      ((measurable_betaPDFReal a b).comp measurable_snd)).div measurable_snd).ennreal_ofReal
  exact hker.lintegral_prod_right'

private lemma map_mul_prod_eq_withDensity_lintegral {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_zero : ∀ u < 0, f u = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (((volume.withDensity fun u ↦ ENNReal.ofReal (f u)).prod (betaMeasure a b)).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
      volume.withDensity (betaScaleLIntegral f a b) := by
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 * p.2, p.1)
  have hφ : Measurable φ := by fun_prop
  have hJ : Measurable (betaScaleJointPDF f a b) := measurable_betaScaleJointPDF hf_meas a b
  have hcomp : (fun p : ℝ × ℝ ↦ p.1 * p.2) = Prod.fst ∘ φ := rfl
  rw [hcomp, ← Measure.map_map measurable_fst hφ,
    map_mul_fst_prod_betaMeasure hf_meas hf_nonneg hf_zero ha hb]
  change ((volume : Measure (ℝ × ℝ)).withDensity (betaScaleJointPDF f a b)).map Prod.fst =
    volume.withDensity (betaScaleLIntegral f a b)
  ext T hT
  rw [Measure.map_apply measurable_fst hT, withDensity_apply _ (measurable_fst hT),
    withDensity_apply _ hT, ← lintegral_indicator (measurable_fst hT), ← lintegral_indicator hT,
    Measure.volume_eq_prod, lintegral_prod _ (hJ.indicator (measurable_fst hT)).aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  by_cases htT : t ∈ T
  · rw [indicator_of_mem htT]
    have hrow : (fun u : ℝ ↦ (Prod.fst ⁻¹' T).indicator (betaScaleJointPDF f a b) (t, u)) =
        fun u ↦ betaScaleJointPDF f a b (t, u) := by
      funext u
      exact indicator_of_mem (by simpa only [mem_preimage] using htT) (betaScaleJointPDF f a b)
    rw [hrow]
    by_cases ht : 0 < t
    · rw [betaScaleLIntegral, ite_eq_left ht,
        ← setLIntegral_betaScaleProduct_Ioi_eq_Ioo ht]
      have hcompl : ∫⁻ u in (Ioi t)ᶜ, betaScaleJointPDF f a b (t, u) = 0 := by
        refine (setLIntegral_congr_fun measurableSet_Ioi.compl fun u hu ↦ ?_).trans lintegral_zero
        simp only [mem_compl_iff, mem_Ioi] at hu
        simp [betaScaleJointPDF, hu]
      rw [← lintegral_add_compl (fun u ↦ betaScaleJointPDF f a b (t, u)) measurableSet_Ioi,
        hcompl, add_zero]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : t < u) ↦ ?_
      rw [betaScaleJointPDF, ite_eq_left (⟨ht, hu⟩ : 0 < t ∧ t < u)]
      congr 1
      ring
    · rw [betaScaleLIntegral, ite_eq_right ht]
      refine (lintegral_congr fun u ↦ ?_).trans lintegral_zero
      simp [betaScaleJointPDF, ht]
  · rw [indicator_of_notMem htT]
    refine (lintegral_congr fun u ↦ ?_).trans lintegral_zero
    exact indicator_of_notMem (by simpa only [mem_preimage] using htT) (betaScaleJointPDF f a b)

private lemma lintegral_betaScaleLIntegral_eq {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_zero : ∀ u < 0, f u = 0)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ t, betaScaleLIntegral f a b t = ∫⁻ u, ENNReal.ofReal (f u) := by
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have h := congrArg (fun ν : Measure ℝ ↦ ν univ)
    (map_mul_prod_eq_withDensity_lintegral hf_meas hf_nonneg hf_zero ha hb)
  have hmul : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_mul
  rw [Measure.map_apply hmul MeasurableSet.univ, preimage_univ, ← univ_prod_univ,
    Measure.prod_prod, measure_univ (μ := betaMeasure a b), mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  exact h.symm

private lemma betaScaleProductPDF_ae_eq_lintegral {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_zero : ∀ u < 0, f u = 0)
    (hf_int : Integrable f volume) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaScaleProductPDF f a b =ᵐ[volume] betaScaleLIntegral f a b := by
  have hfin_f : ∫⁻ u, ENNReal.ofReal (f u) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nonneg)).mp hf_int.hasFiniteIntegral
  have hfin_L : ∫⁻ t, betaScaleLIntegral f a b t < ⊤ := by
    rwa [lintegral_betaScaleLIntegral_eq hf_meas hf_nonneg hf_zero ha hb]
  filter_upwards [ae_lt_top (measurable_betaScaleLIntegral hf_meas a b) hfin_L.ne] with t ht_lt
  by_cases ht : 0 < t
  · rw [betaScaleProductPDF_def, betaScaleProductPDFReal_of_pos ht]
    rw [betaScaleLIntegral, ite_eq_left ht] at ht_lt ⊢
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun v ↦ f (t / v) * betaPDFReal a b v / v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
      exact div_nonneg (mul_nonneg (hf_nonneg _)
        (TauCeti.Probability.betaPDFReal_nonneg ha hb v)) hv.1.le
    have hmeas : AEStronglyMeasurable
        (fun v : ℝ ↦ f (t / v) * betaPDFReal a b v / v) (volume.restrict (Ioo 0 1)) :=
      (((hf_meas.comp (measurable_const.div measurable_id)).mul
        (measurable_betaPDFReal a b)).div measurable_id).aestronglyMeasurable
    have hint : IntegrableOn (fun v ↦ f (t / v) * betaPDFReal a b v / v) (Ioo 0 1) :=
      ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).mpr ht_lt⟩
    exact ofReal_integral_eq_lintegral_ofReal hint hnn
  · rw [betaScaleProductPDF_def, betaScaleProductPDFReal_of_nonpos (not_lt.mp ht),
      ENNReal.ofReal_zero, betaScaleLIntegral, ite_eq_right ht]

/-- Marginal pushforward law of `u * v` under the product of
`volume.withDensity (fun u ↦ ENNReal.ofReal (f u))` (for integrable nonnegative `f` vanishing on
`(-∞, 0)`) and `betaMeasure a b`: it equals `betaScaleProductMeasure f a b`. -/
theorem map_mul_prod_withDensity_betaMeasure {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_zero : ∀ u < 0, f u = 0)
    (hf_int : Integrable f volume) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (((volume.withDensity fun u ↦ ENNReal.ofReal (f u)).prod (betaMeasure a b)).map
        (fun p : ℝ × ℝ ↦ p.1 * p.2)) =
      betaScaleProductMeasure f a b := by
  rw [map_mul_prod_eq_withDensity_lintegral hf_meas hf_nonneg hf_zero ha hb,
    betaScaleProductMeasure_def]
  exact withDensity_congr_ae
    (betaScaleProductPDF_ae_eq_lintegral hf_meas hf_nonneg hf_zero hf_int ha hb).symm

/-- Whenever `f` is Borel measurable, nonnegative, and Lebesgue integrable on `ℝ`, and
`a, b > 0`, `betaScaleProductPDFReal f a b` is Lebesgue integrable on `ℝ`. -/
theorem integrable_betaScaleProductPDFReal {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_int : Integrable f volume)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (betaScaleProductPDFReal f a b) volume := by
  let f₀ : ℝ → ℝ := (Ici 0).indicator f
  have hf₀_meas : Measurable f₀ := hf_meas.indicator measurableSet_Ici
  have hf₀_nonneg : ∀ u, 0 ≤ f₀ u := fun u ↦ indicator_nonneg (fun x _ ↦ hf_nonneg x) u
  have hf₀_zero : ∀ u < 0, f₀ u = 0 := fun u hu ↦
    indicator_of_notMem (fun (h : 0 ≤ u) ↦ h.not_gt hu) f
  have hf₀_int : Integrable f₀ volume := hf_int.indicator measurableSet_Ici
  have heq : betaScaleProductPDFReal f a b = betaScaleProductPDFReal f₀ a b := by
    funext t
    by_cases ht : 0 < t
    · rw [betaScaleProductPDFReal_of_pos ht, betaScaleProductPDFReal_of_pos ht]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [show f₀ (t / u) = f (t / u) from
        indicator_of_mem (mem_Ici.mpr (div_pos ht hu.1).le) f]
    · rw [betaScaleProductPDFReal_of_nonpos (not_lt.mp ht),
        betaScaleProductPDFReal_of_nonpos (not_lt.mp ht)]
  rw [heq]
  refine ⟨(measurable_betaScaleProductPDFReal hf₀_meas a b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _
    (betaScaleProductPDFReal_nonneg ha hb hf₀_nonneg))]
  calc ∫⁻ t, betaScaleProductPDF f₀ a b t
      = ∫⁻ t, betaScaleLIntegral f₀ a b t :=
        lintegral_congr_ae
          (betaScaleProductPDF_ae_eq_lintegral hf₀_meas hf₀_nonneg hf₀_zero hf₀_int ha hb)
    _ = ∫⁻ u, ENNReal.ofReal (f₀ u) :=
        lintegral_betaScaleLIntegral_eq hf₀_meas hf₀_nonneg hf₀_zero ha hb
    _ < ⊤ := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf₀_nonneg)).mp hf₀_int.hasFiniteIntegral

/-- Mass-preservation identity for the multiplicative Beta-scale mixture density: for integrable
nonnegative `f` vanishing on `(-∞, 0)` and `a, b > 0`,
`∫ t, betaScaleProductPDFReal f a b t = ∫ u, f u`. -/
theorem integral_betaScaleProductPDFReal {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_zero : ∀ u < 0, f u = 0)
    (hf_int : Integrable f volume) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t, betaScaleProductPDFReal f a b t = ∫ u, f u := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (betaScaleProductPDFReal_nonneg ha hb hf_nonneg))
      (measurable_betaScaleProductPDFReal hf_meas a b).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nonneg) hf_meas.aestronglyMeasurable]
  congr 1
  calc ∫⁻ t, betaScaleProductPDF f a b t
      = ∫⁻ t, betaScaleLIntegral f a b t :=
        lintegral_congr_ae
          (betaScaleProductPDF_ae_eq_lintegral hf_meas hf_nonneg hf_zero hf_int ha hb)
    _ = ∫⁻ u, ENNReal.ofReal (f u) :=
        lintegral_betaScaleLIntegral_eq hf_meas hf_nonneg hf_zero ha hb

/-- Whenever `f` is a nonnegative probability density vanishing on `(-∞, 0)` and `a, b > 0`,
`betaScaleProductMeasure f a b` is a probability measure. -/
theorem isProbabilityMeasure_betaScaleProductMeasure {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_zero : ∀ u < 0, f u = 0)
    (hf_int : Integrable f volume) (hf_one : ∫ u, f u = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (betaScaleProductMeasure f a b) where
  measure_univ := by
    rw [betaScaleProductMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    calc ∫⁻ t, betaScaleProductPDF f a b t
        = ENNReal.ofReal (∫ t, betaScaleProductPDFReal f a b t) :=
          (ofReal_integral_eq_lintegral_ofReal
            (integrable_betaScaleProductPDFReal hf_meas hf_nonneg hf_int ha hb)
            (ae_of_all _ (betaScaleProductPDFReal_nonneg ha hb hf_nonneg))).symm
      _ = ENNReal.ofReal (∫ u, f u) := by
          rw [integral_betaScaleProductPDFReal hf_meas hf_nonneg hf_zero hf_int ha hb]
      _ = 1 := by rw [hf_one, ENNReal.ofReal_one]

/-- Marginal law of the product `U * B` for independent random variables `U` (with Lebesgue
density `f` vanishing on `(-∞, 0)`) and `B` (with law `betaMeasure a b` for `a, b > 0`). -/
theorem IndepFun.hasLaw_mul_betaMeasure_withDensity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {U B : Ω → ℝ}
    {f : ℝ → ℝ} {a b : ℝ}
    (hUB : IndepFun U B P)
    (hU : HasLaw U (volume.withDensity fun u ↦ ENNReal.ofReal (f u)) P)
    (hB : HasLaw B (betaMeasure a b) P)
    (hf_meas : Measurable f) (hf_nonneg : ∀ u, 0 ≤ f u) (hf_zero : ∀ u < 0, f u = 0)
    (ha : 0 < a) (hb : 0 < b) :
    HasLaw (fun ω ↦ U ω * B ω) (betaScaleProductMeasure f a b) P := by
  let μ : Measure ℝ := volume.withDensity fun u ↦ ENNReal.ofReal (f u)
  have _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have _ : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have _ : IsProbabilityMeasure μ := hU.isProbabilityMeasure_iff.mp inferInstance
  have hf_int : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity (ν := μ) rfl hf_meas.aemeasurable
      (ae_of_all _ hf_nonneg)
  have hprod : HasLaw (fun ω ↦ (U ω, B ω)) (μ.prod (betaMeasure a b)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hU hB).mp hUB
  exact HasLaw.fun_comp
    ⟨measurable_mul.aemeasurable,
      map_mul_prod_withDensity_betaMeasure hf_meas hf_nonneg hf_zero hf_int ha hb⟩
    hprod

/-! ### Concrete non-vacuity benchmark -/

/-- Concrete non-vacuity check: the multiplicative `Beta(1, 1)` scale mixture of the standard
`Gamma(1, 1)` density `gammaPDFReal 1 1` defines a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_betaScaleProduct_gamma_one :
    IsProbabilityMeasure (betaScaleProductMeasure (gammaPDFReal 1 1) 1 1) := by
  have h_int : Integrable (gammaPDFReal 1 1) volume :=
    TauCeti.Probability.integrable_gammaPDFReal zero_lt_one zero_lt_one
  have h_one : ∫ u, gammaPDFReal 1 1 u = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (gammaPDFReal_nonneg zero_lt_one zero_lt_one))
      (measurable_gammaPDFReal 1 1).aestronglyMeasurable]
    simpa only [gammaPDF, ENNReal.toReal_one] using
      congrArg ENNReal.toReal (lintegral_gammaPDF_eq_one zero_lt_one zero_lt_one)
  exact isProbabilityMeasure_betaScaleProductMeasure
    (measurable_gammaPDFReal 1 1)
    (gammaPDFReal_nonneg zero_lt_one zero_lt_one)
    (fun u hu ↦ by simp [gammaPDFReal, hu.not_ge])
    h_int h_one zero_lt_one zero_lt_one

end Papers.arxiv_2507_06665
