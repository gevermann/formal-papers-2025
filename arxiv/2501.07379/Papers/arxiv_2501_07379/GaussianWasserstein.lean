module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Hong Duong, Fabian Spill, Blaine van
   Rensburg, "Eco-evolutionary dynamics of a trait-structured predator-prey model",
   arXiv:2501.07379, https://arxiv.org/abs/2501.07379. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07379.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Convolution
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

/-!
# Gaussian Fixed Points, Reproduction Measure Bridge, and Gaussian Wasserstein Bounds

This module establishes the measure-theoretic bridge between the density-level sexual reproduction
operator `reproductionOp` and its measure-level counterpart `reproductionMeasure`, proves the
stationary Gaussian fixed-point property for `N(z, ε²)`, and derives Wasserstein moment,
translation, and concentration bounds for Gaussian and density-induced probability measures in
`arXiv:2501.07379` (*Eco-evolutionary dynamics of trait-structured, sexually reproducing
interacting populations with time-dependent birth and mortality rates*, by Manh Hong Duong, Fabian
Spill, and Blaine van Rensburg). All proofs hold under standard Lean axioms.

## Main results

* `isProbabilityMeasure_densityMeasure`, `densityMeasure_approxGaussianDens`,
  `offspringMeasure_eq_densityMeasure`, `densityMeasure_reproductionOp_eq`: compatibility between
  Lebesgue trait densities and probability measures under sexual reproduction.
* `reproductionMeasure_approxGaussianMeasure`, `reproductionOp_approxGaussianDens`: invariance of
  `N(z, ε²)` under `reproductionMeasure ε` and `reproductionOp ε`.
* `hasFiniteMoment_approxGaussianMeasure`, `wassersteinEDist_ne_top_of_hasFiniteMoment`,
  `wassersteinEDist_approxGaussianMeasure_eq`, `toReal_wassersteinEDist_approxGaussianMeasure_eq`,
  `wassersteinEDist_two_dirac_eq_ofReal_sqrt`, `wassersteinEDist_one_densityMeasure_dirac_le`,
  `wassersteinEDist_two_approxGaussian_dirac_eq`, `wassersteinEDist_one_approxGaussian_dirac_le`,
  `toReal_wassersteinEDist_one_densityMeasure_approxGaussian_le`: finite moments, translation
  formulas, and second-moment / triangle-inequality Wasserstein bounds.
-/

public section

namespace Papers.arxiv_2501_07379

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal MeasureTheory

/-! ### 1. Bridge Between `reproductionOp` and `reproductionMeasure`, and Gaussian Invariance -/

/-- A nonnegative integrable real density `q` with unit integral defines a probability measure. -/
theorem isProbabilityMeasure_densityMeasure {q : ℝ → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_int : Integrable q) (hq1 : ∫ x, q x = 1) :
    IsProbabilityMeasure (densityMeasure q) where
  measure_univ := by
    rw [densityMeasure_apply, withDensity_apply _ .univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (Eventually.of_forall hq_nonneg),
      hq1, ENNReal.ofReal_one]

/-- `densityMeasure` of `approxGaussianDens ε z` agrees with `approxGaussianMeasure ε z` for
`0 < ε`. -/
theorem densityMeasure_approxGaussianDens {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    densityMeasure (approxGaussianDens ε z) = approxGaussianMeasure ε z :=
  (approxGaussianMeasure_eq_densityMeasure hε.ne' z).symm

/-- For `0 < ε`, `offspringMeasure ε` is `volume.withDensity` of `offspringKernel ε`. -/
theorem offspringMeasure_eq_densityMeasure {ε : ℝ} (hε : 0 < ε) :
    offspringMeasure ε = densityMeasure (offspringKernel ε) := by
  let v : ℝ≥0 := ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩
  have hv : v ≠ 0 := by
    intro hv0
    have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal hv0
    have hpos : 0 < (v : ℝ) := div_pos (sq_pos_of_pos hε) two_pos
    linarith
  rw [offspringMeasure_apply, densityMeasure_apply]
  change gaussianReal 0 v = volume.withDensity (fun x ↦ ENNReal.ofReal (offspringKernel ε x))
  rw [gaussianReal_of_var_ne_zero 0 hv]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change gaussianPDF 0 v x = ENNReal.ofReal (offspringKernel ε x)
  rw [gaussianPDF_def, offspringKernel_eq_gaussianPDFReal hε x]

private theorem reproductionOp_nonneg_aux {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x) (x : ℝ) :
    0 ≤ reproductionOp ε q x := by
  rw [reproductionOp_apply]
  refine integral_nonneg fun y ↦ integral_nonneg fun y' ↦ ?_
  exact mul_nonneg (offspringKernel_nonneg hε _) (mul_nonneg (hq_nonneg y) (hq_nonneg y'))

private theorem offspringKernel_le_const {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    offspringKernel ε u ≤ (ε * Real.sqrt Real.pi)⁻¹ := by
  rw [offspringKernel_apply]
  have hinv : 0 ≤ (ε * Real.sqrt Real.pi)⁻¹ := by positivity
  have hexp : Real.exp (-(u ^ 2) / ε ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) (sq_nonneg ε)
  simpa using mul_le_mul_of_nonneg_left hexp hinv

private theorem edist_real_eq_ofReal_abs (x y : ℝ) :
    edist x y = ENNReal.ofReal |x - y| := by
  rw [edist_dist, Real.dist_eq]

private theorem ofReal_rpow_half_eq_sqrt {a : ℝ} (ha : 0 ≤ a) :
    ENNReal.ofReal a ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt a) := by
  rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg ha (by norm_num)]

private theorem ofReal_reproductionOp_eq_lintegral {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_int : Integrable q) (x : ℝ) :
    ENNReal.ofReal (reproductionOp ε q x) =
      ∫⁻ y, ∫⁻ y', ENNReal.ofReal (offspringKernel ε (x - (y + y') / 2) * (q y * q y')) := by
  set M := (ε * Real.sqrt Real.pi)⁻¹
  have hinner_int : ∀ y,
      Integrable (fun y' ↦ offspringKernel ε (x - (y + y') / 2) * (q y * q y')) := by
    intro y
    refine (hq_int.const_mul (M * q y)).mono' ?_ (Eventually.of_forall fun y' ↦ ?_)
    · have hk : Continuous (fun y' : ℝ ↦ offspringKernel ε (x - (y + y') / 2)) :=
        (continuous_offspringKernel ε).comp
          (continuous_const.sub ((continuous_const.add continuous_id).div_const 2))
      exact hk.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.mul hq_int.aestronglyMeasurable)
    · rw [Real.norm_of_nonneg (mul_nonneg (offspringKernel_nonneg hε _)
        (mul_nonneg (hq_nonneg y) (hq_nonneg y')))]
      have hle := mul_le_mul_of_nonneg_right (offspringKernel_le_const hε (x - (y + y') / 2))
        (mul_nonneg (hq_nonneg y) (hq_nonneg y'))
      linarith
  have houter_int :
      Integrable (fun y ↦ ∫ y', offspringKernel ε (x - (y + y') / 2) * (q y * q y')) := by
    refine (hq_int.const_mul (M * ∫ y', q y')).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
    · have hk : Continuous (fun p : ℝ × ℝ ↦ offspringKernel ε (x - (p.1 + p.2) / 2)) :=
        (continuous_offspringKernel ε).comp
          (continuous_const.sub ((continuous_fst.add continuous_snd).div_const 2))
      exact (hk.aestronglyMeasurable.mul
        ((hq_int.aestronglyMeasurable.comp_fst).mul
          (hq_int.aestronglyMeasurable.comp_snd))).integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun y' ↦
        mul_nonneg (offspringKernel_nonneg hε _) (mul_nonneg (hq_nonneg y) (hq_nonneg y')))]
      have hle : ∫ y', offspringKernel ε (x - (y + y') / 2) * (q y * q y') ≤
          ∫ y', M * q y * q y' := by
        refine integral_mono (hinner_int y) (hq_int.const_mul (M * q y)) fun y' ↦ ?_
        have h1 := mul_le_mul_of_nonneg_right (offspringKernel_le_const hε (x - (y + y') / 2))
          (mul_nonneg (hq_nonneg y) (hq_nonneg y'))
        linarith
      rw [integral_const_mul] at hle
      linarith
  rw [reproductionOp_apply, ofReal_integral_eq_lintegral_ofReal houter_int
    (Eventually.of_forall fun y ↦ integral_nonneg fun y' ↦
      mul_nonneg (offspringKernel_nonneg hε _) (mul_nonneg (hq_nonneg y) (hq_nonneg y')))]
  exact lintegral_congr fun y ↦ ofReal_integral_eq_lintegral_ofReal (hinner_int y)
    (Eventually.of_forall fun y' ↦
      mul_nonneg (offspringKernel_nonneg hε _) (mul_nonneg (hq_nonneg y) (hq_nonneg y')))

/-- Bridge between the density operator `reproductionOp` and the measure operator
`reproductionMeasure`: for `0 < ε` and any nonnegative integrable density `q`,
`densityMeasure (reproductionOp ε q) = reproductionMeasure ε (densityMeasure q)`. -/
theorem densityMeasure_reproductionOp_eq {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_int : Integrable q) :
    densityMeasure (reproductionOp ε q) = reproductionMeasure ε (densityMeasure q) := by
  have hq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (q x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hq_int.aemeasurable
  have hk_meas : Measurable (fun x ↦ ENNReal.ofReal (offspringKernel ε x)) :=
    ENNReal.measurable_ofReal.comp (continuous_offspringKernel ε).measurable
  have hq_fin : IsFiniteMeasure (densityMeasure q) := by
    rw [densityMeasure_apply]
    refine isFiniteMeasure_withDensity (ne_of_lt (hq_int.hasFiniteIntegral.trans_le' ?_))
    exact lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hmid_fin :
      IsFiniteMeasure (((densityMeasure q).prod (densityMeasure q)).map midpointMap) :=
    Measure.isFiniteMeasure_map _ midpointMap
  have hqprod_aem : AEMeasurable
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2))
      (volume.prod volume) := (hq_aem.comp_fst).mul (hq_aem.comp_snd)
  have hrop_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (reproductionOp ε q x)) volume := by
    have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
        ENNReal.ofReal (offspringKernel ε (p.1 - midpointMap p.2))) :=
      ENNReal.continuous_ofReal.comp ((continuous_offspringKernel ε).comp
        (continuous_fst.sub (continuous_midpointMap.comp continuous_snd)))
    refine (hcont.aemeasurable.mul (hqprod_aem.comp_snd)).lintegral_prod_right'.congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [ofReal_reproductionOp_eq_lintegral hε hq_nonneg hq_int x, lintegral_prod]
    · refine lintegral_congr fun y ↦ lintegral_congr fun y' ↦ ?_
      change ENNReal.ofReal (offspringKernel ε (x - midpointMap (y, y'))) *
          (ENNReal.ofReal (q y) * ENNReal.ofReal (q y')) = _
      rw [midpointMap_apply, ENNReal.ofReal_mul (offspringKernel_nonneg hε _),
        ENNReal.ofReal_mul (hq_nonneg y)]
    · have hk2 : Continuous (fun z : ℝ × ℝ ↦
          ENNReal.ofReal (offspringKernel ε (x - midpointMap z))) :=
        ENNReal.continuous_ofReal.comp ((continuous_offspringKernel ε).comp
          (continuous_const.sub continuous_midpointMap))
      exact hk2.aemeasurable.mul hqprod_aem
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [densityMeasure_apply, lintegral_withDensity_eq_lintegral_mul₀ hrop_aem hf.aemeasurable,
    reproductionMeasure_apply, offspringMeasure_eq_densityMeasure hε, densityMeasure_apply,
    Measure.lintegral_conv hf]
  have h1 :
      ∫⁻ x, ((fun x ↦ ENNReal.ofReal (reproductionOp ε q x)) * f) x =
        ∫⁻ z : ℝ × ℝ,
          (∫⁻ x, ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) * f x) *
            (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) ∂(volume.prod volume) := by
    have hstep1 :
        ∀ x, ((fun x ↦ ENNReal.ofReal (reproductionOp ε q x)) * f) x =
          ∫⁻ z : ℝ × ℝ,
            f x * (ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) *
              (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2))) ∂(volume.prod volume) := by
      intro x
      have hinner_aem : AEMeasurable (fun z : ℝ × ℝ ↦
          ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) *
            (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2))) (volume.prod volume) := by
        have hk2 : Continuous (fun z : ℝ × ℝ ↦
            ENNReal.ofReal (offspringKernel ε (x - midpointMap z))) :=
          ENNReal.continuous_ofReal.comp ((continuous_offspringKernel ε).comp
            (continuous_const.sub continuous_midpointMap))
        exact hk2.aemeasurable.mul hqprod_aem
      have hprod_eq :
          ENNReal.ofReal (reproductionOp ε q x) =
            ∫⁻ z : ℝ × ℝ,
              ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) *
                (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) ∂(volume.prod volume) := by
        rw [ofReal_reproductionOp_eq_lintegral hε hq_nonneg hq_int x, lintegral_prod _ hinner_aem]
        refine lintegral_congr fun y ↦ lintegral_congr fun y' ↦ ?_
        rw [midpointMap_apply, ENNReal.ofReal_mul (offspringKernel_nonneg hε _),
          ENNReal.ofReal_mul (hq_nonneg y)]
      rw [Pi.mul_apply, mul_comm, hprod_eq, ← lintegral_const_mul'' (f x) hinner_aem]
    simp_rw [hstep1]
    have hswap_aem : AEMeasurable
        (Function.uncurry fun (x : ℝ) (z : ℝ × ℝ) ↦
          f x * (ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) *
            (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2))))
        (volume.prod (volume.prod volume)) := by
      have hk3 : Continuous (fun p : ℝ × ℝ × ℝ ↦
          ENNReal.ofReal (offspringKernel ε (p.1 - midpointMap p.2))) :=
        ENNReal.continuous_ofReal.comp ((continuous_offspringKernel ε).comp
          (continuous_fst.sub (continuous_midpointMap.comp continuous_snd)))
      exact (hf.aemeasurable.comp_fst).mul (hk3.aemeasurable.mul (hqprod_aem.comp_snd))
    rw [lintegral_lintegral_swap hswap_aem]
    refine lintegral_congr fun z ↦ ?_
    have hfx_aem : AEMeasurable
        (fun x : ℝ ↦ ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) * f x) volume :=
      (hk_meas.comp (measurable_id.sub measurable_const)).aemeasurable.mul hf.aemeasurable
    calc
      ∫⁻ x, f x * (ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) *
          (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)))
          = ∫⁻ x, (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) *
              (ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) * f x) :=
        lintegral_congr fun x ↦ by ring
      _ = (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) *
            ∫⁻ x, ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) * f x :=
        lintegral_const_mul'' _ hfx_aem
      _ = (∫⁻ x, ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) * f x) *
            (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) := mul_comm _ _
  rw [h1]
  have hprod_dens :
      (densityMeasure q).prod (densityMeasure q) =
        (volume.prod volume).withDensity (fun z : ℝ × ℝ ↦
          ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) := by
    rw [densityMeasure_apply, prod_withDensity₀ hq_aem hq_aem]
  have hinner : ∀ u,
      ∫⁻ v, f (u + v) ∂((densityMeasure q).prod (densityMeasure q)).map midpointMap =
        ∫⁻ z : ℝ × ℝ, f (u + midpointMap z) *
          (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) ∂(volume.prod volume) := by
    intro u
    have hfu : Measurable (fun v : ℝ ↦ f (u + v)) := hf.comp (measurable_const.add measurable_id)
    have hfu_mid : AEMeasurable (fun z : ℝ × ℝ ↦ f (u + midpointMap z)) (volume.prod volume) :=
      (hfu.comp measurable_midpointMap).aemeasurable
    rw [lintegral_map hfu measurable_midpointMap, hprod_dens,
      lintegral_withDensity_eq_lintegral_mul₀ hqprod_aem hfu_mid]
    exact lintegral_congr fun z ↦ mul_comm _ _
  simp_rw [hinner]
  have hf2 : Measurable (fun p : ℝ × ℝ × ℝ ↦ f (p.1 + midpointMap p.2)) :=
    hf.comp (measurable_fst.add (measurable_midpointMap.comp measurable_snd))
  have hg_aem : AEMeasurable
      (fun u : ℝ ↦ ∫⁻ z : ℝ × ℝ, f (u + midpointMap z) *
        (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) ∂(volume.prod volume)) volume :=
    (hf2.aemeasurable.mul (hqprod_aem.comp_snd)).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul₀ hk_meas.aemeasurable hg_aem]
  have hmul_in :
      ∀ u, ((fun x ↦ ENNReal.ofReal (offspringKernel ε x)) * fun u ↦
          ∫⁻ z : ℝ × ℝ, f (u + midpointMap z) *
            (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) ∂(volume.prod volume)) u =
        ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (offspringKernel ε u) * (f (u + midpointMap z) *
          (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2))) ∂(volume.prod volume) := by
    intro u
    have hu_aem : AEMeasurable (fun z : ℝ × ℝ ↦ f (u + midpointMap z) *
        (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2))) (volume.prod volume) :=
      (hf.comp (measurable_const.add measurable_midpointMap)).aemeasurable.mul hqprod_aem
    exact (lintegral_const_mul'' _ hu_aem).symm
  simp_rw [hmul_in]
  have hswap2 : AEMeasurable
      (Function.uncurry fun (u : ℝ) (z : ℝ × ℝ) ↦
        ENNReal.ofReal (offspringKernel ε u) * (f (u + midpointMap z) *
          (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2))))
      (volume.prod (volume.prod volume)) :=
    (hk_meas.aemeasurable.comp_fst).mul (hf2.aemeasurable.mul (hqprod_aem.comp_snd))
  rw [lintegral_lintegral_swap hswap2]
  refine lintegral_congr fun z ↦ ?_
  have huf : AEMeasurable
      (fun u : ℝ ↦ ENNReal.ofReal (offspringKernel ε u) * f (u + midpointMap z)) volume :=
    hk_meas.aemeasurable.mul (hf.comp (measurable_id.add measurable_const)).aemeasurable
  have hpull :
      ∫⁻ u, ENNReal.ofReal (offspringKernel ε u) *
          (f (u + midpointMap z) * (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2))) =
        (∫⁻ u, ENNReal.ofReal (offspringKernel ε u) * f (u + midpointMap z)) *
          (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) := by
    calc
      ∫⁻ u, ENNReal.ofReal (offspringKernel ε u) *
          (f (u + midpointMap z) * (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)))
          = ∫⁻ u, (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) *
              (ENNReal.ofReal (offspringKernel ε u) * f (u + midpointMap z)) :=
        lintegral_congr fun u ↦ by ring
      _ = (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) *
            ∫⁻ u, ENNReal.ofReal (offspringKernel ε u) * f (u + midpointMap z) :=
        lintegral_const_mul'' _ huf
      _ = (∫⁻ u, ENNReal.ofReal (offspringKernel ε u) * f (u + midpointMap z)) *
            (ENNReal.ofReal (q z.1) * ENNReal.ofReal (q z.2)) := mul_comm _ _
  rw [hpull]
  congr 1
  have hshift := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x ↦ ENNReal.ofReal (offspringKernel ε (x - midpointMap z)) * f x) (midpointMap z)
  have hsimp :
      (fun x : ℝ ↦ ENNReal.ofReal (offspringKernel ε (x + midpointMap z - midpointMap z)) *
        f (x + midpointMap z)) =
        fun u : ℝ ↦ ENNReal.ofReal (offspringKernel ε u) * f (u + midpointMap z) := by
    ext u
    rw [add_sub_cancel_right]
  rw [hsimp] at hshift
  exact hshift.symm

/-- **Stationary Gaussian fixed point of the measure-level reproduction operator**:
for every `ε, z : ℝ`, `N(z, ε²)` is invariant under `reproductionMeasure ε`. -/
theorem reproductionMeasure_approxGaussianMeasure (ε z : ℝ) :
    reproductionMeasure ε (approxGaussianMeasure ε z) = approxGaussianMeasure ε z := by
  rw [reproductionMeasure_apply, offspringMeasure_apply, approxGaussianMeasure_apply]
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  let vHalf : ℝ≥0 := ⟨ε ^ 2 / 2, div_nonneg (sq_nonneg ε) zero_le_two⟩
  change gaussianReal 0 vHalf ∗ ((gaussianReal z v).prod (gaussianReal z v)).map midpointMap =
    gaussianReal z v
  have hmid_eq :
      midpointMap =
        (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
          Prod.map (fun x : ℝ ↦ x / 2) (fun y : ℝ ↦ y / 2) := by
    ext p
    simp [midpointMap_apply, add_div]
  have hdiv_meas : Measurable (fun x : ℝ ↦ x / (2 : ℝ)) := measurable_id.div_const 2
  have hmap_mid :
      ((gaussianReal z v).prod (gaussianReal z v)).map midpointMap =
        ((gaussianReal z v).map (· / 2)) ∗ ((gaussianReal z v).map (· / 2)) := by
    rw [hmid_eq, ← Measure.map_map measurable_add (hdiv_meas.prodMap hdiv_meas),
      ← Measure.map_prod_map _ _ hdiv_meas hdiv_meas]
    rfl
  rw [hmap_mid, gaussianReal_map_div_const, gaussianReal_conv_gaussianReal,
    gaussianReal_conv_gaussianReal]
  congr 1
  · ring
  · apply NNReal.eq
    change ε ^ 2 / 2 + (ε ^ 2 / 2 ^ 2 + ε ^ 2 / 2 ^ 2) = ε ^ 2
    ring

private theorem continuous_reproductionOp_aux {ε : ℝ} (hε : 0 < ε) {q : ℝ → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_int : Integrable q) :
    Continuous (reproductionOp ε q) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set M := (ε * Real.sqrt Real.pi)⁻¹
  have hq_prod : Integrable (fun p : ℝ × ℝ ↦ q p.1 * q p.2) (volume.prod volume) :=
    hq_int.mul_prod hq_int
  have hrep_eq :
      reproductionOp ε q = fun x ↦
        ∫ p : ℝ × ℝ, offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)
          ∂(volume.prod volume) := by
    ext x
    rw [reproductionOp_apply]
    have hint_p : Integrable
        (fun p : ℝ × ℝ ↦ offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2))
        (volume.prod volume) := by
      refine (hq_prod.const_mul M).mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · have hk : Continuous (fun p : ℝ × ℝ ↦ offspringKernel ε (x - (p.1 + p.2) / 2)) :=
          (continuous_offspringKernel ε).comp
            (continuous_const.sub ((continuous_fst.add continuous_snd).div_const 2))
        exact hk.aestronglyMeasurable.mul hq_prod.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (offspringKernel_nonneg hε _)
          (mul_nonneg (hq_nonneg p.1) (hq_nonneg p.2)))]
        exact mul_le_mul_of_nonneg_right (offspringKernel_le_const hε _)
          (mul_nonneg (hq_nonneg p.1) (hq_nonneg p.2))
    exact (integral_prod _ hint_p).symm
  rw [hrep_eq]
  refine continuousAt_of_dominated (bound := fun p : ℝ × ℝ ↦ M * (q p.1 * q p.2)) ?_ ?_
    (hq_prod.const_mul M) ?_
  · refine Eventually.of_forall fun x ↦ ?_
    have hk : Continuous (fun p : ℝ × ℝ ↦ offspringKernel ε (x - (p.1 + p.2) / 2)) :=
      (continuous_offspringKernel ε).comp
        (continuous_const.sub ((continuous_fst.add continuous_snd).div_const 2))
    exact hk.aestronglyMeasurable.mul hq_prod.aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (offspringKernel_nonneg hε _)
      (mul_nonneg (hq_nonneg p.1) (hq_nonneg p.2)))]
    exact mul_le_mul_of_nonneg_right (offspringKernel_le_const hε _)
      (mul_nonneg (hq_nonneg p.1) (hq_nonneg p.2))
  · refine Eventually.of_forall fun p ↦ ?_
    have hcont_x : Continuous (fun x : ℝ ↦
        offspringKernel ε (x - (p.1 + p.2) / 2) * (q p.1 * q p.2)) :=
      ((continuous_offspringKernel ε).comp
        (continuous_id.sub continuous_const)).mul continuous_const
    exact hcont_x.continuousAt

/-- **Pointwise Gaussian fixed point of the density operator `reproductionOp`**:
for `0 < ε` and all `z, x : ℝ`,
`reproductionOp ε (approxGaussianDens ε z) x = approxGaussianDens ε z x`. -/
theorem reproductionOp_approxGaussianDens {ε : ℝ} (hε : 0 < ε) (z x : ℝ) :
    reproductionOp ε (approxGaussianDens ε z) x = approxGaussianDens ε z x := by
  have hmeas : densityMeasure (reproductionOp ε (approxGaussianDens ε z)) =
      densityMeasure (approxGaussianDens ε z) := by
    rw [densityMeasure_reproductionOp_eq hε (approxGaussianDens_nonneg ε z)
      (integrable_approxGaussianDens ε z),
      densityMeasure_approxGaussianDens hε z,
      reproductionMeasure_approxGaussianMeasure ε z,
      approxGaussianMeasure_eq_densityMeasure hε.ne' z]
  have hcont_l : Continuous (reproductionOp ε (approxGaussianDens ε z)) :=
    continuous_reproductionOp_aux hε (approxGaussianDens_nonneg ε z)
      (integrable_approxGaussianDens ε z)
  have hcont_r : Continuous (approxGaussianDens ε z) := by
    have hfun : approxGaussianDens ε z =
        fun u ↦ (Real.sqrt (2 * Real.pi * ε ^ 2))⁻¹ * Real.exp (-(u - z) ^ 2 / (2 * ε ^ 2)) := by
      ext u
      exact approxGaussianDens_eq ε z u
    rw [hfun]
    fun_prop
  have hae : (fun u ↦ ENNReal.ofReal (reproductionOp ε (approxGaussianDens ε z) u)) =ᵐ[volume]
      (fun u ↦ ENNReal.ofReal (approxGaussianDens ε z u)) := by
    have hml :
        Measurable (fun u ↦ ENNReal.ofReal (reproductionOp ε (approxGaussianDens ε z) u)) :=
      ENNReal.measurable_ofReal.comp hcont_l.measurable
    have hmr : Measurable (fun u ↦ ENNReal.ofReal (approxGaussianDens ε z u)) :=
      ENNReal.measurable_ofReal.comp hcont_r.measurable
    have h1 := Measure.rnDeriv_withDensity volume hml
    have h2 := Measure.rnDeriv_withDensity volume hmr
    rw [densityMeasure_apply, densityMeasure_apply] at hmeas
    rw [hmeas] at h1
    exact h1.symm.trans h2
  have hae_real : reproductionOp ε (approxGaussianDens ε z) =ᵐ[volume]
      approxGaussianDens ε z := by
    filter_upwards [hae] with u hu
    exact (ENNReal.ofReal_eq_ofReal_iff
      (reproductionOp_nonneg_aux hε (approxGaussianDens_nonneg ε z) u)
      (approxGaussianDens_nonneg ε z u)).mp hu
  exact congrFun (Measure.eq_of_ae_eq hae_real hcont_l hcont_r) x

/-! ### 2. Wasserstein Distances of Gaussians, Translations, and Moment Bounds -/

/-- Every Gaussian measure `approxGaussianMeasure ε z` has finite `p`-th moment for `p ≠ ∞`. -/
theorem hasFiniteMoment_approxGaussianMeasure {p : ℝ≥0∞} (hp : p ≠ ∞) (ε z : ℝ) :
    TauCeti.HasFiniteMoment p (approxGaussianMeasure ε z) := by
  rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
    (measurable_edist_right.aestronglyMeasurable), approxGaussianMeasure_apply]
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  change MemLp (fun y : ℝ ↦ edist (0 : ℝ) y) p (gaussianReal z v)
  refine (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
    aestronglyMeasurable_id (Eventually.of_forall fun y ↦ ?_)).mpr (memLp_id_gaussianReal' p hp)
  simp [eDist_eq_eNorm_sub]

/-- Any two probability measures with finite `p`-th moment on `ℝ` have finite `W_p` distance. -/
theorem wassersteinEDist_ne_top_of_hasFiniteMoment {p : ℝ≥0∞} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment p μ) (hν : TauCeti.HasFiniteMoment p ν) :
    TauCeti.wassersteinEDist p μ ν ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    measurable_edist hμ).mp hν

/-- Translation formula for equal-variance Gaussians:
`W_p(N(z₁, ε²), N(z₂, ε²)) = ENNReal.ofReal |z₁ - z₂|` for all `1 ≤ p`. -/
theorem wassersteinEDist_approxGaussianMeasure_eq {p : ℝ≥0∞} (hp : 1 ≤ p)
    (ε z₁ z₂ : ℝ) :
    TauCeti.wassersteinEDist p (approxGaussianMeasure ε z₁) (approxGaussianMeasure ε z₂) =
      ENNReal.ofReal |z₁ - z₂| := by
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  have hshift :
      approxGaussianMeasure ε z₂ = (approxGaussianMeasure ε z₁).map (· + (z₂ - z₁)) := by
    rw [approxGaussianMeasure_apply, approxGaussianMeasure_apply]
    change gaussianReal z₂ v = (gaussianReal z₁ v).map (· + (z₂ - z₁))
    rw [gaussianReal_map_add_const]
    congr 1
    ring
  rw [hshift, TauCeti.wassersteinEDist_map_add_right_eq_enorm measurable_edist hp,
    Real.eNorm_eq_ofReal_abs, abs_sub_comm]

/-- Real-valued translation formula for equal-variance Gaussians:
`(W_p(N(z₁, ε²), N(z₂, ε²))).toReal = |z₁ - z₂|` for all `1 ≤ p`. -/
theorem toReal_wassersteinEDist_approxGaussianMeasure_eq {p : ℝ≥0∞} (hp : 1 ≤ p)
    (ε z₁ z₂ : ℝ) :
    (TauCeti.wassersteinEDist p (approxGaussianMeasure ε z₁)
      (approxGaussianMeasure ε z₂)).toReal = |z₁ - z₂| := by
  rw [wassersteinEDist_approxGaussianMeasure_eq hp, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- For a probability measure `μ` on `ℝ` with finite second moment around `m`,
`W₂(μ, δ_m) = ENNReal.ofReal √(∫ x, (x - m)^2 ∂μ)`. -/
theorem wassersteinEDist_two_dirac_eq_ofReal_sqrt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m : ℝ} (hsq : Integrable (fun x : ℝ ↦ (x - m) ^ 2) μ) :
    TauCeti.wassersteinEDist 2 μ (Measure.dirac m) =
      ENNReal.ofReal (Real.sqrt (∫ x, (x - m) ^ 2 ∂μ)) := by
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 2 μ m,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      measurable_edist_left.aestronglyMeasurable]
  have hlint :
      ∫⁻ x, ‖edist x m‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ =
        ENNReal.ofReal (∫ x, (x - m) ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq (Eventually.of_forall fun x ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [eNorm_eq_self, ENNReal.toReal_ofNat, edist_real_eq_ofReal_abs, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlint, ENNReal.toReal_ofNat]
  exact ofReal_rpow_half_eq_sqrt (integral_nonneg fun x ↦ sq_nonneg _)

/-- `W₁(densityMeasure q, δ_{M₁}) ≤ ENNReal.ofReal √M₂` from the second central moment `M₂`. -/
theorem wassersteinEDist_one_densityMeasure_dirac_le {q : ℝ → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_int : Integrable q) (hq1 : ∫ x, q x = 1)
    {M₁ : ℝ} (hsq : Integrable (fun x : ℝ ↦ (x - M₁) ^ 2 * q x)) :
    TauCeti.wassersteinEDist 1 (densityMeasure q) (Measure.dirac M₁) ≤
      ENNReal.ofReal (Real.sqrt (∫ x, (x - M₁) ^ 2 * q x)) := by
  have : IsProbabilityMeasure (densityMeasure q) :=
    isProbabilityMeasure_densityMeasure hq_nonneg hq_int hq1
  have hq_aem : AEMeasurable (fun x ↦ ENNReal.ofReal (q x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hq_int.aemeasurable
  have hsq_μ : Integrable (fun x : ℝ ↦ (x - M₁) ^ 2) (densityMeasure q) := by
    rw [densityMeasure_apply]
    refine (integrable_withDensity_iff_integrable_smul₀' hq_aem
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr ?_
    refine hsq.congr (Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hq_nonneg x), smul_eq_mul, mul_comm]
  have hcalc : ∫ x, (x - M₁) ^ 2 ∂(densityMeasure q) = ∫ x, (x - M₁) ^ 2 * q x := by
    rw [densityMeasure_apply, integral_withDensity_eq_integral_toReal_smul₀ hq_aem
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [ENNReal.toReal_ofReal (hq_nonneg x), smul_eq_mul, mul_comm]
  calc
    TauCeti.wassersteinEDist 1 (densityMeasure q) (Measure.dirac M₁)
        ≤ TauCeti.wassersteinEDist 2 (densityMeasure q) (Measure.dirac M₁) :=
      TauCeti.wassersteinEDist_mono_exponent (by norm_num) _ _
    _ = ENNReal.ofReal (Real.sqrt (∫ x, (x - M₁) ^ 2 ∂(densityMeasure q))) :=
      wassersteinEDist_two_dirac_eq_ofReal_sqrt hsq_μ
    _ = ENNReal.ofReal (Real.sqrt (∫ x, (x - M₁) ^ 2 * q x)) := by rw [hcalc]

/-- `W₂(N(z, ε²), δ_z) = ENNReal.ofReal |ε|`. -/
theorem wassersteinEDist_two_approxGaussian_dirac_eq (ε z : ℝ) :
    TauCeti.wassersteinEDist 2 (approxGaussianMeasure ε z) (Measure.dirac z) =
      ENNReal.ofReal |ε| := by
  let v : ℝ≥0 := ⟨ε ^ 2, sq_nonneg ε⟩
  have hid : MemLp id 2 (approxGaussianMeasure ε z) := by
    rw [approxGaussianMeasure_apply]
    exact memLp_id_gaussianReal' 2 (by norm_num)
  have hsq : Integrable (fun x : ℝ ↦ (x - z) ^ 2) (approxGaussianMeasure ε z) := by
    simpa [Real.norm_eq_abs, sq_abs] using (hid.sub (memLp_const z)).integrable_sq
  have hvar : ∫ x, (x - z) ^ 2 ∂(approxGaussianMeasure ε z) = ε ^ 2 := by
    have hv := variance_fun_id_gaussianReal (μ := z) (v := v)
    rw [variance_eq_integral (X := fun x : ℝ ↦ x) aemeasurable_id',
      integral_id_gaussianReal] at hv
    rw [approxGaussianMeasure_apply]
    exact hv
  rw [wassersteinEDist_two_dirac_eq_ofReal_sqrt hsq, hvar, Real.sqrt_sq_eq_abs]

/-- `W₁(N(z, ε²), δ_z) ≤ ENNReal.ofReal |ε|`. -/
theorem wassersteinEDist_one_approxGaussian_dirac_le (ε z : ℝ) :
    TauCeti.wassersteinEDist 1 (approxGaussianMeasure ε z) (Measure.dirac z) ≤
      ENNReal.ofReal |ε| :=
  (TauCeti.wassersteinEDist_mono_exponent (by norm_num) _ _).trans_eq
    (wassersteinEDist_two_approxGaussian_dirac_eq ε z)

/-- Triangle-inequality `W₁` bound between a probability density `q` (with second central moment
around `M₁`) and `approxGaussianMeasure ε z`. -/
theorem toReal_wassersteinEDist_one_densityMeasure_approxGaussian_le {q : ℝ → ℝ}
    (hq_nonneg : ∀ x, 0 ≤ q x) (hq_int : Integrable q) (hq1 : ∫ x, q x = 1)
    {M₁ : ℝ} (hsq : Integrable (fun x : ℝ ↦ (x - M₁) ^ 2 * q x)) (ε z : ℝ) :
    (TauCeti.wassersteinEDist 1 (densityMeasure q) (approxGaussianMeasure ε z)).toReal ≤
      Real.sqrt (∫ x, (x - M₁) ^ 2 * q x) + |M₁ - z| + |ε| := by
  have : IsProbabilityMeasure (densityMeasure q) :=
    isProbabilityMeasure_densityMeasure hq_nonneg hq_int hq1
  have h1 := wassersteinEDist_one_densityMeasure_dirac_le hq_nonneg hq_int hq1 hsq
  have h2 : TauCeti.wassersteinEDist 1 (Measure.dirac M₁) (Measure.dirac z) =
      ENNReal.ofReal |M₁ - z| := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_real_eq_ofReal_abs]
  have h3 : TauCeti.wassersteinEDist 1 (Measure.dirac z) (approxGaussianMeasure ε z) ≤
      ENNReal.ofReal |ε| := by
    rw [TauCeti.wassersteinEDist_comm measurable_edist]
    exact wassersteinEDist_one_approxGaussian_dirac_le ε z
  have htri :
      TauCeti.wassersteinEDist 1 (densityMeasure q) (approxGaussianMeasure ε z) ≤
        ENNReal.ofReal (Real.sqrt (∫ x, (x - M₁) ^ 2 * q x) + |M₁ - z| + |ε|) := by
    rw [ENNReal.ofReal_add (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (abs_nonneg _),
      ENNReal.ofReal_add (Real.sqrt_nonneg _) (abs_nonneg _)]
    calc
      TauCeti.wassersteinEDist 1 (densityMeasure q) (approxGaussianMeasure ε z)
          ≤ TauCeti.wassersteinEDist 1 (densityMeasure q) (Measure.dirac M₁) +
              TauCeti.wassersteinEDist 1 (Measure.dirac M₁) (approxGaussianMeasure ε z) :=
        TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _
      _ ≤ TauCeti.wassersteinEDist 1 (densityMeasure q) (Measure.dirac M₁) +
            (TauCeti.wassersteinEDist 1 (Measure.dirac M₁) (Measure.dirac z) +
              TauCeti.wassersteinEDist 1 (Measure.dirac z) (approxGaussianMeasure ε z)) :=
        add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _)
      _ ≤ ENNReal.ofReal (Real.sqrt (∫ x, (x - M₁) ^ 2 * q x)) +
            (ENNReal.ofReal |M₁ - z| + ENNReal.ofReal |ε|) :=
        add_le_add h1 (add_le_add h2.le h3)
      _ = ENNReal.ofReal (Real.sqrt (∫ x, (x - M₁) ^ 2 * q x)) + ENNReal.ofReal |M₁ - z| +
            ENNReal.ofReal |ε| := by rw [add_assoc]
  calc
    (TauCeti.wassersteinEDist 1 (densityMeasure q) (approxGaussianMeasure ε z)).toReal
        ≤ (ENNReal.ofReal (Real.sqrt (∫ x, (x - M₁) ^ 2 * q x) + |M₁ - z| + |ε|)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top htri
    _ = Real.sqrt (∫ x, (x - M₁) ^ 2 * q x) + |M₁ - z| + |ε| :=
      ENNReal.toReal_ofReal (by positivity)

end Papers.arxiv_2501_07379
