module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.Renewal.Equilibrium

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Size-Biased Cycle Law and Renewal Age–Residual Distribution

General renewal and size-biased cycle identities supporting the globally gated polling analysis
(`arXiv:2503.04448`, Section 3). Given any cycle-length law $\mu$ on $\mathbb{R}_{\ge 0}$, this
module defines the size-biased cycle law $C^*$ via `MeasureTheory.Measure.weighted` and the joint
age and residual cycle-time law $(C_P, C_R) = (U C^*, (1 - U) C^*)$ with
$U \sim \mathrm{Unif}[0, 1]$, proves the joint Laplace–Stieltjes transform identity, relates the
size-biased transform to $-\phi_C'(\omega)/\mathbb{E}[C]$, identifies the marginals with the
canonical `equilibriumExcessLaw`, and computes the first moments of $C^*$, $C_P$, and $C_R$.

## Main declarations

* `Papers.«arxiv-2503.04448».sizeBiasedLaw`: size-biased cycle law $C^*$.
* `Papers.«arxiv-2503.04448».hasDerivWithinAt_laplaceTransform_Ici`,
  `Papers.«arxiv-2503.04448».hasDerivAt_laplaceTransform_Ioi`: differentiation of the
  Laplace–Stieltjes transform under a first-moment bound.
* `Papers.«arxiv-2503.04448».laplaceTransform_sizeBiasedLaw`,
  `Papers.«arxiv-2503.04448».laplaceTransform_sizeBiasedLaw_eq_neg_derivWithin`,
  `Papers.«arxiv-2503.04448».laplaceTransform_sizeBiasedLaw_eq_neg_deriv`: transform and
  derivative identities for $C^*$.
* `Papers.«arxiv-2503.04448».jointAgeResidualLaw`: joint law of $(C_P, C_R)$.
* `Papers.«arxiv-2503.04448».jointAgeResidualLaw_map_add`,
  `Papers.«arxiv-2503.04448».jointAgeResidualLaw_map_swap`,
  `Papers.«arxiv-2503.04448».jointAgeResidualLaw_map_snd_coe`,
  `Papers.«arxiv-2503.04448».jointAgeResidualLaw_map_fst_coe`: sum, symmetry, and equilibrium
  excess-life marginal identities.
* `Papers.«arxiv-2503.04448».integral_exp_neg_jointAgeResidualLaw`,
  `Papers.«arxiv-2503.04448».integral_exp_neg_residual_sub_total_jointAgeResidualLaw`,
  `Papers.«arxiv-2503.04448».integral_exp_neg_diag_jointAgeResidualLaw`: joint and diagonal
  Laplace–Stieltjes transform formulas.
* `Papers.«arxiv-2503.04448».integral_coe_sizeBiasedLaw`,
  `Papers.«arxiv-2503.04448».integral_fst_coe_jointAgeResidualLaw`,
  `Papers.«arxiv-2503.04448».integral_snd_coe_jointAgeResidualLaw`: first moments of $C^*$,
  $C_P$, and $C_R$.

## Source correspondence

* Section 3 (`main.tex`, lines 134–146): joint age–residual
  cycle transform `\eqref{ref3}`, size-biased cycle transform $-\phi_C'(\omega)/\mathbb{E}[C]$,
  and moments $\mathbb{E}[C^*] = \mathbb{E}[C^2]/\mathbb{E}[C]$,
  $\mathbb{E}[C_P] = \mathbb{E}[C_R] = \mathbb{E}[C^2]/(2\mathbb{E}[C])$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

/-! ### Size-Biased Cycle Law $C^*$ -/

/-- Size-biased renewal or cycle-length law $C^*$ associated to a measure $\mu$ on
$\mathbb{R}_{\ge 0}$, defined by weighting $\mu$ by the coordinate $x \mapsto x$. -/
def sizeBiasedLaw (μ : Measure ℝ≥0) : Measure ℝ≥0 :=
  μ.weighted (fun x : ℝ≥0 ↦ x)

/-- Definitional formula for `sizeBiasedLaw`. -/
theorem sizeBiasedLaw_def (μ : Measure ℝ≥0) :
    sizeBiasedLaw μ = μ.weighted (fun x : ℝ≥0 ↦ x) := (rfl)

/-- Real value of the extended first moment $\int x\,\mathrm{d}\mu$ agrees with the Bochner
first moment for every measure $\mu$ on $\mathbb{R}_{\ge 0}$ (both are `0` when non-integrable). -/
theorem toReal_lintegral_coe (μ : Measure ℝ≥0) :
    (∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ).toReal = ∫ x : ℝ≥0, (x : ℝ) ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ x.coe_nonneg)
    measurable_coe_nnreal_real.aestronglyMeasurable]
  simp only [ENNReal.ofReal_coe_nnreal]

/-- A strictly positive Bochner first moment forces a strictly positive extended first moment. -/
theorem lintegral_coe_pos_of_integral_pos {μ : Measure ℝ≥0}
    (hpos : 0 < ∫ x : ℝ≥0, (x : ℝ) ∂μ) :
    0 < ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ := by
  rw [← toReal_lintegral_coe] at hpos
  exact (ENNReal.toReal_pos_iff.mp hpos).1

/-- Integrability of `(x : ℝ)` implies finiteness of the extended first moment. -/
theorem lintegral_coe_ne_top_of_integrable {μ : Measure ℝ≥0}
    (hint : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) μ) :
    ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ ≠ ∞ := by
  have hfin : (∫⁻ x : ℝ≥0, ‖(x : ℝ)‖ₑ ∂μ) < ∞ := hint.hasFiniteIntegral
  have heq : (∫⁻ x : ℝ≥0, ‖(x : ℝ)‖ₑ ∂μ) = ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg x.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact heq ▸ hfin.ne

private lemma isFiniteMeasure_sizeBiasedLaw (μ : Measure ℝ≥0) :
    IsFiniteMeasure (sizeBiasedLaw μ) := by
  by_cases hz : ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ = 0
  · rw [sizeBiasedLaw_def, Measure.weighted_eq_zero_of_lintegral_eq_zero hz]; infer_instance
  by_cases ht : ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ = ∞
  · rw [sizeBiasedLaw_def, Measure.weighted_eq_zero_of_lintegral_eq_top ht]; infer_instance
  have _ : IsProbabilityMeasure (sizeBiasedLaw μ) := by
    rw [sizeBiasedLaw_def]
    exact Measure.isProbabilityMeasure_weighted (pos_iff_ne_zero.mpr hz) ht
  infer_instance

/-- When $\mu$ has finite positive mean, `sizeBiasedLaw μ` is a probability measure. -/
theorem isProbabilityMeasure_sizeBiasedLaw {μ : Measure ℝ≥0}
    (hint : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) μ)
    (hpos : 0 < ∫ x : ℝ≥0, (x : ℝ) ∂μ) :
    IsProbabilityMeasure (sizeBiasedLaw μ) :=
  Measure.isProbabilityMeasure_weighted
    (lintegral_coe_pos_of_integral_pos hpos)
    (lintegral_coe_ne_top_of_integrable hint)

/-- The size-biased law assigns zero mass to `{0}`. -/
@[simp]
theorem sizeBiasedLaw_singleton_zero (μ : Measure ℝ≥0) :
    sizeBiasedLaw μ {0} = 0 := by
  rw [sizeBiasedLaw_def, Measure.weighted_apply _ _ (measurableSet_singleton 0)]
  simp

private lemma ae_pos_sizeBiasedLaw (μ : Measure ℝ≥0) :
    ∀ᵐ x : ℝ≥0 ∂(sizeBiasedLaw μ), 0 < x := by
  rw [ae_iff]
  have hsub : {x : ℝ≥0 | ¬ 0 < x} = {(0 : ℝ≥0)} := by
    ext x; simp [not_lt]
  rw [hsub]
  exact sizeBiasedLaw_singleton_zero μ

/-- Laplace–Stieltjes transform of the size-biased law `sizeBiasedLaw μ`. -/
theorem laplaceTransform_sizeBiasedLaw (μ : Measure ℝ≥0) (ω : ℝ) :
    TauCeti.laplaceTransform (sizeBiasedLaw μ) ω =
      (∫ x : ℝ≥0, (x : ℝ) * Real.exp (-(ω * (x : ℝ))) ∂μ) / (∫ x : ℝ≥0, (x : ℝ) ∂μ) := by
  rw [TauCeti.laplaceTransform_apply, sizeBiasedLaw_def,
    Measure.integral_weighted (w := fun x : ℝ≥0 ↦ x) measurable_id.aemeasurable,
    toReal_lintegral_coe, smul_eq_mul, div_eq_inv_mul]
  rfl

/-- Right-differentiability of `TauCeti.laplaceTransform μ` on `[0, ∞)` when `μ` is finite with
finite first moment. -/
theorem hasDerivWithinAt_laplaceTransform_Ici {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) μ) {ω : ℝ} (hω : 0 ≤ ω) :
    HasDerivWithinAt (TauCeti.laplaceTransform μ)
      (- ∫ x : ℝ≥0, (x : ℝ) * Real.exp (-(ω * (x : ℝ))) ∂μ) (Set.Ici 0) ω := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let l : Filter ℝ := 𝓝[Set.Ici (0 : ℝ) \ {ω}] ω
  have hslope_eq : (fun ω' ↦ slope (TauCeti.laplaceTransform μ) ω ω') =ᶠ[l]
      fun ω' ↦ ∫ x : ℝ≥0, slope (fun t ↦ Real.exp (-(t * (x : ℝ)))) ω ω' ∂μ := by
    filter_upwards [eventually_mem_nhdsWithin] with ω' hω'
    have h1 := TauCeti.integrable_exp_neg_mul μ hω'.1
    have h2 := TauCeti.integrable_exp_neg_mul μ hω
    rw [slope_def_field, div_eq_inv_mul, TauCeti.laplaceTransform_apply,
      TauCeti.laplaceTransform_apply, ← integral_sub h1 h2, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [slope_def_field, div_eq_inv_mul])
  have hlim : Tendsto
      (fun ω' ↦ ∫ x : ℝ≥0, slope (fun t ↦ Real.exp (-(t * (x : ℝ)))) ω ω' ∂μ) l
      (𝓝 (- ∫ x : ℝ≥0, (x : ℝ) * Real.exp (-(ω * (x : ℝ))) ∂μ)) := by
    rw [← integral_neg]
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ≥0 ↦ (x : ℝ))
      (Eventually.of_forall fun ω' ↦ by simp only [slope_def_field]; fun_prop) ?_ hint ?_
    · filter_upwards [eventually_mem_nhdsWithin] with ω' hω'
      refine ae_of_all _ fun x ↦ ?_
      have hne : ω' ≠ ω := hω'.2
      have hder : ∀ t ∈ Set.Icc (min ω ω') (max ω ω'),
          HasDerivAt (fun s ↦ Real.exp (-(s * (x : ℝ))))
            (-(x : ℝ) * Real.exp (-(t * (x : ℝ)))) t := fun t _ ↦ by
        simpa [mul_comm] using (((hasDerivAt_id t).mul_const (x : ℝ)).neg).exp
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.exp (-(t * (x : ℝ))))
        (fun t ↦ -(x : ℝ) * Real.exp (-(t * (x : ℝ)))) (min_lt_max.mpr hne.symm)
        (Continuous.continuousOn (by fun_prop)) (fun t ht ↦ hder t ⟨ht.1.le, ht.2.le⟩)
      have hc0 : 0 ≤ c := (lt_of_le_of_lt (le_min hω hω'.1) hc_mem.1).le
      have hbd_c : |-(x : ℝ) * Real.exp (-(c * (x : ℝ)))| ≤ (x : ℝ) := by
        rw [abs_mul, abs_neg, abs_of_nonneg x.coe_nonneg, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right x.coe_nonneg
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc0 x.coe_nonneg)))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hc_eq
        have hs : slope (fun t ↦ Real.exp (-(t * (x : ℝ)))) ω ω' =
            (Real.exp (-(ω * (x : ℝ))) - Real.exp (-(ω' * (x : ℝ)))) / (ω - ω') := by
          rw [slope_def_field]; field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]; ring
        rw [Real.norm_eq_abs, hs, ← hc_eq]; exact hbd_c
      · rw [min_eq_left hgt.le, max_eq_right hgt.le] at hc_eq
        rw [Real.norm_eq_abs, slope_def_field, ← hc_eq]; exact hbd_c
    · refine ae_of_all _ fun x ↦ ?_
      have hd : HasDerivAt (fun t ↦ Real.exp (-(t * (x : ℝ))))
          (-((x : ℝ) * Real.exp (-(ω * (x : ℝ))))) ω := by
        simpa [neg_mul, mul_comm] using (((hasDerivAt_id ω).mul_const (x : ℝ)).neg).exp
      exact (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono ω (fun _ h ↦ h.2))
  exact hlim.congr' hslope_eq.symm

/-- Interior differentiability of `TauCeti.laplaceTransform μ` on `(0, ∞)` when `μ` is finite
with finite first moment. -/
theorem hasDerivAt_laplaceTransform_Ioi {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) μ) {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt (TauCeti.laplaceTransform μ)
      (- ∫ x : ℝ≥0, (x : ℝ) * Real.exp (-(ω * (x : ℝ))) ∂μ) ω :=
  (hasDerivWithinAt_laplaceTransform_Ici hint hω.le).hasDerivAt (Ici_mem_nhds hω)

/-- Size-biased Laplace–Stieltjes transform as `- derivWithin (laplaceTransform μ) (Ici 0) ω`
divided by the mean $\mathbb{E}[C]$ for $\omega \ge 0$. -/
theorem laplaceTransform_sizeBiasedLaw_eq_neg_derivWithin {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) μ) {ω : ℝ} (hω : 0 ≤ ω) :
    TauCeti.laplaceTransform (sizeBiasedLaw μ) ω =
      - derivWithin (TauCeti.laplaceTransform μ) (Set.Ici 0) ω /
        ∫ x : ℝ≥0, (x : ℝ) ∂μ := by
  have hd : derivWithin (TauCeti.laplaceTransform μ) (Set.Ici 0) ω =
      - ∫ x : ℝ≥0, (x : ℝ) * Real.exp (-(ω * (x : ℝ))) ∂μ :=
    (hasDerivWithinAt_laplaceTransform_Ici hint hω).derivWithin (uniqueDiffOn_Ici 0 ω hω)
  rw [hd, neg_neg, laplaceTransform_sizeBiasedLaw]

/-- Size-biased Laplace–Stieltjes transform as `- deriv (laplaceTransform μ) ω` divided by the
mean $\mathbb{E}[C]$ for $\omega > 0$. -/
theorem laplaceTransform_sizeBiasedLaw_eq_neg_deriv {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) μ) {ω : ℝ} (hω : 0 < ω) :
    TauCeti.laplaceTransform (sizeBiasedLaw μ) ω =
      - deriv (TauCeti.laplaceTransform μ) ω / ∫ x : ℝ≥0, (x : ℝ) ∂μ := by
  rw [(hasDerivAt_laplaceTransform_Ioi hint hω).deriv, neg_neg, laplaceTransform_sizeBiasedLaw]

/-- Integrability of the first moment under `sizeBiasedLaw μ` from second-moment integrability
under `μ`. -/
lemma integrable_coe_sizeBiasedLaw {μ : Measure ℝ≥0}
    (hsq : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) μ) :
    Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (sizeBiasedLaw μ) := by
  by_cases hz : ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ = 0
  · rw [sizeBiasedLaw_def, Measure.weighted_eq_zero_of_lintegral_eq_zero hz]
    exact integrable_zero_measure
  by_cases ht : ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ = ∞
  · rw [sizeBiasedLaw_def, Measure.weighted_eq_zero_of_lintegral_eq_top ht]
    exact integrable_zero_measure
  rw [sizeBiasedLaw_def, Measure.integrable_weighted_iff (w := fun x : ℝ≥0 ↦ x)
    measurable_id.aemeasurable (pos_iff_ne_zero.mpr hz) ht]
  simpa [NNReal.smul_def, smul_eq_mul, sq] using hsq

/-- First moment $\mathbb{E}[C^*] = \mathbb{E}[C^2] / \mathbb{E}[C]$ of the size-biased cycle
law. -/
theorem integral_coe_sizeBiasedLaw (μ : Measure ℝ≥0) :
    ∫ x : ℝ≥0, (x : ℝ) ∂(sizeBiasedLaw μ) =
      (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) / (∫ x : ℝ≥0, (x : ℝ) ∂μ) := by
  rw [sizeBiasedLaw_def, Measure.integral_weighted (w := fun x : ℝ≥0 ↦ x)
      measurable_id.aemeasurable,
    toReal_lintegral_coe, smul_eq_mul, div_eq_inv_mul]
  congr 2
  ext x
  simp [NNReal.smul_def, sq]

/-! ### Joint Age and Residual Cycle Time `(C_P, C_R)` -/

/-- Joint probability law of the age `C_P = U * C^*` and residual cycle time `C_R = (1 - U) * C^*`,
where `C^*` has law `sizeBiasedLaw μ` and `U` is independent `Uniform[0, 1]`. -/
def jointAgeResidualLaw (μ : Measure ℝ≥0) : Measure (ℝ≥0 × ℝ≥0) :=
  ((sizeBiasedLaw μ).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map
    (fun p : ℝ≥0 × ℝ ↦
      (Real.toNNReal (p.2 * (p.1 : ℝ)), Real.toNNReal ((1 - p.2) * (p.1 : ℝ))))

/-- Definitional formula for `jointAgeResidualLaw`. -/
theorem jointAgeResidualLaw_def (μ : Measure ℝ≥0) :
    jointAgeResidualLaw μ =
      ((sizeBiasedLaw μ).prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map
        (fun p : ℝ≥0 × ℝ ↦
          (Real.toNNReal (p.2 * (p.1 : ℝ)), Real.toNNReal ((1 - p.2) * (p.1 : ℝ)))) := (rfl)

private lemma isProbabilityMeasure_volume_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

private lemma measurable_ageResidualMap :
    Measurable (fun p : ℝ≥0 × ℝ ↦
      (Real.toNNReal (p.2 * (p.1 : ℝ)), Real.toNNReal ((1 - p.2) * (p.1 : ℝ)))) := by
  fun_prop

/-- When $\mu$ has finite positive mean, `jointAgeResidualLaw μ` is a probability measure. -/
theorem isProbabilityMeasure_jointAgeResidualLaw {μ : Measure ℝ≥0}
    (hint : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) μ)
    (hpos : 0 < ∫ x : ℝ≥0, (x : ℝ) ∂μ) :
    IsProbabilityMeasure (jointAgeResidualLaw μ) := by
  have hsb := isProbabilityMeasure_sizeBiasedLaw hint hpos
  have hunit := isProbabilityMeasure_volume_Icc_zero_one
  refine ⟨?_⟩
  rw [jointAgeResidualLaw_def, Measure.map_apply measurable_ageResidualMap MeasurableSet.univ]
  simp

/-- Distributional identity $C_P + C_R \overset{d}{=} C^*$. -/
theorem jointAgeResidualLaw_map_add (μ : Measure ℝ≥0) :
    (jointAgeResidualLaw μ).map (fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) = sizeBiasedLaw μ := by
  have hsb := isFiniteMeasure_sizeBiasedLaw μ
  have hunit := isProbabilityMeasure_volume_Icc_zero_one
  let μprod := (sizeBiasedLaw μ).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
  let f : ℝ≥0 × ℝ → ℝ≥0 × ℝ≥0 := fun p ↦
    (Real.toNNReal (p.2 * (p.1 : ℝ)), Real.toNNReal ((1 - p.2) * (p.1 : ℝ)))
  have hae : (fun p : ℝ≥0 × ℝ ↦ (f p).1 + (f p).2) =ᵐ[μprod] Prod.fst := by
    have hmem : ∀ᵐ p : ℝ≥0 × ℝ ∂μprod, p ∈ (Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ) 1 := by
      have hnull : μprod ((Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
        have hcomp : ((Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ) 1)ᶜ =
            (Set.univ : Set ℝ≥0) ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ := by
          ext p; simp
        have hc : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
          rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ]
          simp [Real.volume_Icc]
        rw [hcomp, Measure.prod_prod, hc, mul_zero]
      have hset : {a : ℝ≥0 × ℝ | ¬ a ∈ (Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ) 1} =
          ((Set.univ : Set ℝ≥0) ×ˢ Set.Icc (0 : ℝ) 1)ᶜ := rfl
      rw [ae_iff, hset]
      exact hnull
    filter_upwards [hmem] with p hp
    have hu : p.2 ∈ Set.Icc (0 : ℝ) 1 := hp.2
    apply NNReal.coe_injective
    simp only [f, NNReal.coe_add, Real.coe_toNNReal _ (mul_nonneg hu.1 p.1.coe_nonneg),
      Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr hu.2) p.1.coe_nonneg)]
    ring
  have hcomp : ((fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2) ∘ f) = fun p ↦ (f p).1 + (f p).2 := rfl
  rw [jointAgeResidualLaw_def,
    Measure.map_map (by fun_prop) measurable_ageResidualMap,
    hcomp, Measure.map_congr hae, Measure.map_fst_prod]
  simp

private lemma map_one_sub_volume_Icc :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hneg : MeasurePreserving (fun u : ℝ ↦ -u) volume volume :=
    ⟨measurable_neg, by
      simpa using Real.map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)⟩
  have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) 1).comp hneg
  have hm : Measurable (fun u : ℝ ↦ 1 - u) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' s ∩ Set.Icc 0 1 =
      (fun u : ℝ ↦ 1 - u) ⁻¹' (s ∩ Set.Icc 0 1) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [hpre, hmp.measure_preimage (hs.inter measurableSet_Icc).nullMeasurableSet]

/-- Exchangeability of age and residual cycle time: $(C_P, C_R) \overset{d}{=} (C_R, C_P)$. -/
theorem jointAgeResidualLaw_map_swap (μ : Measure ℝ≥0) :
    (jointAgeResidualLaw μ).map Prod.swap = jointAgeResidualLaw μ := by
  have hsb := isFiniteMeasure_sizeBiasedLaw μ
  have hunit := isProbabilityMeasure_volume_Icc_zero_one
  let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hmp : MeasurePreserving (Prod.map id (fun u : ℝ ↦ 1 - u))
      ((sizeBiasedLaw μ).prod μ0) ((sizeBiasedLaw μ).prod μ0) :=
    (MeasurePreserving.id (sizeBiasedLaw μ)).prod
      ⟨by fun_prop, map_one_sub_volume_Icc⟩
  have hcomp : Prod.swap ∘ (fun p : ℝ≥0 × ℝ ↦
        (Real.toNNReal (p.2 * (p.1 : ℝ)), Real.toNNReal ((1 - p.2) * (p.1 : ℝ)))) =
      (fun p : ℝ≥0 × ℝ ↦
        (Real.toNNReal (p.2 * (p.1 : ℝ)), Real.toNNReal ((1 - p.2) * (p.1 : ℝ)))) ∘
        Prod.map id (fun u : ℝ ↦ 1 - u) := by
    ext p <;> simp
  rw [jointAgeResidualLaw_def, Measure.map_map measurable_swap measurable_ageResidualMap,
    hcomp, ← Measure.map_map measurable_ageResidualMap (by fun_prop), hmp.map_eq]

private lemma lintegral_indicator_one_sub_mul {s : Set ℝ} (hs : MeasurableSet s)
    {c : ℝ≥0} (hc : 0 < c) :
    (∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1, s.indicator 1 ((1 - u) * (c : ℝ)) ∂volume) =
      (c : ℝ≥0∞)⁻¹ * ∫⁻ t : ℝ in s ∩ Ioi 0, {u : ℝ≥0 | t < (u : ℝ)}.indicator 1 c ∂volume := by
  have hsub : (∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1, s.indicator 1 ((1 - u) * (c : ℝ)) ∂volume) =
      ∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1, s.indicator 1 (u * (c : ℝ)) ∂volume := by
    have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by fun_prop, map_one_sub_volume_Icc⟩
    calc (∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1, s.indicator 1 ((1 - u) * (c : ℝ)) ∂volume)
          = ∫⁻ u, s.indicator 1 (u * (c : ℝ)) ∂((volume.restrict (Set.Icc 0 1)).map
              (fun u : ℝ ↦ 1 - u)) := by
            rw [lintegral_map (f := fun u : ℝ ↦ s.indicator 1 (u * (c : ℝ)))
              ((measurable_const.indicator hs).comp (measurable_id.mul_const _)) (by fun_prop)]
      _ = ∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1, s.indicator 1 (u * (c : ℝ)) ∂volume := by
          rw [hmp.map_eq]
  have hc_pos : (0 : ℝ) < (c : ℝ) := hc
  have hpre : ((fun u : ℝ ↦ u * (c : ℝ)) ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1 =
      (fun u : ℝ ↦ u * (c : ℝ)) ⁻¹' (s ∩ Set.Icc (0 : ℝ) (c : ℝ)) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_Icc]
    constructor
    · rintro ⟨hus, h0, h1⟩
      exact ⟨hus, mul_nonneg h0 hc_pos.le, (mul_le_iff_le_one_left hc_pos).mpr h1⟩
    · rintro ⟨hus, h0, h1⟩
      exact ⟨hus, nonneg_of_mul_nonneg_left h0 hc_pos, (mul_le_iff_le_one_left hc_pos).mp h1⟩
  have hvol_smul : volume ((fun u : ℝ ↦ u * (c : ℝ)) ⁻¹' (s ∩ Set.Icc (0 : ℝ) (c : ℝ))) =
      (c : ℝ≥0∞)⁻¹ * volume (s ∩ Set.Icc (0 : ℝ) (c : ℝ)) := by
    rw [Real.volume_preimage_mul_right hc_pos.ne', abs_of_nonneg (inv_nonneg.mpr hc_pos.le),
      ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_coe_nnreal]
  have hvol_eq : volume (s ∩ Set.Icc (0 : ℝ) (c : ℝ)) =
      ∫⁻ t : ℝ in s ∩ Ioi 0, {u : ℝ≥0 | t < (u : ℝ)}.indicator 1 c ∂volume := by
    have hae : (s ∩ Set.Icc (0 : ℝ) (c : ℝ)) =ᵐ[volume] (s ∩ Ioi 0 ∩ Iio (c : ℝ)) := by
      have hset : Ioo (0 : ℝ) (c : ℝ) = Ioi (0 : ℝ) ∩ Iio (c : ℝ) := rfl
      rw [inter_assoc, ← hset]
      exact Filter.EventuallyEqSet.inter EventuallyEqSet.rfl Ioo_ae_eq_Icc.symm
    rw [measure_congr hae, inter_comm (s ∩ Ioi 0) (Iio (c : ℝ)),
      ← Measure.restrict_apply' (hs.inter measurableSet_Ioi),
      ← lintegral_indicator_one (μ := volume.restrict (s ∩ Ioi 0)) measurableSet_Iio]
    refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun t _ ↦ ?_
    by_cases htc : t < (c : ℝ) <;> simp [htc]
  have hm_mul : MeasurableSet ((fun u : ℝ ↦ u * (c : ℝ)) ⁻¹' s) := hs.preimage (by fun_prop)
  have hcomp_ind : (fun u : ℝ ↦ s.indicator (1 : ℝ → ℝ≥0∞) (u * (c : ℝ))) =
      fun u : ℝ ↦ ((fun u : ℝ ↦ u * (c : ℝ)) ⁻¹' s).indicator 1 u := by
    ext u; by_cases hu : u * (c : ℝ) ∈ s <;> simp [hu]
  rw [hsub, hcomp_ind, lintegral_indicator_one hm_mul, Measure.restrict_apply hm_mul,
    hpre, hvol_smul, hvol_eq]

private lemma sigmaFinite_restrict_Ioi (μ : Measure ℝ≥0)
    (hmean : ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ ≠ ∞) :
    SigmaFinite (μ.restrict (Set.Ioi (0 : ℝ≥0))) := by
  refine ⟨⟨⟨fun n : ℕ ↦ if n = 0 then {(0 : ℝ≥0)} else Set.Ici ((n : ℝ≥0)⁻¹),
      fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · cases n with
    | zero => simp
    | succ k =>
      have hpos : (0 : ℝ≥0∞) < (((((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0)) : ℝ≥0∞) := by
        rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
        exact ENNReal.inv_pos.mpr ENNReal.coe_ne_top
      have hmul : (((((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0)) : ℝ≥0∞) *
          μ.restrict (Set.Ioi (0 : ℝ≥0)) (Set.Ici (((k + 1 : ℕ) : ℝ≥0)⁻¹)) ≤
          ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ := by
        calc (((((k + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0)) : ℝ≥0∞) *
              μ.restrict (Set.Ioi (0 : ℝ≥0)) (Set.Ici (((k + 1 : ℕ) : ℝ≥0)⁻¹))
            ≤ ∫⁻ x : ℝ≥0 in Set.Ici (((k + 1 : ℕ) : ℝ≥0)⁻¹), (x : ℝ≥0∞)
                ∂(μ.restrict (Set.Ioi (0 : ℝ≥0))) := by
                rw [← setLIntegral_const]
                exact setLIntegral_mono' measurableSet_Ici fun x hx ↦
                  ENNReal.coe_le_coe.mpr hx
          _ ≤ ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂(μ.restrict (Set.Ioi (0 : ℝ≥0))) :=
                setLIntegral_le_lintegral _ _
          _ ≤ ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ :=
                lintegral_mono' Measure.restrict_le_self le_rfl
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
      rw [htop, ENNReal.mul_top hpos.ne'] at hmul
      exact hmean (top_le_iff.mp hmul)
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx))
      refine ⟨n + 1, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mem_Ici,
        ← NNReal.coe_le_coe]
      simpa [one_div] using hn.le

/-- The marginal law of `C_R` under `jointAgeResidualLaw μ` equals the canonical equilibrium
excess-life law `μ.equilibriumExcessLaw`. -/
theorem jointAgeResidualLaw_map_snd_coe (μ : Measure ℝ≥0) :
    (jointAgeResidualLaw μ).map (fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ)) = μ.equilibriumExcessLaw := by
  by_cases hmean : ∫⁻ x : ℝ≥0, (x : ℝ≥0∞) ∂μ = ∞
  · have hsb : sizeBiasedLaw μ = 0 := by
      rw [sizeBiasedLaw_def, Measure.weighted_eq_zero_of_lintegral_eq_top hmean]
    simp [jointAgeResidualLaw_def, hsb, hmean]
  have hsb := isFiniteMeasure_sizeBiasedLaw μ
  have hunit := isProbabilityMeasure_volume_Icc_zero_one
  let μ₀ := μ.restrict (Set.Ioi (0 : ℝ≥0))
  have hsf : SigmaFinite μ₀ := sigmaFinite_restrict_Ioi μ hmean
  ext s hs
  rw [Measure.equilibriumExcessLaw_apply μ hs, Measure.map_apply (by fun_prop) hs,
    jointAgeResidualLaw_def, Measure.map_apply measurable_ageResidualMap
      (hs.preimage (by fun_prop)),
    Measure.prod_apply (measurable_ageResidualMap (hs.preimage (by fun_prop)))]
  have hinner : ∀ c : ℝ≥0,
      volume.restrict (Set.Icc (0 : ℝ) 1)
        (Prod.mk c ⁻¹' ((fun p : ℝ≥0 × ℝ ↦
          (Real.toNNReal (p.2 * (p.1 : ℝ)), Real.toNNReal ((1 - p.2) * (p.1 : ℝ)))) ⁻¹'
            ((fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ)) ⁻¹' s))) =
      ∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1,
        s.indicator 1 (Real.toNNReal ((1 - u) * (c : ℝ)) : ℝ) ∂volume := by
    intro c
    have hm_set : MeasurableSet
        (Prod.mk c ⁻¹' ((fun p : ℝ≥0 × ℝ ↦
          (Real.toNNReal (p.2 * (p.1 : ℝ)), Real.toNNReal ((1 - p.2) * (p.1 : ℝ)))) ⁻¹'
            ((fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ)) ⁻¹' s))) :=
      ((hs.preimage (by fun_prop)).preimage measurable_ageResidualMap).preimage
        measurable_prodMk_left
    rw [← lintegral_indicator_one hm_set]
    refine setLIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rfl
  simp_rw [hinner]
  rw [sizeBiasedLaw_def, Measure.lintegral_weighted (w := fun x : ℝ≥0 ↦ x)
    measurable_id.aemeasurable]
  congr 1
  have hlhs : (∫⁻ c : ℝ≥0, (c : ℝ≥0∞) *
        ∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1,
          s.indicator 1 (Real.toNNReal ((1 - u) * (c : ℝ)) : ℝ) ∂volume ∂μ) =
      ∫⁻ c : ℝ≥0, ∫⁻ t : ℝ in s ∩ Ioi 0,
        {u : ℝ≥0 | t < (u : ℝ)}.indicator 1 c ∂volume ∂μ₀ := by
    have hIoi : (∫⁻ c : ℝ≥0, (c : ℝ≥0∞) *
          ∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1,
            s.indicator 1 (Real.toNNReal ((1 - u) * (c : ℝ)) : ℝ) ∂volume ∂μ) =
        ∫⁻ c : ℝ≥0 in Set.Ioi 0, (c : ℝ≥0∞) *
          ∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1,
            s.indicator 1 (Real.toNNReal ((1 - u) * (c : ℝ)) : ℝ) ∂volume ∂μ := by
      have hc0 : ({0} : Set ℝ≥0)ᶜ = Set.Ioi 0 := by
        ext c; simp [pos_iff_ne_zero]
      rw [← lintegral_add_compl _ (measurableSet_singleton 0)]
      simp [hc0]
    rw [hIoi]
    refine setLIntegral_congr_fun measurableSet_Ioi fun c hc ↦ ?_
    have hc' : 0 < c := hc
    have hcongr : ∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1,
          s.indicator 1 (Real.toNNReal ((1 - u) * (c : ℝ)) : ℝ) ∂volume =
        ∫⁻ u : ℝ in Set.Icc (0 : ℝ) 1, s.indicator 1 ((1 - u) * (c : ℝ)) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
      rw [Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr hu.2) c.coe_nonneg)]
    rw [hcongr, lintegral_indicator_one_sub_mul hs hc', ← mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.mpr hc'.ne') ENNReal.coe_ne_top, one_mul]
  rw [hlhs, lintegral_lintegral_swap]
  · refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun t ht ↦ ?_
    have ht0 : 0 < t := ht.2
    have hset : {u : ℝ≥0 | t < (u : ℝ)} ⊆ Set.Ioi 0 := fun u hu ↦
      NNReal.coe_pos.mp (ht0.trans hu)
    rw [lintegral_indicator_one (measurableSet_lt measurable_const measurable_coe_nnreal_real),
      Measure.restrict_apply' measurableSet_Ioi, inter_eq_self_of_subset_left hset]
  · exact (measurable_const.indicator
      (measurableSet_lt measurable_snd
        (measurable_coe_nnreal_real.comp measurable_fst))).aemeasurable

/-- The marginal law of `C_P` under `jointAgeResidualLaw μ` equals the canonical equilibrium
excess-life law `μ.equilibriumExcessLaw`. -/
theorem jointAgeResidualLaw_map_fst_coe (μ : Measure ℝ≥0) :
    (jointAgeResidualLaw μ).map (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ)) = μ.equilibriumExcessLaw := by
  have hcomp : (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ)) =
      (fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ)) ∘ Prod.swap := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_swap,
    jointAgeResidualLaw_map_swap, jointAgeResidualLaw_map_snd_coe]

/-! ### Joint Laplace–Stieltjes Transform `\eqref{ref3}` and Moments -/

private lemma integral_Icc_exp_convex_comb {ωP ωR : ℝ} (hω : ωP ≠ ωR) {c : ℝ≥0} (hc : 0 < c) :
    ∫ u : ℝ in Set.Icc (0 : ℝ) 1,
        Real.exp (-((u * ωP + (1 - u) * ωR) * (c : ℝ))) ∂volume =
      (Real.exp (-(ωR * (c : ℝ))) - Real.exp (-(ωP * (c : ℝ)))) / ((ωP - ωR) * (c : ℝ)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let k : ℝ := (ωP - ωR) * (c : ℝ)
  have hk : k ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hω) (NNReal.coe_pos.mpr hc).ne'
  let arg : ℝ → ℝ := fun u ↦ -((u * ωP + (1 - u) * ωR) * (c : ℝ))
  have harg_eq : ∀ u : ℝ, arg u = (-k) * u - ωR * (c : ℝ) := fun u ↦ by
    simp only [arg, k]; ring
  have hder : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (-k)⁻¹ * Real.exp (arg t)) (Real.exp (arg u)) u := by
    intro u _
    have h1 : HasDerivAt arg (-k) u := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (-k) * t - ωR * (c : ℝ)) (-k) u := by
        simpa using ((hasDerivAt_id u).const_mul (-k)).sub_const (ωR * (c : ℝ))
      exact hlin.congr_of_eventuallyEq (Eventually.of_forall harg_eq)
    have h2 : HasDerivAt (fun t ↦ (-k)⁻¹ * Real.exp (arg t))
        ((-k)⁻¹ * (Real.exp (arg u) * (-k))) u :=
      (h1.exp).const_mul (-k)⁻¹
    convert h2 using 1
    field_simp [hk]
  have hint : IntervalIntegrable (fun u ↦ Real.exp (arg u)) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [show (fun u ↦ Real.exp (-((u * ωP + (1 - u) * ωR) * (c : ℝ)))) = fun u ↦ Real.exp (arg u)
      from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  have ha0 : arg 0 = -(ωR * (c : ℝ)) := by simp [arg]
  have ha1 : arg 1 = -(ωP * (c : ℝ)) := by simp [arg]
  rw [ha0, ha1]
  simp only [k]
  field_simp [hk]
  ring

/-- Joint Laplace–Stieltjes transform `\eqref{ref3}` of `(C_P, C_R)` for $\omega_P, \omega_R \ge 0$
with $\omega_P \ne \omega_R$. -/
theorem integral_exp_neg_jointAgeResidualLaw {μ : Measure ℝ≥0} [IsFiniteMeasure μ]
    {ωP ωR : ℝ} (hωP : 0 ≤ ωP) (hωR : 0 ≤ ωR) (hω : ωP ≠ ωR) :
    ∫ p : ℝ≥0 × ℝ≥0, Real.exp (-(ωP * (p.1 : ℝ) + ωR * (p.2 : ℝ)))
        ∂(jointAgeResidualLaw μ) =
      (∫ x : ℝ≥0, (x : ℝ) ∂μ)⁻¹ * (ωP - ωR)⁻¹ *
        (TauCeti.laplaceTransform μ ωR - TauCeti.laplaceTransform μ ωP) := by
  have hsb := isFiniteMeasure_sizeBiasedLaw μ
  have hunit := isProbabilityMeasure_volume_Icc_zero_one
  let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let g : ℝ≥0 × ℝ → ℝ := fun p ↦
    Real.exp (-(ωP * (Real.toNNReal (p.2 * (p.1 : ℝ)) : ℝ) +
      ωR * (Real.toNNReal ((1 - p.2) * (p.1 : ℝ)) : ℝ)))
  have hg_int : Integrable g ((sizeBiasedLaw μ).prod μ0) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (add_nonneg (mul_nonneg hωP (Real.toNNReal _).coe_nonneg)
      (mul_nonneg hωR (Real.toNNReal _).coe_nonneg))
  have hmap : ∫ p : ℝ≥0 × ℝ≥0, Real.exp (-(ωP * (p.1 : ℝ) + ωR * (p.2 : ℝ)))
        ∂(jointAgeResidualLaw μ) =
      ∫ p : ℝ≥0 × ℝ, g p ∂((sizeBiasedLaw μ).prod μ0) := by
    rw [jointAgeResidualLaw_def, integral_map measurable_ageResidualMap.aemeasurable
      (by fun_prop)]
  rw [hmap, MeasureTheory.integral_prod g hg_int]
  have houter : (∫ c : ℝ≥0, ∫ u : ℝ, g (c, u) ∂μ0 ∂(sizeBiasedLaw μ)) =
      ∫ c : ℝ≥0, (if c = 0 then (0 : ℝ) else
        (Real.exp (-(ωR * (c : ℝ))) - Real.exp (-(ωP * (c : ℝ)))) /
          ((ωP - ωR) * (c : ℝ))) ∂(sizeBiasedLaw μ) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_sizeBiasedLaw μ] with c hc
    simp only [hc.ne', ↓reduceIte]
    have hinner : (∫ u : ℝ, g (c, u) ∂μ0) =
        ∫ u : ℝ in Set.Icc (0 : ℝ) 1,
          Real.exp (-((u * ωP + (1 - u) * ωR) * (c : ℝ))) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
      simp only [g, Real.coe_toNNReal _ (mul_nonneg hu.1 c.coe_nonneg),
        Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr hu.2) c.coe_nonneg)]
      congr 1; ring
    rw [hinner, integral_Icc_exp_convex_comb hω hc]
  rw [houter, sizeBiasedLaw_def, Measure.integral_weighted (w := fun x : ℝ≥0 ↦ x)
    measurable_id.aemeasurable, toReal_lintegral_coe, smul_eq_mul]
  have hmul : (∫ c : ℝ≥0, c • (if c = 0 then (0 : ℝ) else
        (Real.exp (-(ωR * (c : ℝ))) - Real.exp (-(ωP * (c : ℝ)))) /
          ((ωP - ωR) * (c : ℝ))) ∂μ) =
      (ωP - ωR)⁻¹ * (TauCeti.laplaceTransform μ ωR - TauCeti.laplaceTransform μ ωP) := by
    have hpt : ∀ c : ℝ≥0,
        c • (if c = 0 then (0 : ℝ) else
          (Real.exp (-(ωR * (c : ℝ))) - Real.exp (-(ωP * (c : ℝ)))) /
            ((ωP - ωR) * (c : ℝ))) =
        (ωP - ωR)⁻¹ * (Real.exp (-(ωR * (c : ℝ))) - Real.exp (-(ωP * (c : ℝ)))) := fun c ↦ by
      rw [NNReal.smul_def, smul_eq_mul]
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have hc_r : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hc
        have hsub : ωP - ωR ≠ 0 := sub_ne_zero.mpr hω
        simp only [hc, ↓reduceIte]
        field_simp [hc_r, hsub]
    simp_rw [hpt, integral_const_mul,
      integral_sub (TauCeti.integrable_exp_neg_mul μ hωR)
        (TauCeti.integrable_exp_neg_mul μ hωP),
      ← TauCeti.laplaceTransform_apply]
  rw [hmul, mul_assoc]

/-- Specialized joint Laplace–Stieltjes transform for the residual-plus-total weight
$\omega C_R + \delta (C_P + C_R)$ with $\delta \ge 0$ and $\omega > 0$. -/
theorem integral_exp_neg_residual_sub_total_jointAgeResidualLaw {μ : Measure ℝ≥0}
    [IsFiniteMeasure μ] {δ ω : ℝ} (hδ : 0 ≤ δ) (hω : 0 < ω) :
    ∫ p : ℝ≥0 × ℝ≥0, Real.exp (-(ω * (p.2 : ℝ) + δ * ((p.1 : ℝ) + (p.2 : ℝ))))
        ∂(jointAgeResidualLaw μ) =
      (ω * ∫ x : ℝ≥0, (x : ℝ) ∂μ)⁻¹ *
        (TauCeti.laplaceTransform μ δ - TauCeti.laplaceTransform μ (ω + δ)) := by
  have heq : (fun p : ℝ≥0 × ℝ≥0 ↦
        Real.exp (-(ω * (p.2 : ℝ) + δ * ((p.1 : ℝ) + (p.2 : ℝ))))) =
      fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-(δ * (p.1 : ℝ) + (ω + δ) * (p.2 : ℝ))) := by
    ext p; congr 2; ring
  rw [heq, integral_exp_neg_jointAgeResidualLaw hδ (add_nonneg hω.le hδ) (by linarith)]
  have hsub : δ - (ω + δ) = -ω := by ring
  rw [hsub, inv_neg, mul_inv]
  ring

/-- Diagonal specialization of the joint transform:
$\mathbb{E}[\exp(-\omega (C_P + C_R))] = \mathbb{E}[\exp(-\omega C^*)]$. -/
theorem integral_exp_neg_diag_jointAgeResidualLaw (μ : Measure ℝ≥0) (ω : ℝ) :
    ∫ p : ℝ≥0 × ℝ≥0, Real.exp (-(ω * ((p.1 : ℝ) + (p.2 : ℝ)))) ∂(jointAgeResidualLaw μ) =
      TauCeti.laplaceTransform (sizeBiasedLaw μ) ω := by
  have heq : (fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-(ω * ((p.1 : ℝ) + (p.2 : ℝ))))) =
      fun p : ℝ≥0 × ℝ≥0 ↦ Real.exp (-(ω * ((p.1 + p.2 : ℝ≥0) : ℝ))) := by
    ext p; simp
  rw [heq, ← integral_map (φ := fun p : ℝ≥0 × ℝ≥0 ↦ p.1 + p.2)
    (f := fun c : ℝ≥0 ↦ Real.exp (-(ω * (c : ℝ)))) (by fun_prop) (by fun_prop),
    jointAgeResidualLaw_map_add, TauCeti.laplaceTransform_apply]

/-- Integrability of the age coordinate `(p.1 : ℝ)` under `jointAgeResidualLaw μ`. -/
lemma integrable_fst_coe_jointAgeResidualLaw {μ : Measure ℝ≥0}
    (hsq : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) μ) :
    Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ)) (jointAgeResidualLaw μ) := by
  have hsb_int : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) (sizeBiasedLaw μ) :=
    integrable_coe_sizeBiasedLaw hsq
  rw [← jointAgeResidualLaw_map_add μ] at hsb_int
  have hadd : Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (p.1 : ℝ) + (p.2 : ℝ))
      (jointAgeResidualLaw μ) := by
    have hmap := (integrable_map_measure
      measurable_coe_nnreal_real.aestronglyMeasurable (by fun_prop)).mp hsb_int
    simpa [Function.comp_def, NNReal.coe_add] using hmap
  refine hadd.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg p.1.coe_nonneg]
  linarith [p.2.coe_nonneg]

/-- Integrability of the residual coordinate `(p.2 : ℝ)` under `jointAgeResidualLaw μ`. -/
lemma integrable_snd_coe_jointAgeResidualLaw {μ : Measure ℝ≥0}
    (hsq : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) μ) :
    Integrable (fun p : ℝ≥0 × ℝ≥0 ↦ (p.2 : ℝ)) (jointAgeResidualLaw μ) := by
  have hfst := integrable_fst_coe_jointAgeResidualLaw hsq
  rw [← jointAgeResidualLaw_map_swap] at hfst
  exact (integrable_map_measure (by fun_prop) measurable_swap.aemeasurable).mp hfst

/-- Mean residual cycle time $\mathbb{E}[C_R] = \mathbb{E}[C^2] / (2\mathbb{E}[C])$. -/
theorem integral_snd_coe_jointAgeResidualLaw {μ : Measure ℝ≥0}
    (hsq : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) μ) :
    ∫ p : ℝ≥0 × ℝ≥0, (p.2 : ℝ) ∂(jointAgeResidualLaw μ) =
      (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) / (2 * ∫ x : ℝ≥0, (x : ℝ) ∂μ) := by
  have hsb := isFiniteMeasure_sizeBiasedLaw μ
  have hunit := isProbabilityMeasure_volume_Icc_zero_one
  let μ0 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let g : ℝ≥0 × ℝ → ℝ := fun p ↦ (Real.toNNReal ((1 - p.2) * (p.1 : ℝ)) : ℝ)
  have hg_int : Integrable g ((sizeBiasedLaw μ).prod μ0) := by
    have hsnd := integrable_snd_coe_jointAgeResidualLaw hsq
    rw [jointAgeResidualLaw_def] at hsnd
    exact (integrable_map_measure (by fun_prop) measurable_ageResidualMap.aemeasurable).mp hsnd
  have hmap : ∫ p : ℝ≥0 × ℝ≥0, (p.2 : ℝ) ∂(jointAgeResidualLaw μ) =
      ∫ p : ℝ≥0 × ℝ, g p ∂((sizeBiasedLaw μ).prod μ0) := by
    rw [jointAgeResidualLaw_def, integral_map measurable_ageResidualMap.aemeasurable (by fun_prop)]
  rw [hmap, MeasureTheory.integral_prod g hg_int]
  have hinner : ∀ c : ℝ≥0, (∫ u : ℝ, g (c, u) ∂μ0) = (1 / 2 : ℝ) * (c : ℝ) := fun c ↦ by
    have hcongr : (∫ u : ℝ in Set.Icc (0 : ℝ) 1, g (c, u) ∂volume) =
        ∫ u : ℝ in Set.Icc (0 : ℝ) 1, (1 - u) * (c : ℝ) ∂volume := by
      refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
      exact Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr hu.2) c.coe_nonneg)
    change (∫ u : ℝ in Set.Icc (0 : ℝ) 1, g (c, u) ∂volume) = (1 / 2 : ℝ) * (c : ℝ)
    rw [hcongr, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
  simp_rw [hinner, integral_const_mul, integral_coe_sizeBiasedLaw]
  ring

/-- Mean age of the cycle time $\mathbb{E}[C_P] = \mathbb{E}[C^2] / (2\mathbb{E}[C])$. -/
theorem integral_fst_coe_jointAgeResidualLaw {μ : Measure ℝ≥0}
    (hsq : Integrable (fun x : ℝ≥0 ↦ (x : ℝ) ^ 2) μ) :
    ∫ p : ℝ≥0 × ℝ≥0, (p.1 : ℝ) ∂(jointAgeResidualLaw μ) =
      (∫ x : ℝ≥0, (x : ℝ) ^ 2 ∂μ) / (2 * ∫ x : ℝ≥0, (x : ℝ) ∂μ) := by
  have heq : ∫ p : ℝ≥0 × ℝ≥0, (p.1 : ℝ) ∂(jointAgeResidualLaw μ) =
      ∫ p : ℝ≥0 × ℝ≥0, (p.2 : ℝ) ∂((jointAgeResidualLaw μ).map Prod.swap) := by
    rw [integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  rw [heq, jointAgeResidualLaw_map_swap, integral_snd_coe_jointAgeResidualLaw hsq]

end Papers.arxiv_2503_04448
