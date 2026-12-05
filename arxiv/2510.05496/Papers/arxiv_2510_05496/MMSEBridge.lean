module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, "Mutual Information Estimation
via Score-to-Fisher Bridge for Nonlinear Gaussian Noise Channels", arXiv:2510.05496 (v3),
https://arxiv.org/abs/2510.05496. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Statistics.Bayesian.MeanSquareError
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2510_05496.MMSEAndDSM

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Random-Variable Conditional-Expectation Bridge and High-Noise MMSE Asymptotics

This module bridges the density-level AWGN posterior mean and MMSE of
`Papers.«arxiv-2510.05496».MMSEAndDSM` to probability-space conditional expectations and
`ProbabilityTheory.mmseGiven`, and proves the high-noise asymptotic limit
`mmse(t) → tr(Cov(X))` as `t → ∞` (Section IV-B):

1. **Random-variable conditional-expectation and `ProbabilityTheory.mmseGiven` bridge**:
   identification of `P.map (X + Z)` with `awgnOutputMeasure (P.map X) t`, almost-sure
   identification of `awgnPosteriorMean (P.map X) t ∘ (X + Z)` with the conditional expectation
   `P[X | comap (X + Z)]`, and exact equality `awgnMMSE (P.map X) t = n * mmseGiven P X (X + Z)`.
2. **High-noise MMSE asymptotics**: for every square-integrable Borel probability measure `μ_X`,
   `awgnMMSE μ_X t → (TauCeti.covMatrix μ_X).trace` as `t → ∞`.

## Main declarations

- `Papers.«arxiv-2510.05496».map_add_eq_awgnOutputMeasure`,
  `Papers.«arxiv-2510.05496».awgnPosteriorMean_comp_eq_condExp`,
  `Papers.«arxiv-2510.05496».awgnMMSE_eq_integral_sub_condExp_sq`,
  `Papers.«arxiv-2510.05496».mmseGiven_eq_awgnMMSE_div_dim`,
  `Papers.«arxiv-2510.05496».awgnMMSE_eq_card_mul_mmseGiven`.
- `Papers.«arxiv-2510.05496».tendsto_awgnMMSE_atTop`.

## Source correspondence

- Section II-C, Equation (9) and Section II-D, Equation (13): `map_add_eq_awgnOutputMeasure`,
  `awgnPosteriorMean_comp_eq_condExp`, `awgnMMSE_eq_integral_sub_condExp_sq`,
  `mmseGiven_eq_awgnMMSE_div_dim`, `awgnMMSE_eq_card_mul_mmseGiven`.
- Section IV-B (high-noise MMSE limit): `tendsto_awgnMMSE_atTop`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_05496

open Filter InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 3. Random-Variable Conditional-Expectation and `ProbabilityTheory.mmseGiven` Bridge -/

section CondExpBridge

private lemma stronglyMeasurable_awgnPointwiseMMSE {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX] {t : ℝ} (ht : 0 < t) :
    StronglyMeasurable (awgnPointwiseMMSE μX t) := by
  have hm : StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - awgnPosteriorMean μX t p.1‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) :=
    (((continuous_snd.sub ((continuous_awgnPosteriorMean μX ht).comp continuous_fst)).norm.pow
      2).mul ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_fst.sub continuous_snd))).stronglyMeasurable
  rw [awgnPointwiseMMSE_def]
  exact hm.integral_prod_right'

private lemma integrable_prod_norm_sub_const_sq_mul_isotropicGaussianPDF {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) {t : ℝ} (ht : 0 < t) (c : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - c‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) (volume.prod μX) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ‖p.2 - c‖ ^ 2 * isotropicGaussianPDF t (p.1 - p.2)) :=
    ((continuous_snd.sub continuous_const).norm.pow 2).mul
      ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
        (continuous_fst.sub continuous_snd))
  refine (integrable_prod_iff' hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · exact ((integrable_isotropicGaussianPDF t).comp_sub_right x).const_mul (‖x - c‖ ^ 2)
  · have hnorm : (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫ y : EuclideanSpace ℝ (Fin n), ‖‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x)‖) =
        fun x ↦ ‖x - c‖ ^ 2 := by
      funext x
      have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦
          ‖‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x)‖) =
          fun y ↦ ‖x - c‖ ^ 2 * isotropicGaussianPDF t (y - x) :=
        funext fun y ↦
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg t (y - x)))
      rw [hpt, integral_const_mul, integral_sub_right_eq_self (isotropicGaussianPDF t) x,
        integral_isotropicGaussianPDF ht, mul_one]
    rw [hnorm]
    exact (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_id.sub aestronglyMeasurable_const)).mp (hX.sub (memLp_const c))

/-- The law of the AWGN channel output `Y = X + Z`, where `X` and `Z` are independent and `Z` has
isotropic Gaussian density `isotropicGaussianPDF t` (`t > 0`), equals
`awgnOutputMeasure (P.map X) t`. -/
theorem map_add_eq_awgnOutputMeasure {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hIndep : IndepFun X Z P) {t : ℝ}
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    P.map (X + Z) = awgnOutputMeasure (P.map X) t := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  ext B hB
  have hcomp : (X + Z : Ω → EuclideanSpace ℝ (Fin n)) =
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) ∘
        fun ω ↦ (X ω, Z ω) := rfl
  have hprod_map : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hZ_meas.aemeasurable).mp hIndep
  rw [hcomp, ← Measure.map_map measurable_add (hX_meas.prodMk hZ_meas), hprod_map,
    Measure.map_apply measurable_add hB, Measure.prod_apply (measurable_add hB),
    awgnOutputMeasure_def, withDensity_apply _ hB]
  have hinner (x : EuclideanSpace ℝ (Fin n)) :
      (P.map Z) (Prod.mk x ⁻¹' ((fun p : EuclideanSpace ℝ (Fin n) × _ ↦ p.1 + p.2) ⁻¹' B)) =
        ∫⁻ y in B, ENNReal.ofReal (isotropicGaussianPDF t (y - x)) ∂volume := by
    have hpre : Prod.mk x ⁻¹' ((fun p : EuclideanSpace ℝ (Fin n) × _ ↦ p.1 + p.2) ⁻¹' B) =
        (fun z ↦ x + z) ⁻¹' B := rfl
    rw [hpre, hZ_law, withDensity_apply _ (measurable_const_add x hB),
      ← lintegral_indicator (measurable_const_add x hB), ← lintegral_indicator hB]
    have hshift :
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          ((fun w ↦ x + w) ⁻¹' B).indicator (fun w ↦ ENNReal.ofReal (isotropicGaussianPDF t w))
            z) =
        fun z ↦ (fun y ↦ B.indicator (fun u ↦ ENNReal.ofReal (isotropicGaussianPDF t (u - x))) y)
          (z + x) := by
      funext z
      by_cases hz : x + z ∈ B
      · have hz' : z + x ∈ B := by rwa [add_comm]
        simp [Set.indicator_of_mem, hz, hz']
      · have hz' : z + x ∉ B := by rwa [add_comm]
        simp [Set.indicator_of_notMem, hz, hz']
    rw [hshift, lintegral_add_right_eq_self
      (fun y ↦ B.indicator (fun u ↦ ENNReal.ofReal (isotropicGaussianPDF t (u - x))) y) x]
  simp_rw [hinner]
  have hmeas_kern : Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (isotropicGaussianPDF t (p.2 - p.1))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.measurable.comp
        (measurable_snd.sub measurable_fst))
  rw [lintegral_lintegral_swap hmeas_kern.aemeasurable]
  refine setLIntegral_congr_fun hB (fun y _ ↦ ?_)
  rw [awgnMarginalPDF_apply, ofReal_integral_eq_lintegral_ofReal
    (integrable_isotropicGaussianPDF_sub (P.map X) t y)
    (ae_of_all _ fun x ↦ isotropicGaussianPDF_nonneg t (y - x))]

private lemma integrable_awgnPosteriorMean_comp_add {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hIndep : IndepFun X Z P) (hX : MemLp X 2 P) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    Integrable (fun ω ↦ awgnPosteriorMean (P.map X) t ((X + Z) ω)) P := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hX_map : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mpr hX
  have hmapY : P.map (X + Z) = awgnOutputMeasure (P.map X) t :=
    map_add_eq_awgnOutputMeasure hX_meas hZ_meas hIndep hZ_law
  have hpost_cont : Continuous (awgnPosteriorMean (P.map X) t) :=
    continuous_awgnPosteriorMean (P.map X) ht
  have hsq_int : Integrable
      (fun y ↦ ‖awgnPosteriorMean (P.map X) t y‖ ^ 2 * awgnMarginalPDF (P.map X) t y) volume := by
    have hprod := integrable_prod_norm_sub_const_sq_mul_isotropicGaussianPDF (P.map X) hX_map ht 0
    refine hprod.integral_prod_left.mono'
      ((hpost_cont.norm.pow 2).mul (continuous_awgnMarginalPDF (P.map X) t)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (awgnMarginalPDF_nonneg (P.map X) t y))]
    have hpy := integral_norm_sub_sq_mul_isotropicGaussianPDF_eq (P.map X) ht y 0
    simp only [sub_zero] at hpy ⊢
    rw [hpy]
    exact le_add_of_nonneg_left (awgnPointwiseMMSE_nonneg (P.map X) t y)
  have hmemLp_out : MemLp (awgnPosteriorMean (P.map X) t) 2 (awgnOutputMeasure (P.map X) t) := by
    rw [memLp_two_iff_integrable_sq_norm hpost_cont.aestronglyMeasurable,
      integrable_awgnOutputMeasure_iff]
    exact hsq_int
  have hmemLp_comp : MemLp (fun ω ↦ awgnPosteriorMean (P.map X) t ((X + Z) ω)) 2 P := by
    refine (memLp_map_measure_iff (f := X + Z) (g := awgnPosteriorMean (P.map X) t) ?_
      (hX_meas.add hZ_meas).aemeasurable).mp ?_
    · exact hpost_cont.aestronglyMeasurable
    · rw [hmapY]
      exact hmemLp_out
  exact hmemLp_comp.integrable one_le_two

/-- **Random-variable conditional-expectation identification for the AWGN posterior mean**:
for independent `X, Z : Ω → ℝ^n` with `X ∈ L²(P)` and `Z ∼ N(0, t I_n)` (`t > 0`), letting
`Y = X + Z`, the posterior mean function evaluated at `Y` is a version of the conditional
expectation `P[X | σ(Y)]`. -/
theorem awgnPosteriorMean_comp_eq_condExp {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hIndep : IndepFun X Z P) (hX : MemLp X 2 P) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    (fun ω ↦ awgnPosteriorMean (P.map X) t ((X + Z) ω)) =ᵐ[P]
      P[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap (X + Z)] := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  have hY_meas : Measurable (X + Z) := hX_meas.add hZ_meas
  have hm : (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap (X + Z) ≤ m₀ :=
    hY_meas.comap_le
  have hmapY : P.map (X + Z) = awgnOutputMeasure (P.map X) t :=
    map_add_eq_awgnOutputMeasure hX_meas hZ_meas hIndep hZ_law
  have hpost_cont : Continuous (awgnPosteriorMean (P.map X) t) :=
    continuous_awgnPosteriorMean (P.map X) ht
  have hint_post : Integrable (fun ω ↦ awgnPosteriorMean (P.map X) t ((X + Z) ω)) P :=
    integrable_awgnPosteriorMean_comp_add hX_meas hZ_meas hIndep hX ht hZ_law
  have hX_map : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX_meas.aemeasurable).mpr hX
  have hX_map_int : Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (P.map X) := hX_map.integrable one_le_two
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hX.integrable one_le_two)
    (fun s _ _ ↦ hint_post.integrableOn) (fun s hs _ ↦ ?_) ?_
  · rcases hs with ⟨B, hB, rfl⟩
    have hlhs : ∫ ω in (X + Z) ⁻¹' B, awgnPosteriorMean (P.map X) t ((X + Z) ω) ∂P =
        ∫ y in B, ∫ x, isotropicGaussianPDF t (y - x) • x ∂(P.map X) := by
      rw [← setIntegral_map hB hpost_cont.aestronglyMeasurable hY_meas.aemeasurable, hmapY,
        awgnOutputMeasure_def, restrict_withDensity hB,
        integral_withDensity_eq_integral_toReal_smul
          ((continuous_awgnMarginalPDF (P.map X) t).measurable.ennreal_ofReal)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun hB fun y _ ↦ ?_
      rw [ENNReal.toReal_ofReal (awgnMarginalPDF_nonneg (P.map X) t y),
        awgnPosteriorMean_apply, smul_inv_smul₀ (awgnMarginalPDF_pos (P.map X) ht y).ne']
    have hrhs : ∫ ω in (X + Z) ⁻¹' B, X ω ∂P =
        ∫ y in B, ∫ x, isotropicGaussianPDF t (y - x) • x ∂(P.map X) := by
      have hprod_map : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) :=
        (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hZ_meas.aemeasurable).mp hIndep
      have hpre_eq : (X + Z) ⁻¹' B =
          (fun ω ↦ (X ω, Z ω)) ⁻¹' ((fun p : EuclideanSpace ℝ (Fin n) × _ ↦ p.1 + p.2) ⁻¹' B) :=
        rfl
      rw [hpre_eq,
        ← setIntegral_map (measurable_add hB) continuous_fst.aestronglyMeasurable
          (hX_meas.prodMk hZ_meas).aemeasurable,
        hprod_map, ← integral_indicator (measurable_add hB)]
      have hint_fst : Integrable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1)
          ((P.map X).prod (P.map Z)) :=
        hX_map_int.comp_fst (P.map Z)
      rw [integral_prod _ (hint_fst.indicator (measurable_add hB))]
      have hinner (x : EuclideanSpace ℝ (Fin n)) :
          ∫ z, ((fun p : EuclideanSpace ℝ (Fin n) × _ ↦ p.1 + p.2) ⁻¹' B).indicator
              (fun p ↦ p.1) (x, z) ∂(P.map Z) =
            ∫ y, B.indicator (fun y ↦ isotropicGaussianPDF t (y - x) • x) y := by
        rw [hZ_law, integral_withDensity_eq_integral_toReal_smul
          ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.measurable.ennreal_ofReal)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        have hrew : (fun z : EuclideanSpace ℝ (Fin n) ↦
            (ENNReal.ofReal (isotropicGaussianPDF t z)).toReal •
              ((fun p : EuclideanSpace ℝ (Fin n) × _ ↦ p.1 + p.2) ⁻¹' B).indicator
                (fun p ↦ p.1) (x, z)) =
            fun z ↦ (fun y ↦ B.indicator (fun u ↦ isotropicGaussianPDF t (u - x) • x) y)
              (z + x) := by
          funext z
          rw [ENNReal.toReal_ofReal (isotropicGaussianPDF_nonneg t z)]
          by_cases hz : x + z ∈ B
          · have hz' : z + x ∈ B := by rwa [add_comm]
            simp [Set.indicator_of_mem, hz, hz']
          · have hz' : z + x ∉ B := by rwa [add_comm]
            simp [Set.indicator_of_notMem, hz, hz']
        rw [hrew, integral_add_right_eq_self
          (fun y ↦ B.indicator (fun u ↦ isotropicGaussianPDF t (u - x) • x) y) x]
      simp_rw [hinner]
      have hint_kern : Integrable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            isotropicGaussianPDF t (p.2 - p.1) • p.1) ((P.map X).prod volume) := by
        have hcont : Continuous
            (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
              isotropicGaussianPDF t (p.2 - p.1) • p.1) :=
          ((contDiff_isotropicGaussianPDF t (k := ⊤)).continuous.comp
            (continuous_snd.sub continuous_fst)).smul continuous_fst
        refine (integrable_prod_iff hcont.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
        · exact ((integrable_isotropicGaussianPDF t).comp_sub_right x).smul_const x
        · have hnorm : (fun x : EuclideanSpace ℝ (Fin n) ↦
              ∫ y : EuclideanSpace ℝ (Fin n), ‖isotropicGaussianPDF t (y - x) • x‖) =
              fun x ↦ ‖x‖ := by
            funext x
            have hpt : (fun y : EuclideanSpace ℝ (Fin n) ↦
                ‖isotropicGaussianPDF t (y - x) • x‖) =
                fun y ↦ isotropicGaussianPDF t (y - x) * ‖x‖ :=
              funext fun y ↦ by
                rw [norm_smul, Real.norm_of_nonneg (isotropicGaussianPDF_nonneg t (y - x))]
            rw [hpt, integral_mul_const, integral_sub_right_eq_self (isotropicGaussianPDF t) x,
              integral_isotropicGaussianPDF ht, one_mul]
          rw [hnorm]
          exact hX_map_int.norm
      have hint_ind : Integrable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            B.indicator (fun y ↦ isotropicGaussianPDF t (y - p.1) • p.1) p.2)
          ((P.map X).prod volume) := by
        have hrew : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            B.indicator (fun y ↦ isotropicGaussianPDF t (y - p.1) • p.1) p.2) =
            (Set.univ ×ˢ B).indicator (fun p ↦ isotropicGaussianPDF t (p.2 - p.1) • p.1) := by
          funext p
          by_cases hp : p.2 ∈ B
          · simp [Set.indicator_of_mem, hp]
          · simp [Set.indicator_of_notMem, hp]
        rw [hrew]
        exact hint_kern.indicator (MeasurableSet.univ.prod hB)
      rw [integral_integral_swap hint_ind, ← integral_indicator hB]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ B
      · simp [Set.indicator_of_mem, hy]
      · simp [Set.indicator_of_notMem, hy]
    exact hlhs.trans hrhs.symm
  · exact (hpost_cont.measurable.stronglyMeasurable.comp_measurable
      (comap_measurable (X + Z))).aestronglyMeasurable

private lemma lintegral_awgnPointwiseMMSE_eq_lintegral_sub_postMean
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hIndep : IndepFun X Z P) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    ∫⁻ y, ENNReal.ofReal (awgnPointwiseMMSE (P.map X) t y) =
      ∫⁻ ω, ENNReal.ofReal (‖X ω - awgnPosteriorMean (P.map X) t ((X + Z) ω)‖ ^ 2) ∂P := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  have hpost_cont : Continuous (awgnPosteriorMean (P.map X) t) :=
    continuous_awgnPosteriorMean (P.map X) ht
  have hcont_g : Continuous (isotropicGaussianPDF (E := EuclideanSpace ℝ (Fin n)) t) :=
    (contDiff_isotropicGaussianPDF t (k := ⊤)).continuous
  have hmeas_err_enn : Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖p.1 - awgnPosteriorMean (P.map X) t (p.1 + p.2)‖ ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_fst.sub (hpost_cont.comp continuous_add)).norm.pow 2).measurable
  have hprod_map : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hZ_meas.aemeasurable).mp hIndep
  have hmap_lint :
      ∫⁻ ω, ENNReal.ofReal (‖X ω - awgnPosteriorMean (P.map X) t ((X + Z) ω)‖ ^ 2) ∂P =
      ∫⁻ p, ENNReal.ofReal (‖p.1 - awgnPosteriorMean (P.map X) t (p.1 + p.2)‖ ^ 2)
        ∂((P.map X).prod (P.map Z)) := by
    rw [← hprod_map, lintegral_map hmeas_err_enn (hX_meas.prodMk hZ_meas)]
    rfl
  rw [hmap_lint, lintegral_prod _ hmeas_err_enn.aemeasurable]
  have hinner (x : EuclideanSpace ℝ (Fin n)) :
      ∫⁻ z, ENNReal.ofReal (‖x - awgnPosteriorMean (P.map X) t (x + z)‖ ^ 2) ∂(P.map Z) =
        ∫⁻ y, ENNReal.ofReal (‖x - awgnPosteriorMean (P.map X) t y‖ ^ 2 *
          isotropicGaussianPDF t (y - x)) ∂volume := by
    have hmeas_z : Measurable
        (fun z : EuclideanSpace ℝ (Fin n) ↦
          ENNReal.ofReal (‖x - awgnPosteriorMean (P.map X) t (x + z)‖ ^ 2)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((continuous_const.sub (hpost_cont.comp (continuous_const.add continuous_id))).norm.pow
          2).measurable
    rw [hZ_law,
      lintegral_withDensity_eq_lintegral_mul _ hcont_g.measurable.ennreal_ofReal hmeas_z]
    have hrew : (fun z : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (isotropicGaussianPDF t z) *
          ENNReal.ofReal (‖x - awgnPosteriorMean (P.map X) t (x + z)‖ ^ 2)) =
        fun z ↦ (fun y ↦ ENNReal.ofReal (‖x - awgnPosteriorMean (P.map X) t y‖ ^ 2 *
          isotropicGaussianPDF t (y - x))) (z + x) := by
      funext z
      dsimp only
      rw [add_sub_cancel_right, add_comm z x,
        ← ENNReal.ofReal_mul (isotropicGaussianPDF_nonneg t z), mul_comm]
    simp only [Pi.mul_apply]
    rw [hrew, lintegral_add_right_eq_self
      (fun y ↦ ENNReal.ofReal (‖x - awgnPosteriorMean (P.map X) t y‖ ^ 2 *
        isotropicGaussianPDF t (y - x))) x]
  simp_rw [hinner]
  have hmeas_kern : Measurable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖p.1 - awgnPosteriorMean (P.map X) t p.2‖ ^ 2 *
          isotropicGaussianPDF t (p.2 - p.1))) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((((continuous_fst.sub (hpost_cont.comp continuous_snd)).norm.pow 2).mul
        (hcont_g.comp (continuous_snd.sub continuous_fst)))).measurable
  rw [lintegral_lintegral_swap hmeas_kern.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  rw [awgnPointwiseMMSE_apply, ofReal_integral_eq_lintegral_ofReal
    (integrable_norm_sub_sq_mul_isotropicGaussianPDF (P.map X) t y
      (awgnPosteriorMean (P.map X) t y))
    (ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg t (y - x)))]

/-- **Exact random-variable MMSE identity**: for independent `X, Z : Ω → ℝ^n` with `X ∈ L²(P)` and
`Z ∼ N(0, t I_n)` (`t > 0`), letting `Y = X + Z`, `awgnMMSE (P.map X) t` equals the conditional
expectation mean-square error `E[‖X - E[X | Y]‖²]`. -/
theorem awgnMMSE_eq_integral_sub_condExp_sq {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hIndep : IndepFun X Z P) (hX : MemLp X 2 P) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    awgnMMSE (P.map X) t =
      ∫ ω, ‖X ω - P[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
        (X + Z)] ω‖ ^ 2 ∂P := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  have hcond := awgnPosteriorMean_comp_eq_condExp hX_meas hZ_meas hIndep hX ht hZ_law
  have hpost_cont : Continuous (awgnPosteriorMean (P.map X) t) :=
    continuous_awgnPosteriorMean (P.map X) ht
  have hcongr :
      ∫ ω, ‖X ω - P[X | (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin n))).comap
        (X + Z)] ω‖ ^ 2 ∂P =
      ∫ ω, ‖X ω - awgnPosteriorMean (P.map X) t ((X + Z) ω)‖ ^ 2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hcond] with ω hω
    rw [hω]
  have hmeas_err_ω : Measurable
      (fun ω : Ω ↦ ‖X ω - awgnPosteriorMean (P.map X) t ((X + Z) ω)‖ ^ 2) :=
    (hX_meas.sub (hpost_cont.measurable.comp (hX_meas.add hZ_meas))).norm.pow_const 2
  have hlhs : awgnMMSE (P.map X) t =
      (∫⁻ y, ENNReal.ofReal (awgnPointwiseMMSE (P.map X) t y)).toReal := by
    rw [awgnMMSE_def, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (awgnPointwiseMMSE_nonneg (P.map X) t))
      (stronglyMeasurable_awgnPointwiseMMSE (P.map X) ht).aestronglyMeasurable]
  have hrhs : ∫ ω, ‖X ω - awgnPosteriorMean (P.map X) t ((X + Z) ω)‖ ^ 2 ∂P =
      (∫⁻ ω, ENNReal.ofReal (‖X ω - awgnPosteriorMean (P.map X) t ((X + Z) ω)‖ ^ 2) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      hmeas_err_ω.aestronglyMeasurable
  rw [hcongr, hlhs, hrhs,
    lintegral_awgnPointwiseMMSE_eq_lintegral_sub_postMean hX_meas hZ_meas hIndep ht hZ_law]

/-- Per-coordinate MMSE relation for all dimensions `n : ℕ`:
`ProbabilityTheory.mmseGiven P X (X + Z) = (1 / n) * awgnMMSE (P.map X) t`. -/
theorem mmseGiven_eq_awgnMMSE_div_dim {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hIndep : IndepFun X Z P) (hX : MemLp X 2 P) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    ProbabilityTheory.mmseGiven P X (X + Z) = (1 / (n : ℝ)) * awgnMMSE (P.map X) t := by
  rw [ProbabilityTheory.mmseGiven_def, ProbabilityTheory.mmse_def,
    awgnMMSE_eq_integral_sub_condExp_sq hX_meas hZ_meas hIndep hX ht hZ_law]

/-- Exact dimension-scaled bridge to `ProbabilityTheory.mmseGiven` for all `n : ℕ`:
`awgnMMSE (P.map X) t = n * ProbabilityTheory.mmseGiven P X (X + Z)`. -/
theorem awgnMMSE_eq_card_mul_mmseGiven {Ω : Type*} {m₀ : MeasurableSpace Ω} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hZ_meas : Measurable Z)
    (hIndep : IndepFun X Z P) (hX : MemLp X 2 P) {t : ℝ} (ht : 0 < t)
    (hZ_law : P.map Z = volume.withDensity fun z ↦ ENNReal.ofReal (isotropicGaussianPDF t z)) :
    awgnMMSE (P.map X) t = (n : ℝ) * ProbabilityTheory.mmseGiven P X (X + Z) := by
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, awgnMMSE_def, awgnPointwiseMMSE_apply]
    have hzero : ∀ x y : EuclideanSpace ℝ (Fin 0), x - y = 0 := fun x y ↦ Subsingleton.elim _ _
    simp [hzero]
  | succ k =>
    rw [mmseGiven_eq_awgnMMSE_div_dim hX_meas hZ_meas hIndep hX ht hZ_law]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hne]

end CondExpBridge

/-! ### 4. High-Noise Asymptotic MMSE Limit -/

section HighNoiseAsymptotics

private lemma isotropicGaussianPDF_one_eq_pow_mul_sq {n : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ε : EuclideanSpace ℝ (Fin n)) :
    isotropicGaussianPDF 1 ε = σ ^ n * isotropicGaussianPDF (σ ^ 2) (σ • ε) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [isotropicGaussianPDF_apply one_pos, isotropicGaussianPDF_apply hσ2,
    finrank_euclideanSpace_fin, norm_smul, Real.norm_of_nonneg hσ.le, mul_pow,
    show -(σ ^ 2 * ‖ε‖ ^ 2) / (2 * σ ^ 2) = -‖ε‖ ^ 2 / (2 * 1) by field_simp [hσ.ne'],
    mul_one, ← mul_assoc]
  congr 1
  rw [Real.mul_rpow (x := 2 * π) (y := σ ^ 2) (by positivity) (by positivity),
    ← Real.rpow_natCast σ n, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le,
    show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
    ← mul_assoc, mul_comm (σ ^ (n : ℝ)) ((2 * π) ^ (-(n : ℝ) / 2)),
    mul_assoc, ← Real.rpow_add hσ, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma rescaled_awgnPointwiseMMSE_eq {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    {t : ℝ} (ht : 0 < t) (u : EuclideanSpace ℝ (Fin n)) :
    let s := Real.sqrt t
    let m := ∫ z, z ∂μX
    s ^ n * awgnPointwiseMMSE μX t (s • u) =
      (∫ x, isotropicGaussianPDF 1 (u - s⁻¹ • x) * ‖x - m‖ ^ 2 ∂μX) -
        (∫ x, isotropicGaussianPDF 1 (u - s⁻¹ • x) ∂μX)⁻¹ *
          ‖∫ x, isotropicGaussianPDF 1 (u - s⁻¹ • x) • (x - m) ∂μX‖ ^ 2 := by
  intro s m
  have hs : 0 < s := Real.sqrt_pos.mpr ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  have hkern (x : EuclideanSpace ℝ (Fin n)) :
      s ^ n * isotropicGaussianPDF t (s • u - x) = isotropicGaussianPDF 1 (u - s⁻¹ • x) := by
    have hvec : s • (u - s⁻¹ • x) = s • u - x := by
      rw [smul_sub, smul_inv_smul₀ hs.ne']
    rw [isotropicGaussianPDF_one_eq_pow_mul_sq hs (u - s⁻¹ • x), hs2, hvec]
  have hA : ∫ x, isotropicGaussianPDF 1 (u - s⁻¹ • x) ∂μX =
      s ^ n * awgnMarginalPDF μX t (s • u) := by
    rw [awgnMarginalPDF_apply, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hkern x).symm)
  have hB : ∫ x, isotropicGaussianPDF 1 (u - s⁻¹ • x) • (x - m) ∂μX =
      (s ^ n * awgnMarginalPDF μX t (s • u)) • (awgnPosteriorMean μX t (s • u) - m) := by
    have hpos : awgnMarginalPDF μX t (s • u) ≠ 0 := (awgnMarginalPDF_pos μX ht (s • u)).ne'
    have hsub : ∫ x, isotropicGaussianPDF t (s • u - x) • (x - m) ∂μX =
        awgnMarginalPDF μX t (s • u) • (awgnPosteriorMean μX t (s • u) - m) := by
      have hrew : (fun x ↦ isotropicGaussianPDF t (s • u - x) • (x - m)) =
          fun x ↦ isotropicGaussianPDF t (s • u - x) • x -
            isotropicGaussianPDF t (s • u - x) • m :=
        funext fun x ↦ smul_sub _ _ _
      rw [hrew, integral_sub (integrable_isotropicGaussianPDF_smul_id μX t (s • u))
          ((integrable_isotropicGaussianPDF_sub μX t (s • u)).smul_const m),
        integral_smul_const, smul_sub, awgnPosteriorMean_apply, smul_inv_smul₀ hpos,
        ← awgnMarginalPDF_apply]
    have hrew2 : (fun x ↦ isotropicGaussianPDF 1 (u - s⁻¹ • x) • (x - m)) =
        fun x ↦ s ^ n • (isotropicGaussianPDF t (s • u - x) • (x - m)) :=
      funext fun x ↦ by rw [← hkern x, mul_smul]
    rw [hrew2, integral_smul, hsub, mul_smul]
  have hg : ∫ x, isotropicGaussianPDF 1 (u - s⁻¹ • x) * ‖x - m‖ ^ 2 ∂μX =
      s ^ n * ∫ x, ‖x - m‖ ^ 2 * isotropicGaussianPDF t (s • u - x) ∂μX := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← hkern x]; ring
  have hp_pos : 0 < awgnMarginalPDF μX t (s • u) := awgnMarginalPDF_pos μX ht (s • u)
  have hsn_pos : 0 < s ^ n := pow_pos hs n
  have hA_pos : 0 < s ^ n * awgnMarginalPDF μX t (s • u) := mul_pos hsn_pos hp_pos
  rw [hg, hA, hB, integral_norm_sub_sq_mul_isotropicGaussianPDF_eq μX ht (s • u) m,
    norm_smul, Real.norm_of_nonneg hA_pos.le, mul_pow]
  field_simp [hA_pos.ne']
  ring

private lemma tendsto_rescaled_awgnPointwiseMMSE {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) (u : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ ↦ (Real.sqrt t) ^ n * awgnPointwiseMMSE μX t (Real.sqrt t • u))
      atTop (nhds (isotropicGaussianPDF 1 u * (TauCeti.covMatrix μX).trace)) := by
  set m := ∫ z, z ∂μX
  have hX_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) μX :=
    hX.integrable one_le_two
  have hsub_int : Integrable (fun x ↦ x - m) μX := hX_int.sub (integrable_const m)
  have hsq_int : Integrable (fun x ↦ ‖x - m‖ ^ 2) μX :=
    (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_id.sub aestronglyMeasurable_const)).mp (hX.sub (memLp_const m))
  have hcont_g : Continuous (isotropicGaussianPDF (E := EuclideanSpace ℝ (Fin n)) 1) :=
    (contDiff_isotropicGaussianPDF 1 (k := ⊤)).continuous
  have hcont_gt (t : ℝ) :
      Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
        isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x)) :=
    hcont_g.comp (continuous_const.sub (continuous_const_smul (Real.sqrt t)⁻¹))
  have hinv_sqrt : Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop)
  have hgauss_tendsto (x : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun t : ℝ ↦ isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x))
        atTop (nhds (isotropicGaussianPDF 1 u)) := by
    have harg : Tendsto (fun t : ℝ ↦ u - (Real.sqrt t)⁻¹ • x) atTop (nhds u) := by
      simpa using tendsto_const_nhds.sub (hinv_sqrt.smul_const x)
    exact (hcont_g.tendsto u).comp harg
  set C : ℝ := (2 * π * 1) ^ (-(n : ℝ) / 2)
  have hC_bound (z : EuclideanSpace ℝ (Fin n)) : isotropicGaussianPDF 1 z ≤ C := by
    simpa [C, finrank_euclideanSpace_fin] using isotropicGaussianPDF_le one_pos z
  have hA_tendsto :
      Tendsto (fun t : ℝ ↦ ∫ x, isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x) ∂μX)
        atTop (nhds (isotropicGaussianPDF 1 u)) := by
    have hlim : ∫ _ : EuclideanSpace ℝ (Fin n), isotropicGaussianPDF 1 u ∂μX =
        isotropicGaussianPDF 1 u := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hlim]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (Filter.Eventually.of_forall fun t ↦ (hcont_gt t).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (isotropicGaussianPDF_nonneg 1 _)]
        exact hC_bound _)
      (integrable_const C) (ae_of_all _ hgauss_tendsto)
  have hB_tendsto :
      Tendsto (fun t : ℝ ↦ ∫ x, isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x) • (x - m) ∂μX)
        atTop (nhds 0) := by
    have hmean_zero : ∫ x, (x - m) ∂μX = 0 := by
      rw [integral_sub hX_int (integrable_const m), integral_const, probReal_univ, one_smul,
        sub_self]
    have hlim : ∫ x, isotropicGaussianPDF 1 u • (x - m) ∂μX = 0 := by
      rw [integral_smul, hmean_zero, smul_zero]
    rw [← hlim]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ C * ‖x - m‖)
      (Filter.Eventually.of_forall fun t ↦
        ((hcont_gt t).smul (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (isotropicGaussianPDF_nonneg 1 _)]
        exact mul_le_mul_of_nonneg_right (hC_bound _) (norm_nonneg _))
      (hsub_int.norm.const_mul C)
      (ae_of_all _ fun x ↦ (hgauss_tendsto x).smul_const (x - m))
  have hg_tendsto :
      Tendsto (fun t : ℝ ↦ ∫ x, isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x) * ‖x - m‖ ^ 2 ∂μX)
        atTop (nhds (isotropicGaussianPDF 1 u * (TauCeti.covMatrix μX).trace)) := by
    have hlim : ∫ x, isotropicGaussianPDF 1 u * ‖x - m‖ ^ 2 ∂μX =
        isotropicGaussianPDF 1 u * (TauCeti.covMatrix μX).trace := by
      rw [integral_const_mul, integral_norm_sub_mean_sq_eq_trace_covMatrix μX hX]
    rw [← hlim]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ C * ‖x - m‖ ^ 2)
      (Filter.Eventually.of_forall fun t ↦
        ((hcont_gt t).mul ((continuous_id.sub continuous_const).norm.pow 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (isotropicGaussianPDF_nonneg 1 _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hC_bound _) (sq_nonneg _))
      (hsq_int.const_mul C)
      (ae_of_all _ fun x ↦ (hgauss_tendsto x).mul_const (‖x - m‖ ^ 2))
  have hf_tendsto :
      Tendsto (fun t : ℝ ↦
        (∫ x, isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x) ∂μX)⁻¹ *
          ‖∫ x, isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x) • (x - m) ∂μX‖ ^ 2)
        atTop (nhds 0) := by
    have hzero : (isotropicGaussianPDF 1 u)⁻¹ * ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 = 0 := by
      simp
    rw [← hzero]
    exact (hA_tendsto.inv₀ (isotropicGaussianPDF_pos one_pos u).ne').mul
      ((hB_tendsto.norm).pow 2)
  have hsub_tendsto :
      Tendsto (fun t : ℝ ↦
        (∫ x, isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x) * ‖x - m‖ ^ 2 ∂μX) -
          (∫ x, isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x) ∂μX)⁻¹ *
            ‖∫ x, isotropicGaussianPDF 1 (u - (Real.sqrt t)⁻¹ • x) • (x - m) ∂μX‖ ^ 2)
        atTop (nhds (isotropicGaussianPDF 1 u * (TauCeti.covMatrix μX).trace)) := by
    simpa using hg_tendsto.sub hf_tendsto
  refine hsub_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (rescaled_awgnPointwiseMMSE_eq μX ht u).symm

/-- **Asymptotic high-noise MMSE limit**: for every square-integrable Borel probability measure
`μ_X` on `EuclideanSpace ℝ (Fin n)`, as the AWGN noise variance `t → ∞`, the minimum mean-square
error converges to the trace of the prior covariance matrix:
`awgnMMSE μ_X t → (TauCeti.covMatrix μ_X).trace`. -/
theorem tendsto_awgnMMSE_atTop {n : ℕ}
    (μX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μX]
    (hX : MemLp id 2 μX) :
    Tendsto (awgnMMSE μX) atTop (nhds (TauCeti.covMatrix μX).trace) := by
  set V := (TauCeti.covMatrix μX).trace
  have hV_nonneg : 0 ≤ V := by
    dsimp only [V]
    rw [← integral_norm_sub_mean_sq_eq_trace_covMatrix μX hX]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  refine tendsto_of_seq_tendsto fun seq hseq ↦ ?_
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k u ↦
    ENNReal.ofReal ((Real.sqrt (seq k)) ^ n * awgnPointwiseMMSE μX (seq k) (Real.sqrt (seq k) • u))
  have hF_meas (k : ℕ) : Measurable (F k) := by
    by_cases hk : 0 < seq k
    · exact ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.mul ((stronglyMeasurable_awgnPointwiseMMSE μX hk).measurable.comp
          (measurable_const_smul (Real.sqrt (seq k)))))
    · have h0 : F k = fun _ ↦ 0 := by
        funext u
        dsimp only [F]
        have hp : awgnPointwiseMMSE μX (seq k) (Real.sqrt (seq k) • u) = 0 := by
          simp [isotropicGaussianPDF_of_nonpos (le_of_not_gt hk)]
        rw [hp, mul_zero, ENNReal.ofReal_zero]
      rw [h0]
      exact measurable_const
  have hF_pt (u : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun k ↦ F k u) atTop (nhds (ENNReal.ofReal (isotropicGaussianPDF 1 u * V))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_rescaled_awgnPointwiseMMSE μX hX u).comp hseq)
  have hF_liminf (u : EuclideanSpace ℝ (Fin n)) :
      liminf (fun k ↦ F k u) atTop = ENNReal.ofReal (isotropicGaussianPDF 1 u * V) :=
    (hF_pt u).liminf_eq
  have hfatou : ENNReal.ofReal V ≤ liminf (fun k ↦ ∫⁻ u, F k u) atTop := by
    have hV_lint :
        ∫⁻ u : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (isotropicGaussianPDF 1 u * V) =
          ENNReal.ofReal V := by
      rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrable_isotropicGaussianPDF 1).mul_const V)
          (ae_of_all _ fun u ↦ mul_nonneg (isotropicGaussianPDF_nonneg 1 u) hV_nonneg),
        integral_mul_const, integral_isotropicGaussianPDF one_pos, one_mul]
    rw [← hV_lint]
    calc ∫⁻ u, ENNReal.ofReal (isotropicGaussianPDF 1 u * V)
        = ∫⁻ u, liminf (fun k ↦ F k u) atTop := lintegral_congr fun u ↦ (hF_liminf u).symm
      _ ≤ liminf (fun k ↦ ∫⁻ u, F k u) atTop := lintegral_liminf_le hF_meas
  have hlint_eq : ∀ᶠ k in atTop, ∫⁻ u, F k u = ENNReal.ofReal (awgnMMSE μX (seq k)) := by
    filter_upwards [hseq.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    have hs : 0 < Real.sqrt (seq k) := Real.sqrt_pos.mpr hk
    have hint_k : Integrable
        (fun u ↦ (Real.sqrt (seq k)) ^ n * awgnPointwiseMMSE μX (seq k) (Real.sqrt (seq k) • u))
        volume := by
      have hcomp := (integrable_awgnPointwiseMMSE μX (seq k)).comp_smul hs.ne'
      exact hcomp.const_mul ((Real.sqrt (seq k)) ^ n)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k
        (ae_of_all _ fun u ↦ mul_nonneg (pow_nonneg hs.le n) (awgnPointwiseMMSE_nonneg _ _ _)),
      integral_const_mul, Measure.integral_comp_smul_of_nonneg volume
        (awgnPointwiseMMSE μX (seq k)) (Real.sqrt (seq k)) (hR := hs.le),
      finrank_euclideanSpace_fin, smul_eq_mul,
      mul_inv_cancel_left₀ (pow_ne_zero n hs.ne'), awgnMMSE_def]
  have hle_liminf : ENNReal.ofReal V ≤
      liminf (fun k ↦ ENNReal.ofReal (awgnMMSE μX (seq k))) atTop := by
    rwa [liminf_congr hlint_eq] at hfatou
  have hlimsup_le :
      limsup (fun k ↦ ENNReal.ofReal (awgnMMSE μX (seq k))) atTop ≤ ENNReal.ofReal V := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hseq.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    exact ENNReal.ofReal_le_ofReal (awgnMMSE_le_trace_covMatrix μX hX hk)
  have hofReal_tendsto :
      Tendsto (fun k ↦ ENNReal.ofReal (awgnMMSE μX (seq k))) atTop (nhds (ENNReal.ofReal V)) :=
    tendsto_of_le_liminf_of_limsup_le hle_liminf hlimsup_le
  have htoReal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hofReal_tendsto
  rw [ENNReal.toReal_ofReal hV_nonneg] at htoReal
  refine htoReal.congr fun k ↦ ?_
  exact ENNReal.toReal_ofReal (awgnMMSE_nonneg μX (seq k))

end HighNoiseAsymptotics

end Papers.arxiv_2510_05496
