module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The generalized Marshall-Olkin Lomax distribution with applications to AIDS and COVID-19
   data", arXiv:2510.13605v1, https://arxiv.org/abs/2510.13605. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.CompetingRisks
public import Papers.arxiv_2510_13605.Model
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Closed-Form Quantile Function, Shape Measures, and Censored Simulation for GMOL

This module formalizes Section 3.2 (`Quantile function`) and the inverse-transform censored
simulation mechanism of Section 5 (`Simulations`) from Ferreira and Cordeiro
(`arXiv:2510.13605v1`) under standard Lean axioms:

1. **GMO unit-interval inverse**: `gmoInv`, extending the quadratic root for `lam ≠ 1`
   continuously to the `lam = 1` linear limit (`tendsto_gmoInv_lam_one`), proving open
   unit-interval invariance (`gmoInv_mem_Ioo`), mutual inverse identities with `gmoDistortion`
   (`gmoDistortion_gmoInv`, `gmoInv_gmoDistortion`), exact coincidence with
   `ProbabilityTheory.distortionQuantile` (`distortionQuantile_gmoDistortion`), and continuity on
   `Set.Ioo 0 1`.
2. **Closed-form GMOL quantile function and canonical measure bridges**: `gmolQuantileFormula`
   matching the source quadratic formula for `lam ≠ 1` (`gmolQuantileFormula_of_lam_ne_one`),
   positivity, mutual inverse laws with `gmolCdf` (`gmolCdf_gmolQuantileFormula`,
   `gmolQuantileFormula_gmolCdf`), strict monotonicity and continuity on `Set.Ioo 0 1`, exact
   equality with `(gmolMeasure α lam τ β).quantile` on `(0, 1)` (`quantile_gmolMeasure_eq_formula`),
   and inverse-transform sampling (`map_gmolQuantileFormula_volume_Ioo`).
3. **Bowley skewness and Moors kurtosis**: quantile-based skewness (`bowleySkewness`) and octile
   kurtosis (`moorsKurtosis`) evaluated explicitly on `gmolMeasure α lam τ β` together with the
   sharp bounds `bowleySkewness (gmolMeasure α lam τ β) ∈ Set.Ioo (-1) 1` and
   `0 < moorsKurtosis (gmolMeasure α lam τ β)`.
4. **Censored regression simulation mechanism**: systematic regression parameter links
   `simScaleParam` and `simShapeParam`, inverse-transform `gmolMeasure` law generation from a
   `Uniform(0, 1)` variate (`hasLaw_gmolQuantileFormula_of_hasLaw_volume_Ioo`,
   `hasLaw_gmolQuantileFormula_of_hasLaw_uniformMeasure`), right-censored indicator bridge
   `simEventIndicator` to `ProbabilityTheory.eventIndicator`, observed product survival law
   `survivalFun_map_censoredTime_gmol`, explicit `Uniform(0, b)` censoring specialization, and a
   joint intended-domain non-vacuity witness for the regression simulation design.

## Main declarations

* `Papers.«arxiv-2510.13605».gmoInv`, `Papers.«arxiv-2510.13605».gmoInv_mem_Ioo`,
  `Papers.«arxiv-2510.13605».gmoDistortion_gmoInv`,
  `Papers.«arxiv-2510.13605».gmoInv_gmoDistortion`,
  `Papers.«arxiv-2510.13605».tendsto_gmoInv_lam_one`: inverse of the GMO rational distortion.
* `Papers.«arxiv-2510.13605».gmolQuantileFormula`,
  `Papers.«arxiv-2510.13605».gmolQuantileFormula_of_lam_ne_one`,
  `Papers.«arxiv-2510.13605».gmolCdf_gmolQuantileFormula`,
  `Papers.«arxiv-2510.13605».gmolQuantileFormula_gmolCdf`,
  `Papers.«arxiv-2510.13605».quantile_gmolMeasure_eq_formula`,
  `Papers.«arxiv-2510.13605».map_gmolQuantileFormula_volume_Ioo`: closed-form GMOL quantile and
  inverse-transform sampling.
* `Papers.«arxiv-2510.13605».bowleySkewness`, `Papers.«arxiv-2510.13605».moorsKurtosis`,
  `Papers.«arxiv-2510.13605».bowleySkewness_gmolMeasure_mem_Ioo`,
  `Papers.«arxiv-2510.13605».moorsKurtosis_gmolMeasure_pos`: Bowley skewness and Moors kurtosis.
* `Papers.«arxiv-2510.13605».simScaleParam`, `Papers.«arxiv-2510.13605».simShapeParam`,
  `Papers.«arxiv-2510.13605».simEventIndicator`,
  `Papers.«arxiv-2510.13605».hasLaw_gmolQuantileFormula_of_hasLaw_volume_Ioo`,
  `Papers.«arxiv-2510.13605».survivalFun_map_censoredTime_gmol`,
  `Papers.«arxiv-2510.13605».uncensoredSubdist_sim_eq_intervalIntegral`,
  `Papers.«arxiv-2510.13605».measureReal_simEventIndicator_eq_intervalIntegral`,
  `Papers.«arxiv-2510.13605».gmol_quantile_simulation_nonvacuity`: three-step censored simulation
  mechanism and joint intended-domain non-vacuity witness.

## Source correspondence

Cited from `GMOL.tex` (`arXiv:2510.13605v1`):
* Section 3.2, `\label{GMOLqf}` (lines 180–185): `gmoInv`, `gmoInv_mem_Ioo`,
  `gmoDistortion_gmoInv`, `gmoInv_gmoDistortion`, `tendsto_gmoInv_lam_one`,
  `gmolQuantileFormula`, `gmolQuantileFormula_of_lam_ne_one`, `gmolQuantileFormula_pos`,
  `gmolCdf_gmolQuantileFormula`, `gmolQuantileFormula_gmolCdf`,
  `strictMonoOn_gmolQuantileFormula`, `continuousOn_gmolQuantileFormula`,
  `quantile_gmolMeasure_eq_formula`, `map_gmolQuantileFormula_volume_Ioo`.
* Section 3.2, Bowley skewness and Moors kurtosis (lines 186–188): `bowleySkewness`,
  `moorsKurtosis`, `bowleySkewness_gmolMeasure`, `moorsKurtosis_gmolMeasure`,
  `bowleySkewness_gmolMeasure_mem_Ioo`, `moorsKurtosis_gmolMeasure_pos`.
* Section 5, simulation data-generation steps 1–3 (lines 358–365): `simScaleParam`,
  `simShapeParam`, `hasLaw_gmolQuantileFormula_of_hasLaw_volume_Ioo`,
  `hasLaw_gmolQuantileFormula_of_hasLaw_uniformMeasure`, `simEventIndicator`,
  `simEventIndicator_eq_ite_eventIndicator`, `survivalFun_map_censoredTime_gmol`,
  `survivalFun_map_censoredTime_gmol_of_hasLaw_uniform`,
  `uncensoredSubdist_sim_eq_intervalIntegral`,
  `measureReal_simEventIndicator_eq_intervalIntegral`,
  `gmol_quantile_simulation_nonvacuity`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2510_13605

/-! ### 1. Generalized Marshall–Olkin unit-interval inverse -/

section GmoInverse

/-- Unit-interval inverse of the generalized Marshall–Olkin distortion `gmoDistortion α lam`,
taking the continuous linear limit `α * u / (1 - (1 - α) * u)` at `lam = 1` and the positive
quadratic root for `lam ≠ 1`. -/
def gmoInv (α lam u : ℝ) : ℝ :=
  if lam = 1 then
    α * u / (1 - (1 - α) * u)
  else
    ((1 - α) * u - lam + √((lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u)) /
      (2 * (1 - lam))

/-- Definitional unfolding of `gmoInv`. -/
theorem gmoInv_def (α lam u : ℝ) :
    gmoInv α lam u =
      if lam = 1 then
        α * u / (1 - (1 - α) * u)
      else
        ((1 - α) * u - lam + √((lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u)) /
          (2 * (1 - lam)) := by
  rfl

/-- Evaluation of `gmoInv` at the Marshall–Olkin boundary `lam = 1`. -/
@[simp, grind =]
theorem gmoInv_one (α u : ℝ) : gmoInv α 1 u = α * u / (1 - (1 - α) * u) := by
  rw [gmoInv_def, ite_eq_left rfl]

/-- Evaluation of `gmoInv` away from `lam = 1`. -/
theorem gmoInv_of_ne_one {lam : ℝ} (hlam : lam ≠ 1) (α u : ℝ) :
    gmoInv α lam u =
      ((1 - α) * u - lam + √((lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u)) /
        (2 * (1 - lam)) := by
  rw [gmoInv_def, ite_eq_right hlam]

/-- Baseline Lomax reduction `gmoInv 1 1 u = u`. -/
theorem gmoInv_one_one (u : ℝ) : gmoInv 1 1 u = u := by
  rw [gmoInv_one]
  ring

/-- Transmuted reduction of `gmoInv` at `α = 1` and `lam ≠ 1`. -/
theorem gmoInv_alpha_one_of_ne_one {lam : ℝ} (hlam : lam ≠ 1) (u : ℝ) :
    gmoInv 1 lam u = (-lam + √(lam ^ 2 + 4 * (1 - lam) * u)) / (2 * (1 - lam)) := by
  rw [gmoInv_of_ne_one hlam]
  ring_nf

/-- Lower boundary evaluation `gmoInv α lam 0 = 0` for `lam ≥ 0`. -/
@[simp, grind =]
theorem gmoInv_zero {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ) : gmoInv α lam 0 = 0 := by
  by_cases hlam1 : lam = 1
  · subst hlam1; simp [gmoInv_one]
  · rw [gmoInv_of_ne_one hlam1]
    simp [Real.sqrt_sq hlam]

/-- Upper boundary evaluation `gmoInv α lam 1 = 1` for `α ∈ (0, 1]` and `lam ∈ [0, 1]`. -/
@[simp, grind =]
theorem gmoInv_apply_one {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) :
    gmoInv α lam 1 = 1 := by
  by_cases hlam1 : lam = 1
  · subst hlam1; rw [gmoInv_one, mul_one, mul_one, sub_sub_cancel, div_self hα.1.ne']
  · have hpos : 0 < 1 + α - lam := by linarith [hα.1, hlam.2]
    have hsq : (lam - (1 - α) * 1) ^ 2 + 4 * α * (1 - lam) * 1 = (1 + α - lam) ^ 2 := by ring
    have h2 : 2 * (1 - lam) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hlam1))
    rw [gmoInv_of_ne_one hlam1, hsq, Real.sqrt_sq hpos.le]
    rw [show (1 - α) * 1 - lam + (1 + α - lam) = 2 * (1 - lam) by ring, div_self h2]

/-- Borel measurability of `gmoInv α lam` on `ℝ`. -/
@[fun_prop]
theorem measurable_gmoInv (α lam : ℝ) : Measurable (gmoInv α lam) := by
  rw [funext (gmoInv_def α lam)]
  by_cases hlam : lam = 1
  · simp only [hlam, ↓reduceIte]
    fun_prop
  · simp only [hlam, ↓reduceIte]
    fun_prop

private lemma one_sub_one_sub_mul_pos {α u : ℝ} (hα : α ∈ Set.Ioc 0 1) (hu : u ∈ Set.Ioo 0 1) :
    0 < 1 - (1 - α) * u := by
  have h1 : 0 ≤ (1 - α) * (1 - u) := mul_nonneg (sub_nonneg.mpr hα.2) (sub_pos.mpr hu.2).le
  nlinarith [hα.1, hu.1, hu.2]

private lemma gmo_disc_pos {α lam u : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam_lt : lam < 1)
    (hu : u ∈ Set.Ioo 0 1) :
    0 < (lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u := by
  have h4 : 0 < 4 * α * (1 - lam) * u := by
    positivity [hα.1, sub_pos.mpr hlam_lt, hu.1]
  linarith [sq_nonneg (lam - (1 - α) * u)]

/-- For `α ∈ (0, 1]`, `lam ∈ [0, 1]`, and `u ∈ (0, 1)`, `gmoInv α lam u` lies in `(0, 1)`. -/
theorem gmoInv_mem_Ioo {α lam u : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Ioo 0 1) :
    gmoInv α lam u ∈ Set.Ioo 0 1 := by
  by_cases hlam1 : lam = 1
  · subst hlam1
    rw [gmoInv_one]
    have hden := one_sub_one_sub_mul_pos hα hu
    refine ⟨div_pos (mul_pos hα.1 hu.1) hden, (div_lt_one hden).mpr ?_⟩
    linarith [hu.2]
  · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam.2 hlam1
    have h1lam : 0 < 1 - lam := sub_pos.mpr hlam_lt
    have h2lam : 0 < 2 * (1 - lam) := by positivity
    set D : ℝ := (lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u
    have hD_pos : 0 < D := gmo_disc_pos hα hlam_lt hu
    have h4_pos : 0 < 4 * α * (1 - lam) * u := by positivity [hα.1, h1lam, hu.1]
    have hsq_lt : (lam - (1 - α) * u) ^ 2 < D := by dsimp [D]; linarith
    have hlt_sqrt : lam - (1 - α) * u < √D := by
      rcases lt_or_ge (lam - (1 - α) * u) 0 with hneg | hnonneg
      · exact hneg.trans_le (Real.sqrt_nonneg D)
      · exact Real.lt_sqrt_of_sq_lt hsq_lt
    have hM_pos : 0 < 2 - lam - (1 - α) * u := by
      linarith [h1lam, one_sub_one_sub_mul_pos hα hu]
    have hD_lt_M : D < (2 - lam - (1 - α) * u) ^ 2 := by
      have hid : (2 - lam - (1 - α) * u) ^ 2 - D = 4 * (1 - lam) * (1 - u) := by
        dsimp [D]
        ring
      have h4u : 0 < 4 * (1 - lam) * (1 - u) := by positivity [h1lam, sub_pos.mpr hu.2]
      linarith
    have hsqrt_lt : √D < 2 - lam - (1 - α) * u := (Real.sqrt_lt' hM_pos).mpr hD_lt_M
    rw [gmoInv_of_ne_one hlam1]
    refine ⟨div_pos (by linarith) h2lam, (div_lt_one h2lam).mpr (by linarith)⟩

/-- Exact right-inverse identity `gmoDistortion α lam (gmoInv α lam u) = u` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, and `u ∈ (0, 1)`. -/
theorem gmoDistortion_gmoInv {α lam u : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Ioo 0 1) :
    gmoDistortion α lam (gmoInv α lam u) = u := by
  have hw := gmoInv_mem_Ioo hα hlam hu
  have hd_ne : α + (1 - α) * gmoInv α lam u ≠ 0 :=
    (gmoDistortion_denom_pos hα (Set.Ioo_subset_Icc_self hw)).ne'
  rw [gmoDistortion_def, div_eq_iff hd_ne]
  by_cases hlam1 : lam = 1
  · subst hlam1
    rw [gmoInv_one]
    have hden : 1 - (1 - α) * u ≠ 0 := (one_sub_one_sub_mul_pos hα hu).ne'
    simp only [sub_self, zero_mul, add_zero, one_mul]
    calc
      α * u / (1 - (1 - α) * u)
        = (u * α * (1 - (1 - α) * u) + u * (1 - α) * (α * u)) / (1 - (1 - α) * u) := by
          congr 1; ring
      _ = u * (α + (1 - α) * (α * u / (1 - (1 - α) * u))) := by
          rw [add_div, mul_div_cancel_right₀ _ hden, mul_add, mul_assoc u (1 - α), mul_div_assoc,
            mul_div_assoc]
  · have hlam_lt : lam < 1 := lt_of_le_of_ne hlam.2 hlam1
    have h1lam_ne : 1 - lam ≠ 0 := (sub_pos.mpr hlam_lt).ne'
    set D : ℝ := (lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u
    have hD_nn : 0 ≤ D := (gmo_disc_pos hα hlam_lt hu).le
    have hsq : √D ^ 2 = D := Real.sq_sqrt hD_nn
    rw [gmoInv_of_ne_one hlam1]
    change lam * (((1 - α) * u - lam + √D) / (2 * (1 - lam))) +
        (1 - lam) * (((1 - α) * u - lam + √D) / (2 * (1 - lam))) ^ 2 =
      u * (α + (1 - α) * (((1 - α) * u - lam + √D) / (2 * (1 - lam))))
    field_simp
    linear_combination hsq

/-- Exact left-inverse identity `gmoInv α lam (gmoDistortion α lam w) = w` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, and `w ∈ (0, 1)`. -/
theorem gmoInv_gmoDistortion {α lam w : ℝ} (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hw : w ∈ Set.Ioo 0 1) :
    gmoInv α lam (gmoDistortion α lam w) = w := by
  have hu : gmoDistortion α lam w ∈ Set.Ioo 0 1 := gmoDistortion_mem_Ioo hα hlam hw
  exact (strictMonoOn_gmoDistortion hα hlam).injOn
    (Set.Ioo_subset_Icc_self (gmoInv_mem_Ioo hα hlam hu))
    (Set.Ioo_subset_Icc_self hw)
    (gmoDistortion_gmoInv hα hlam hu)

/-- Exact identification of `ProbabilityTheory.distortionQuantile (gmoDistortion α lam)` with
`gmoInv α lam` on `Set.Ioo 0 1` for `α ∈ (0, 1]` and `lam ∈ [0, 1]`. -/
theorem distortionQuantile_gmoDistortion {α lam u : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hu : u ∈ Set.Ioo 0 1) :
    ProbabilityTheory.distortionQuantile (gmoDistortion α lam) u = gmoInv α lam u := by
  have hw := gmoInv_mem_Ioo hα hlam hu
  have hd := isDistortionFun_gmoDistortion hα hlam
  have hstrict := strictMonoOn_gmoDistortion hα hlam
  calc
    ProbabilityTheory.distortionQuantile (gmoDistortion α lam) u
      = ProbabilityTheory.distortionQuantile (gmoDistortion α lam)
          (gmoDistortion α lam (gmoInv α lam u)) := by
        rw [gmoDistortion_gmoInv hα hlam hu]
    _ = gmoInv α lam u :=
        hd.unitQuantile_apply_of_strictMonoOn hstrict (Set.Ioo_subset_Icc_self hw)

/-- Continuity of `gmoInv α lam` on `Set.Ioo 0 1` for `α ∈ (0, 1]` and `lam : ℝ`. -/
theorem continuousOn_gmoInv {α : ℝ} (hα : α ∈ Set.Ioc 0 1) (lam : ℝ) :
    ContinuousOn (gmoInv α lam) (Set.Ioo 0 1) := by
  rw [funext (gmoInv_def α lam)]
  by_cases hlam1 : lam = 1
  · simp only [hlam1, ↓reduceIte]
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      fun u hu ↦ (one_sub_one_sub_mul_pos hα hu).ne'
  · simp only [hlam1, ↓reduceIte]
    have hden : 2 * (1 - lam) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hlam1))
    exact ContinuousOn.div (by fun_prop) continuousOn_const fun _ _ ↦ hden

/-- Left-hand continuity of `lam ↦ gmoInv α lam u` at the Marshall–Olkin boundary `lam = 1` for
`α ∈ (0, 1]` and `u ∈ (0, 1)`, obtained by rationalizing the quadratic numerator. -/
theorem tendsto_gmoInv_lam_one {α u : ℝ} (hα : α ∈ Set.Ioc 0 1) (hu : u ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun lam ↦ gmoInv α lam u) (𝓝[<] 1) (𝓝 (gmoInv α 1 u)) := by
  let rat : ℝ → ℝ := fun lam ↦
    2 * α * u / (√((lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u) + lam - (1 - α) * u)
  have hev : (fun lam ↦ gmoInv α lam u) =ᶠ[𝓝[<] 1] rat := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : lam < 1)
    have hD_pos : 0 < (lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u :=
      gmo_disc_pos hα hlam hu
    have h4_pos : 0 < 4 * α * (1 - lam) * u := by positivity [hα.1, sub_pos.mpr hlam, hu.1]
    have hsq_lt : (lam - (1 - α) * u) ^ 2 <
        (lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u := by linarith
    have hneg_lt : -(lam - (1 - α) * u) <
        √((lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u) := by
      rcases lt_or_ge (-(lam - (1 - α) * u)) 0 with hneg | hnonneg
      · exact hneg.trans_le (Real.sqrt_nonneg _)
      · exact Real.lt_sqrt_of_sq_lt (by simpa only [neg_sq] using hsq_lt)
    have hden_pos :
        0 < √((lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u) + lam - (1 - α) * u := by
      linarith
    have h1lam_ne : 2 * (1 - lam) ≠ 0 := mul_ne_zero two_ne_zero (sub_pos.mpr hlam).ne'
    have hsq :
        √((lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u) ^ 2 =
          (lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u :=
      Real.sq_sqrt hD_pos.le
    rw [gmoInv_of_ne_one hlam.ne]
    dsimp only [rat]
    rw [div_eq_div_iff h1lam_ne hden_pos.ne']
    linear_combination hsq
  have hpos1 : 0 < 1 - (1 - α) * u := one_sub_one_sub_mul_pos hα hu
  have hsqrt1 : √((1 - (1 - α) * u) ^ 2 + 4 * α * (1 - 1) * u) = 1 - (1 - α) * u := by
    rw [sub_self, mul_zero, zero_mul, add_zero, Real.sqrt_sq hpos1.le]
  have hval : rat 1 = gmoInv α 1 u := by
    dsimp only [rat]
    rw [hsqrt1, gmoInv_one,
      show 1 - (1 - α) * u + 1 - (1 - α) * u = 2 * (1 - (1 - α) * u) by ring,
      show 2 * α * u = 2 * (α * u) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  have hden1_ne :
      √((1 - (1 - α) * u) ^ 2 + 4 * α * (1 - 1) * u) + 1 - (1 - α) * u ≠ 0 := by
    rw [hsqrt1]
    linarith
  have hcont : ContinuousAt rat 1 :=
    ContinuousAt.div continuousAt_const (by fun_prop) hden1_ne
  rw [← hval]
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

end GmoInverse

/-! ### 2. Closed-form GMOL quantile function and canonical measure bridges -/

section GmolQuantile

/-- Closed-form quantile function of the GMOL`(α, lam, τ, β)` distribution at level `u`. -/
def gmolQuantileFormula (α lam τ β u : ℝ) : ℝ :=
  β * ((1 - gmoInv α lam u) ^ (-1 / τ) - 1)

/-- Definitional unfolding of `gmolQuantileFormula`. -/
theorem gmolQuantileFormula_def (α lam τ β u : ℝ) :
    gmolQuantileFormula α lam τ β u = β * ((1 - gmoInv α lam u) ^ (-1 / τ) - 1) := by
  rfl

/-- Explicit quadratic quantile formula away from `lam = 1`. -/
theorem gmolQuantileFormula_of_lam_ne_one {lam : ℝ} (hlam : lam ≠ 1) (α τ β u : ℝ) :
    gmolQuantileFormula α lam τ β u =
      β *
        ((1 -
            (((1 - α) * u - lam + √((lam - (1 - α) * u) ^ 2 + 4 * α * (1 - lam) * u)) /
              (2 * (1 - lam)))) ^
          (-1 / τ) -
          1) := by
  rw [gmolQuantileFormula_def, gmoInv_of_ne_one hlam]

/-- Specialization of `gmolQuantileFormula` at the Marshall–Olkin boundary `lam = 1`. -/
theorem gmolQuantileFormula_lam_one (α τ β u : ℝ) :
    gmolQuantileFormula α 1 τ β u =
      β * ((1 - α * u / (1 - (1 - α) * u)) ^ (-1 / τ) - 1) := by
  rw [gmolQuantileFormula_def, gmoInv_one]

/-- Baseline Lomax reduction `gmolQuantileFormula 1 1 τ β u = β * ((1 - u) ^ (-1 / τ) - 1)`. -/
theorem gmolQuantileFormula_one_one (τ β u : ℝ) :
    gmolQuantileFormula 1 1 τ β u = β * ((1 - u) ^ (-1 / τ) - 1) := by
  rw [gmolQuantileFormula_def, gmoInv_one_one]

/-- Borel measurability of `gmolQuantileFormula α lam τ β` on `ℝ`. -/
@[fun_prop]
theorem measurable_gmolQuantileFormula (α lam τ β : ℝ) :
    Measurable (gmolQuantileFormula α lam τ β) := by
  rw [funext (gmolQuantileFormula_def α lam τ β)]
  exact (((measurable_const.sub (measurable_gmoInv α lam)).pow_const _).sub
    measurable_const).const_mul _

/-- Strict positivity of `gmolQuantileFormula α lam τ β u` for `u ∈ (0, 1)` when `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem gmolQuantileFormula_pos {α lam τ β u : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hu : u ∈ Set.Ioo 0 1) :
    0 < gmolQuantileFormula α lam τ β u := by
  rw [gmolQuantileFormula_def]
  exact (lomaxCdf_inv_of_mem_Ioo hτ hβ (gmoInv_mem_Ioo hα hlam hu)).1

/-- Exact right-inverse identity `gmolCdf α lam τ β (gmolQuantileFormula α lam τ β u) = u` on
`Set.Ioo 0 1` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem gmolCdf_gmolQuantileFormula {α lam τ β u : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hu : u ∈ Set.Ioo 0 1) :
    gmolCdf α lam τ β (gmolQuantileFormula α lam τ β u) = u := by
  rw [gmolCdf_eq_comp, Function.comp_apply, gmolQuantileFormula_def,
    (lomaxCdf_inv_of_mem_Ioo hτ hβ (gmoInv_mem_Ioo hα hlam hu)).2,
    gmoDistortion_gmoInv hα hlam hu]

/-- Exact left-inverse identity `gmolQuantileFormula α lam τ β (gmolCdf α lam τ β x) = x` for
`x > 0` when `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem gmolQuantileFormula_gmolCdf {α lam τ β x : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hx : 0 < x) :
    gmolQuantileFormula α lam τ β (gmolCdf α lam τ β x) = x := by
  have hG := lomaxCdf_mem_Ioo hτ hβ hx
  rw [gmolQuantileFormula_def, gmolCdf_eq_comp, Function.comp_apply,
    gmoInv_gmoDistortion hα hlam hG, lomaxCdf_of_pos hx, sub_sub_cancel]
  have hbx : 0 < β + x := add_pos hβ hx
  have hrat_pos : 0 < β * (β + x)⁻¹ := mul_pos hβ (inv_pos.mpr hbx)
  rw [← Real.rpow_mul hrat_pos.le, show τ * (-1 / τ) = (-1 : ℝ) by field_simp,
    Real.rpow_neg_one, mul_inv, inv_inv]
  field_simp
  ring

/-- Strict monotonicity of `gmolQuantileFormula α lam τ β` on `Set.Ioo 0 1` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem strictMonoOn_gmolQuantileFormula {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    StrictMonoOn (gmolQuantileFormula α lam τ β) (Set.Ioo 0 1) := by
  intro u hu v hv huv
  by_contra! hle
  have hmono := (isCdf_gmolCdf hα hlam hτ hβ).monotone hle
  rw [gmolCdf_gmolQuantileFormula hα hlam hτ hβ hv,
    gmolCdf_gmolQuantileFormula hα hlam hτ hβ hu] at hmono
  exact huv.not_ge hmono

/-- Exact identification of `TauCeti`'s measure quantile `(gmolMeasure α lam τ β).quantile u` with
the closed-form formula `gmolQuantileFormula α lam τ β u` on `Set.Ioo 0 1`. -/
theorem quantile_gmolMeasure_eq_formula {α lam τ β u : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) (hu : u ∈ Set.Ioo 0 1) :
    (gmolMeasure α lam τ β).quantile u = gmolQuantileFormula α lam τ β u := by
  have hmono : StrictMonoOn (ProbabilityTheory.cdf (gmolMeasure α lam τ β))
      (ProbabilityTheory.cdf (gmolMeasure α lam τ β) ⁻¹' Set.Ioo 0 1) := by
    rw [cdf_gmolMeasure hα hlam hτ hβ]
    refine (strictMonoOn_gmolCdf_Ici hα hlam hτ hβ).mono fun x hx ↦ ?_
    by_contra hnot
    have hzero : gmolCdf α lam τ β x = 0 := gmolCdf_of_nonpos hα.1.ne' (not_le.mp hnot).le
    exact (hzero ▸ hx.1).false
  have hcdf_eq : ProbabilityTheory.cdf (gmolMeasure α lam τ β)
      (gmolQuantileFormula α lam τ β u) = u := by
    rw [cdf_gmolMeasure_apply hα hlam hτ hβ, gmolCdf_gmolQuantileFormula hα hlam hτ hβ hu]
  exact Measure.quantile_eq_of_cdf_eq (gmolMeasure α lam τ β) hmono hcdf_eq hu

/-- Continuity of `gmolQuantileFormula α lam τ β` on `Set.Ioo 0 1` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, and real `τ, β`. -/
theorem continuousOn_gmolQuantileFormula {α lam : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (τ β : ℝ) :
    ContinuousOn (gmolQuantileFormula α lam τ β) (Set.Ioo 0 1) := by
  rw [funext (gmolQuantileFormula_def α lam τ β)]
  refine ContinuousOn.const_mul ?_ β
  refine ContinuousOn.sub ?_ continuousOn_const
  refine (continuousOn_const.sub (continuousOn_gmoInv hα lam)).rpow_const fun u hu ↦ Or.inl ?_
  exact (sub_pos.mpr (gmoInv_mem_Ioo hα hlam hu).2).ne'

/-- Left-hand continuity of `lam ↦ gmolQuantileFormula α lam τ β u` at `lam = 1` for
`α ∈ (0, 1]`, `u ∈ (0, 1)`, and `τ, β : ℝ`. -/
theorem tendsto_gmolQuantileFormula_lam_one {α τ β u : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hu : u ∈ Set.Ioo 0 1) :
    Filter.Tendsto (fun lam ↦ gmolQuantileFormula α lam τ β u) (𝓝[<] 1)
      (𝓝 (gmolQuantileFormula α 1 τ β u)) := by
  have hw1 : gmoInv α 1 u ∈ Set.Ioo 0 1 :=
    gmoInv_mem_Ioo hα ⟨zero_le_one, le_rfl⟩ hu
  have hbase_pos : 0 < 1 - gmoInv α 1 u := sub_pos.mpr hw1.2
  have hcont : ContinuousAt (fun w : ℝ ↦ β * ((1 - w) ^ (-1 / τ) - 1)) (gmoInv α 1 u) := by
    refine ContinuousAt.const_mul ?_ β
    refine ContinuousAt.sub ?_ continuousAt_const
    exact ((continuousAt_const.sub continuousAt_id).rpow continuousAt_const
      (Or.inl hbase_pos.ne'))
  exact hcont.tendsto.comp (tendsto_gmoInv_lam_one hα hu)

/-- Inverse transform sampling: `gmolQuantileFormula α lam τ β` pushes `volume.restrict (Ioo 0 1)`
forward to `gmolMeasure α lam τ β` for `α ∈ (0, 1]`, `lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem map_gmolQuantileFormula_volume_Ioo {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).map (gmolQuantileFormula α lam τ β) =
      gmolMeasure α lam τ β := by
  have : IsProbabilityMeasure (gmolMeasure α lam τ β) :=
    isProbabilityMeasure_gmolMeasure hα hlam hτ hβ
  have hae : (gmolMeasure α lam τ β).quantile =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      gmolQuantileFormula α lam τ β :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (ae_of_all _ fun u hu ↦ quantile_gmolMeasure_eq_formula hα hlam hτ hβ hu)
  rw [← Measure.map_congr hae, Measure.map_quantile_volume_Ioo]

/-- Measure-preserving inverse-transform sampling map from `(Set.Ioo 0 1, volume)` to
`(ℝ, gmolMeasure α lam τ β)`. -/
theorem measurePreserving_gmolQuantileFormula {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    MeasurePreserving (gmolQuantileFormula α lam τ β)
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) (gmolMeasure α lam τ β) :=
  ⟨measurable_gmolQuantileFormula α lam τ β,
    map_gmolQuantileFormula_volume_Ioo hα hlam hτ hβ⟩

end GmolQuantile

/-! ### 3. Bowley skewness and Moors kurtosis -/

section SkewnessAndKurtosis

/-- Bowley's quantile-based skewness coefficient
`(Q(3 / 4) + Q(1 / 4) - 2 * Q(1 / 2)) / (Q(3 / 4) - Q(1 / 4))` of a real measure `μ`. -/
noncomputable def bowleySkewness (μ : MeasureTheory.Measure ℝ) : ℝ :=
  (μ.quantile (3 / 4) + μ.quantile (1 / 4) - 2 * μ.quantile (1 / 2)) /
    (μ.quantile (3 / 4) - μ.quantile (1 / 4))

/-- Definitional unfolding of `bowleySkewness`. -/
theorem bowleySkewness_def (μ : MeasureTheory.Measure ℝ) :
    bowleySkewness μ =
      (μ.quantile (3 / 4) + μ.quantile (1 / 4) - 2 * μ.quantile (1 / 2)) /
        (μ.quantile (3 / 4) - μ.quantile (1 / 4)) := by
  rfl

/-- Moors's octile-based kurtosis coefficient
`(Q(7 / 8) - Q(5 / 8) + Q(3 / 8) - Q(1 / 8)) / (Q(6 / 8) - Q(2 / 8))` of a real measure `μ`. -/
noncomputable def moorsKurtosis (μ : MeasureTheory.Measure ℝ) : ℝ :=
  (μ.quantile (7 / 8) - μ.quantile (5 / 8) + μ.quantile (3 / 8) - μ.quantile (1 / 8)) /
    (μ.quantile (6 / 8) - μ.quantile (2 / 8))

/-- Definitional unfolding of `moorsKurtosis`. -/
theorem moorsKurtosis_def (μ : MeasureTheory.Measure ℝ) :
    moorsKurtosis μ =
      (μ.quantile (7 / 8) - μ.quantile (5 / 8) + μ.quantile (3 / 8) - μ.quantile (1 / 8)) /
        (μ.quantile (6 / 8) - μ.quantile (2 / 8)) := by
  rfl

/-- For any real measure whose quantile function is strictly increasing on `(0, 1)`, Bowley
skewness lies strictly inside `(-1, 1)`. -/
theorem bowleySkewness_mem_Ioo_of_strictMonoOn {μ : MeasureTheory.Measure ℝ}
    (hmono : StrictMonoOn μ.quantile (Set.Ioo 0 1)) :
    bowleySkewness μ ∈ Set.Ioo (-1) 1 := by
  have h14 : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h34 : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hq12 : μ.quantile (1 / 4) < μ.quantile (1 / 2) := hmono h14 h12 (by norm_num)
  have hq23 : μ.quantile (1 / 2) < μ.quantile (3 / 4) := hmono h12 h34 (by norm_num)
  have hden : 0 < μ.quantile (3 / 4) - μ.quantile (1 / 4) := by linarith
  rw [bowleySkewness_def]
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_one hden).mpr (by linarith)⟩

/-- For any real measure whose quantile function is strictly increasing on `(0, 1)`, Moors
kurtosis is strictly positive. -/
theorem moorsKurtosis_pos_of_strictMonoOn {μ : MeasureTheory.Measure ℝ}
    (hmono : StrictMonoOn μ.quantile (Set.Ioo 0 1)) :
    0 < moorsKurtosis μ := by
  have h18 : (1 / 8 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h28 : (2 / 8 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h38 : (3 / 8 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h58 : (5 / 8 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h68 : (6 / 8 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have h78 : (7 / 8 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hq13 : μ.quantile (1 / 8) < μ.quantile (3 / 8) := hmono h18 h38 (by norm_num)
  have hq57 : μ.quantile (5 / 8) < μ.quantile (7 / 8) := hmono h58 h78 (by norm_num)
  have hq26 : μ.quantile (2 / 8) < μ.quantile (6 / 8) := hmono h28 h68 (by norm_num)
  rw [moorsKurtosis_def]
  exact div_pos (by linarith) (by linarith)

/-- Closed-form evaluation of `bowleySkewness (gmolMeasure α lam τ β)` in terms of
`gmolQuantileFormula`. -/
theorem bowleySkewness_gmolMeasure {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    bowleySkewness (gmolMeasure α lam τ β) =
      (gmolQuantileFormula α lam τ β (3 / 4) + gmolQuantileFormula α lam τ β (1 / 4) -
        2 * gmolQuantileFormula α lam τ β (1 / 2)) /
        (gmolQuantileFormula α lam τ β (3 / 4) - gmolQuantileFormula α lam τ β (1 / 4)) := by
  rw [bowleySkewness_def,
    quantile_gmolMeasure_eq_formula hα hlam hτ hβ ⟨by norm_num, by norm_num⟩,
    quantile_gmolMeasure_eq_formula hα hlam hτ hβ ⟨by norm_num, by norm_num⟩,
    quantile_gmolMeasure_eq_formula hα hlam hτ hβ ⟨by norm_num, by norm_num⟩]

/-- Closed-form evaluation of `moorsKurtosis (gmolMeasure α lam τ β)` in terms of
`gmolQuantileFormula`. -/
theorem moorsKurtosis_gmolMeasure {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    moorsKurtosis (gmolMeasure α lam τ β) =
      (gmolQuantileFormula α lam τ β (7 / 8) - gmolQuantileFormula α lam τ β (5 / 8) +
        gmolQuantileFormula α lam τ β (3 / 8) - gmolQuantileFormula α lam τ β (1 / 8)) /
        (gmolQuantileFormula α lam τ β (6 / 8) - gmolQuantileFormula α lam τ β (2 / 8)) := by
  rw [moorsKurtosis_def,
    quantile_gmolMeasure_eq_formula hα hlam hτ hβ ⟨by norm_num, by norm_num⟩,
    quantile_gmolMeasure_eq_formula hα hlam hτ hβ ⟨by norm_num, by norm_num⟩,
    quantile_gmolMeasure_eq_formula hα hlam hτ hβ ⟨by norm_num, by norm_num⟩,
    quantile_gmolMeasure_eq_formula hα hlam hτ hβ ⟨by norm_num, by norm_num⟩,
    quantile_gmolMeasure_eq_formula hα hlam hτ hβ ⟨by norm_num, by norm_num⟩,
    quantile_gmolMeasure_eq_formula hα hlam hτ hβ ⟨by norm_num, by norm_num⟩]

/-- Bowley skewness of `gmolMeasure α lam τ β` lies strictly in `(-1, 1)` for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem bowleySkewness_gmolMeasure_mem_Ioo {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    bowleySkewness (gmolMeasure α lam τ β) ∈ Set.Ioo (-1) 1 := by
  have : IsProbabilityMeasure (gmolMeasure α lam τ β) :=
    isProbabilityMeasure_gmolMeasure hα hlam hτ hβ
  exact bowleySkewness_mem_Ioo_of_strictMonoOn
    (Measure.strictMonoOn_quantile_of_noAtoms (gmolMeasure α lam τ β))

/-- Moors kurtosis of `gmolMeasure α lam τ β` is strictly positive for `α ∈ (0, 1]`,
`lam ∈ [0, 1]`, `τ > 0`, and `β > 0`. -/
theorem moorsKurtosis_gmolMeasure_pos {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β) :
    0 < moorsKurtosis (gmolMeasure α lam τ β) := by
  have : IsProbabilityMeasure (gmolMeasure α lam τ β) :=
    isProbabilityMeasure_gmolMeasure hα hlam hτ hβ
  exact moorsKurtosis_pos_of_strictMonoOn
    (Measure.strictMonoOn_quantile_of_noAtoms (gmolMeasure α lam τ β))

end SkewnessAndKurtosis

/-! ### 4. Inverse-transform censored simulation mechanism and non-vacuity -/

section SimulationMechanism

/-- Exponential systematic regression scale link `β = exp (η₁₀ + η₁₁ * v₁)` for a single
real covariate `v₁`. -/
def simScaleParam (η₁₀ η₁₁ v₁ : ℝ) : ℝ :=
  Real.exp (η₁₀ + η₁₁ * v₁)

/-- Definitional unfolding of `simScaleParam`. -/
theorem simScaleParam_def (η₁₀ η₁₁ v₁ : ℝ) :
    simScaleParam η₁₀ η₁₁ v₁ = Real.exp (η₁₀ + η₁₁ * v₁) := by
  rfl

/-- Positivity of `simScaleParam η₁₀ η₁₁ v₁` for all real regression coefficients and
covariates. -/
theorem simScaleParam_pos (η₁₀ η₁₁ v₁ : ℝ) : 0 < simScaleParam η₁₀ η₁₁ v₁ := by
  rw [simScaleParam_def]
  exact Real.exp_pos _

/-- Borel measurability of `simScaleParam η₁₀ η₁₁` in the covariate `v₁`. -/
@[fun_prop]
theorem measurable_simScaleParam (η₁₀ η₁₁ : ℝ) : Measurable (simScaleParam η₁₀ η₁₁) := by
  rw [funext (simScaleParam_def η₁₀ η₁₁)]
  fun_prop

/-- Exponential systematic regression shape link `τ = exp (η₂₀ + η₂₁ * v₁)` for a single
real covariate `v₁`. -/
def simShapeParam (η₂₀ η₂₁ v₁ : ℝ) : ℝ :=
  Real.exp (η₂₀ + η₂₁ * v₁)

/-- Definitional unfolding of `simShapeParam`. -/
theorem simShapeParam_def (η₂₀ η₂₁ v₁ : ℝ) :
    simShapeParam η₂₀ η₂₁ v₁ = Real.exp (η₂₀ + η₂₁ * v₁) := by
  rfl

/-- Positivity of `simShapeParam η₂₀ η₂₁ v₁` for all real regression coefficients and
covariates. -/
theorem simShapeParam_pos (η₂₀ η₂₁ v₁ : ℝ) : 0 < simShapeParam η₂₀ η₂₁ v₁ := by
  rw [simShapeParam_def]
  exact Real.exp_pos _

/-- Borel measurability of `simShapeParam η₂₀ η₂₁` in the covariate `v₁`. -/
@[fun_prop]
theorem measurable_simShapeParam (η₂₀ η₂₁ : ℝ) : Measurable (simShapeParam η₂₀ η₂₁) := by
  rw [funext (simShapeParam_def η₂₀ η₂₁)]
  fun_prop

/-- The standard continuous uniform law `TauCeti.Probability.uniformMeasure 0 1` coincides with
Lebesgue measure restricted to `Set.Ioo 0 1`. -/
theorem uniformMeasure_zero_one_eq_volume_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

/-- Any function pushing `P` forward to `volume.restrict (Set.Ioo 0 1)` is `P`-a.e. measurable. -/
theorem aemeasurable_of_map_eq_volume_Ioo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} (hU : P.map U = volume.restrict (Set.Ioo (0 : ℝ) 1)) :
    AEMeasurable U P := by
  by_contra hnot
  rcases eq_or_ne P 0 with rfl | hP
  · rw [Measure.map_zero] at hU
    have huniv := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hU
    simp [Real.volume_Ioo] at huniv
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot hP] at hU
    have hsing := congrArg (fun μ : Measure ℝ ↦ μ {Classical.ofNonempty}) hU
    simp at hsing

/-- Inverse-transform sampling (open-interval restricted Lebesgue form): transforming a variate
`U` with law `volume.restrict (Set.Ioo 0 1)` by `gmolQuantileFormula α lam τ β` produces a random
variable with law `gmolMeasure α lam τ β`. -/
theorem hasLaw_gmolQuantileFormula_of_hasLaw_volume_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β)
    (hU : HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P) :
    HasLaw (fun ω ↦ gmolQuantileFormula α lam τ β (U ω)) (gmolMeasure α lam τ β) P := by
  have hq : HasLaw (gmolQuantileFormula α lam τ β) (gmolMeasure α lam τ β)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (measurePreserving_gmolQuantileFormula hα hlam hτ hβ).hasLaw
  exact hq.fun_comp hU

/-- Inverse-transform sampling (pushforward equality form): if
`P.map U = volume.restrict (Set.Ioo 0 1)`, then `ω ↦ gmolQuantileFormula α lam τ β (U ω)` has law
`gmolMeasure α lam τ β`. -/
theorem hasLaw_gmolQuantileFormula_of_map_eq_volume_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β)
    (hU : P.map U = volume.restrict (Set.Ioo (0 : ℝ) 1)) :
    HasLaw (fun ω ↦ gmolQuantileFormula α lam τ β (U ω)) (gmolMeasure α lam τ β) P :=
  hasLaw_gmolQuantileFormula_of_hasLaw_volume_Ioo hα hlam hτ hβ
    ⟨aemeasurable_of_map_eq_volume_Ioo hU, hU⟩

/-- Inverse-transform sampling (`TauCeti.Probability.uniformMeasure` form): transforming a
`TauCeti.Probability.uniformMeasure 0 1` variate `U` by `gmolQuantileFormula α lam τ β` produces
a random variable with law `gmolMeasure α lam τ β`. -/
theorem hasLaw_gmolQuantileFormula_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → ℝ} {α lam τ β : ℝ} (hα : α ∈ Set.Ioc 0 1)
    (hlam : lam ∈ Set.Icc 0 1) (hτ : 0 < τ) (hβ : 0 < β)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ gmolQuantileFormula α lam τ β (U ω)) (gmolMeasure α lam τ β) P :=
  hasLaw_gmolQuantileFormula_of_hasLaw_volume_Ioo hα hlam hτ hβ
    (by rwa [← uniformMeasure_zero_one_eq_volume_Ioo])

/-- Numerical `{0, 1}`-valued uncensored event indicator `δ ω = if T ω ≤ C ω then 1 else 0`
for lifetime `T` and right-censoring time `C`. -/
def simEventIndicator {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) : ℝ :=
  if T ω ≤ C ω then 1 else 0

/-- Definitional unfolding of `simEventIndicator`. -/
theorem simEventIndicator_def {Ω : Type*} (T C : Ω → ℝ) :
    simEventIndicator T C = fun ω ↦ if T ω ≤ C ω then 1 else 0 := by
  rfl

/-- Bridge expressing the `{0, 1}`-valued indicator `simEventIndicator T C ω` in terms of
`ProbabilityTheory.eventIndicator T C ω : Bool`. -/
theorem simEventIndicator_eq_ite_eventIndicator {Ω : Type*} (T C : Ω → ℝ) (ω : Ω) :
    simEventIndicator T C ω = if ProbabilityTheory.eventIndicator T C ω then 1 else 0 := by
  rw [simEventIndicator_def, ProbabilityTheory.eventIndicator_apply]
  by_cases h : T ω ≤ C ω
  · simp [h]
  · simp [h]

/-- Characterization `simEventIndicator T C ω = 1 ↔ ProbabilityTheory.eventIndicator T C ω = true`.
-/
theorem simEventIndicator_eq_one_iff {Ω : Type*} {T C : Ω → ℝ} {ω : Ω} :
    simEventIndicator T C ω = 1 ↔ ProbabilityTheory.eventIndicator T C ω = true := by
  rw [simEventIndicator_eq_ite_eventIndicator]
  cases h : ProbabilityTheory.eventIndicator T C ω <;> simp

/-- Characterization `simEventIndicator T C ω = 0 ↔ ProbabilityTheory.eventIndicator T C ω = false`.
-/
theorem simEventIndicator_eq_zero_iff {Ω : Type*} {T C : Ω → ℝ} {ω : Ω} :
    simEventIndicator T C ω = 0 ↔ ProbabilityTheory.eventIndicator T C ω = false := by
  rw [simEventIndicator_eq_ite_eventIndicator]
  cases h : ProbabilityTheory.eventIndicator T C ω <;> simp

/-- Borel measurability of `simEventIndicator T C` for measurable `T` and `C`. -/
@[fun_prop]
theorem measurable_simEventIndicator {Ω : Type*} [MeasurableSpace Ω] {T C : Ω → ℝ}
    (hT : Measurable T) (hC : Measurable C) : Measurable (simEventIndicator T C) := by
  rw [simEventIndicator_def]
  exact measurable_const.ite (measurableSet_le hT hC) measurable_const

/-- `P`-a.e. measurability of `simEventIndicator T C` for `P`-a.e. measurable `T` and `C`. -/
theorem aemeasurable_simEventIndicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T C : Ω → ℝ} (hT : AEMeasurable T P) (hC : AEMeasurable C P) :
    AEMeasurable (simEventIndicator T C) P := by
  have heq : simEventIndicator T C =
      fun ω ↦ if ProbabilityTheory.eventIndicator T C ω then 1 else 0 :=
    funext (simEventIndicator_eq_ite_eventIndicator T C)
  rw [heq]
  have hbool : AEMeasurable (ProbabilityTheory.eventIndicator T C) P :=
    ProbabilityTheory.aemeasurable_eventIndicator hT hC
  exact (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else 0).comp_aemeasurable hbool

/-- Product survival law under independent right censoring: when `U` is uniform on `(0, 1)`,
`X_star ω = gmolQuantileFormula α lam τ_sim β_sim (U ω)` with
`τ_sim = simShapeParam η₂₀ η₂₁ v₁`, `β_sim = simScaleParam η₁₀ η₁₁ v₁`, and `C` is independent of
`X_star`, the observed time `x_obs = ProbabilityTheory.censoredTime X_star C` has survival function
`(1 - gmolCdf α lam τ_sim β_sim t) * ProbabilityTheory.survivalFun (P.map C) t`. -/
theorem survivalFun_map_censoredTime_gmol {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U C : Ω → ℝ} {α lam : ℝ} (η₁₀ η₁₁ η₂₀ η₂₁ v₁ : ℝ)
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1)
    (hU : HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P)
    (hC : AEMeasurable C P)
    (hIndep : IndepFun
      (fun ω ↦ gmolQuantileFormula α lam (simShapeParam η₂₀ η₂₁ v₁)
        (simScaleParam η₁₀ η₁₁ v₁) (U ω)) C P)
    (t : ℝ) :
    ProbabilityTheory.survivalFun
        (P.map (ProbabilityTheory.censoredTime
          (fun ω ↦ gmolQuantileFormula α lam (simShapeParam η₂₀ η₂₁ v₁)
            (simScaleParam η₁₀ η₁₁ v₁) (U ω)) C)) t =
      (1 - gmolCdf α lam (simShapeParam η₂₀ η₂₁ v₁) (simScaleParam η₁₀ η₁₁ v₁) t) *
        ProbabilityTheory.survivalFun (P.map C) t := by
  have huniform : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hτ : 0 < simShapeParam η₂₀ η₂₁ v₁ := simShapeParam_pos η₂₀ η₂₁ v₁
  have hβ : 0 < simScaleParam η₁₀ η₁₁ v₁ := simScaleParam_pos η₁₀ η₁₁ v₁
  have hX : HasLaw
      (fun ω ↦ gmolQuantileFormula α lam (simShapeParam η₂₀ η₂₁ v₁)
        (simScaleParam η₁₀ η₁₁ v₁) (U ω))
      (gmolMeasure α lam (simShapeParam η₂₀ η₂₁ v₁) (simScaleParam η₁₀ η₁₁ v₁)) P :=
    hasLaw_gmolQuantileFormula_of_hasLaw_volume_Ioo hα hlam hτ hβ hU
  rw [ProbabilityTheory.survivalFun_map_censoredTime_eq_mul hIndep hX (hasLaw_map hC) t,
    survivalFun_gmolMeasure hα hlam hτ hβ t]

/-- Inverse-transform right-censored GMOL data-generating law with `U ~ Uniform(0, 1)` and
independent censoring `C ~ Uniform(0, b)` (`0 < b`): establishes
`HasLaw X_star (gmolMeasure α lam τ_sim β_sim) P`, independence `IndepFun X_star C P`, the
closed-form product survival function of `censoredTime X_star C`, and the uncensored indicator
event equality with `ProbabilityTheory.eventIndicator`. -/
theorem survivalFun_map_censoredTime_gmol_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U C : Ω → ℝ} {α lam : ℝ} (η₁₀ η₁₁ η₂₀ η₂₁ v₁ : ℝ) {b : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (hb : 0 < b)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hC : HasLaw C (TauCeti.Probability.uniformMeasure 0 b) P)
    (hIndepUC : IndepFun U C P) :
    let τ_sim := simShapeParam η₂₀ η₂₁ v₁
    let β_sim := simScaleParam η₁₀ η₁₁ v₁
    let X_star : Ω → ℝ := fun ω ↦ gmolQuantileFormula α lam τ_sim β_sim (U ω)
    HasLaw X_star (gmolMeasure α lam τ_sim β_sim) P ∧
      IndepFun X_star C P ∧
      (∀ t : ℝ,
        ProbabilityTheory.survivalFun (P.map (ProbabilityTheory.censoredTime X_star C)) t =
          (1 - gmolCdf α lam τ_sim β_sim t) * ProbabilityTheory.survivalFun (P.map C) t) ∧
      (∀ t : ℝ,
        ProbabilityTheory.survivalFun (P.map (ProbabilityTheory.censoredTime X_star C)) t =
          (1 - gmolCdf α lam τ_sim β_sim t) *
            (if t ≤ 0 then 1 else if b ≤ t then 0 else 1 - t / b)) ∧
      P.real {ω | simEventIndicator X_star C ω = 1} =
        P.real {ω | ProbabilityTheory.eventIndicator X_star C ω = true} := by
  intro τ_sim β_sim X_star
  have hτ : 0 < τ_sim := simShapeParam_pos η₂₀ η₂₁ v₁
  have hβ : 0 < β_sim := simScaleParam_pos η₁₀ η₁₁ v₁
  have hU_vol : HasLaw U (volume.restrict (Set.Ioo (0 : ℝ) 1)) P := by
    rwa [← uniformMeasure_zero_one_eq_volume_Ioo]
  have hX : HasLaw X_star (gmolMeasure α lam τ_sim β_sim) P :=
    hasLaw_gmolQuantileFormula_of_hasLaw_volume_Ioo hα hlam hτ hβ hU_vol
  have hIndepXC : IndepFun X_star C P :=
    hIndepUC.comp (measurable_gmolQuantileFormula α lam τ_sim β_sim) measurable_id
  have hsurv_gen : ∀ t : ℝ,
      ProbabilityTheory.survivalFun (P.map (ProbabilityTheory.censoredTime X_star C)) t =
        (1 - gmolCdf α lam τ_sim β_sim t) * ProbabilityTheory.survivalFun (P.map C) t :=
    fun t ↦ survivalFun_map_censoredTime_gmol η₁₀ η₁₁ η₂₀ η₂₁ v₁ hα hlam hU_vol hC.aemeasurable
      hIndepXC t
  have hsurv_unif : ∀ t : ℝ,
      ProbabilityTheory.survivalFun (P.map (ProbabilityTheory.censoredTime X_star C)) t =
        (1 - gmolCdf α lam τ_sim β_sim t) *
          (if t ≤ 0 then 1 else if b ≤ t then 0 else 1 - t / b) := by
    intro t
    rw [hsurv_gen t, ProbabilityTheory.survivalFun_def, hC.map_eq,
      TauCeti.Probability.cdf_uniformMeasure hb t]
    split_ifs <;> ring
  have hind_eq : P.real {ω | simEventIndicator X_star C ω = 1} =
      P.real {ω | ProbabilityTheory.eventIndicator X_star C ω = true} := by
    congr 1
    ext ω
    exact simEventIndicator_eq_one_iff
  exact ⟨hX, hIndepXC, hsurv_gen, hsurv_unif, hind_eq⟩

private lemma nullSingletonClass_uniformMeasure (a b : ℝ) :
    NullSingletonClass (TauCeti.Probability.uniformMeasure a b) :=
  ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply,
      measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]⟩

/-- Uncensored subdistribution formula for `(X_star, C)` with `U ~ Uniform(0, 1)` and independent
right-censoring `C ~ Uniform(0, b)` (`0 < b`): at any horizon `t`,
`uncensoredSubdist X_star C P t` equals the integral over `0..t` of `gmolPdf` weighted by the
`Uniform(0, b)` survival function. -/
theorem uncensoredSubdist_sim_eq_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U C : Ω → ℝ} {α lam : ℝ} (η₁₀ η₁₁ η₂₀ η₂₁ v₁ : ℝ) {b : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (hb : 0 < b)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hC : HasLaw C (TauCeti.Probability.uniformMeasure 0 b) P)
    (hIndepUC : IndepFun U C P) (t : ℝ) :
    let τ_sim := simShapeParam η₂₀ η₂₁ v₁
    let β_sim := simScaleParam η₁₀ η₁₁ v₁
    let X_star : Ω → ℝ := fun ω ↦ gmolQuantileFormula α lam τ_sim β_sim (U ω)
    ProbabilityTheory.uncensoredSubdist X_star C P t =
      ∫ u in (0 : ℝ)..t,
        gmolPdf α lam τ_sim β_sim u *
          (if u ≤ 0 then 1 else if b ≤ u then 0 else 1 - u / b) := by
  intro τ_sim β_sim X_star
  have hτ : 0 < τ_sim := simShapeParam_pos η₂₀ η₂₁ v₁
  have hβ : 0 < β_sim := simScaleParam_pos η₁₀ η₁₁ v₁
  have : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have : NullSingletonClass (TauCeti.Probability.uniformMeasure 0 b) :=
    nullSingletonClass_uniformMeasure 0 b
  have hsim := survivalFun_map_censoredTime_gmol_of_hasLaw_uniform η₁₀ η₁₁ η₂₀ η₂₁ v₁
    hα hlam hb hU hC hIndepUC
  have hsub := ProbabilityTheory.uncensoredSubdist_eq_intervalIntegral hsim.2.1 hsim.1 hC
    (gmolMeasure_def α lam τ_sim β_sim) (measurable_gmolPdf α lam τ_sim β_sim).aemeasurable
    (ae_of_all _ (gmolPdf_nonneg hα hlam hτ hβ))
    (measure_mono_null Set.Iio_subset_Iic_self (gmolMeasure_Iic_of_nonpos le_rfl)) t
  rw [hsub]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [ProbabilityTheory.survivalFun_def, TauCeti.Probability.cdf_uniformMeasure hb u]
  congr 1
  split_ifs <;> ring

/-- Exact uncensored failure probability under independent `Uniform(0, b)` right censoring
(`0 < b`): `P.real {ω | simEventIndicator X_star C ω = 1}` equals
`∫ u in 0..b, gmolPdf α lam τ_sim β_sim u * (1 - u / b)`. -/
theorem measureReal_simEventIndicator_eq_intervalIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U C : Ω → ℝ} {α lam : ℝ} (η₁₀ η₁₁ η₂₀ η₂₁ v₁ : ℝ) {b : ℝ}
    (hα : α ∈ Set.Ioc 0 1) (hlam : lam ∈ Set.Icc 0 1) (hb : 0 < b)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P)
    (hC : HasLaw C (TauCeti.Probability.uniformMeasure 0 b) P)
    (hIndepUC : IndepFun U C P) :
    let τ_sim := simShapeParam η₂₀ η₂₁ v₁
    let β_sim := simScaleParam η₁₀ η₁₁ v₁
    let X_star : Ω → ℝ := fun ω ↦ gmolQuantileFormula α lam τ_sim β_sim (U ω)
    P.real {ω | simEventIndicator X_star C ω = 1} =
      ∫ u in (0 : ℝ)..b, gmolPdf α lam τ_sim β_sim u * (1 - u / b) := by
  intro τ_sim β_sim X_star
  have hnull : P {ω | ¬ ProbabilityTheory.censoredTime X_star C ω ≤ b} = 0 := by
    have hsub_set : {ω | ¬ ProbabilityTheory.censoredTime X_star C ω ≤ b} ⊆ C ⁻¹' Set.Ioi b := by
      intro ω hω
      exact lt_of_lt_of_le (not_le.mp hω)
        (by rw [ProbabilityTheory.censoredTime_apply]; exact min_le_right _ _)
    refine measure_mono_null hsub_set ?_
    rw [← Measure.map_apply_of_aemeasurable hC.aemeasurable measurableSet_Ioi, hC.map_eq,
      TauCeti.Probability.uniformMeasure_apply]
    have hemp : Set.Ioi b ∩ Set.Ioc 0 b = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ hx.1.not_ge hx.2.2
    rw [hemp, measure_empty, mul_zero]
  have hae_le : ∀ᵐ ω ∂P, ProbabilityTheory.censoredTime X_star C ω ≤ b := ae_iff.mpr hnull
  have hset_ae :
      ({ω | ProbabilityTheory.censoredTime X_star C ω ≤ b ∧
          ProbabilityTheory.eventIndicator X_star C ω = true} : Set Ω) =ᵐ[P]
        {ω | ProbabilityTheory.eventIndicator X_star C ω = true} :=
    hae_le.mono fun ω hω ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hω, h⟩⟩
  have hind_eq : P.real {ω | simEventIndicator X_star C ω = 1} =
      ProbabilityTheory.uncensoredSubdist X_star C P b := by
    rw [ProbabilityTheory.uncensoredSubdist_def, measureReal_congr hset_ae]
    congr 1
    ext ω
    exact simEventIndicator_eq_one_iff
  rw [hind_eq, uncensoredSubdist_sim_eq_intervalIntegral η₁₀ η₁₁ η₂₀ η₂₁ v₁ hα hlam hb
    hU hC hIndepUC b]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le hb.le] at hu
  congr 1
  split_ifs with h0 hbu
  · have hu0 : u = 0 := le_antisymm h0 hu.1
    simp [hu0]
  · have hub : u = b := le_antisymm hu.2 hbu
    simp [hub, div_self hb.ne']
  · rfl

/-- Joint intended-domain non-vacuity witness realizing the closed-form GMOL quantile, Bowley
skewness, Moors kurtosis, and inverse-transform right-censored regression law on the explicit
product probability space `(ℝ × ℝ, (uniformMeasure 0 1).prod (uniformMeasure 0 10))` at
`α = 1 / 2`, `lam = 3 / 10`, `η₁₀ = 3 / 5`, `η₁₁ = 4 / 5`, `η₂₀ = 1 / 5`, `η₂₁ = 2 / 5`, and
covariate `v₁ = 1 / 2` (`b = 10`). -/
theorem gmol_quantile_simulation_nonvacuity :
    let α : ℝ := 1 / 2
    let lam : ℝ := 3 / 10
    let τ_sim := simShapeParam (1 / 5) (2 / 5) (1 / 2)
    let β_sim := simScaleParam (3 / 5) (4 / 5) (1 / 2)
    let P : MeasureTheory.Measure (ℝ × ℝ) :=
      (TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 10)
    let X_star : ℝ × ℝ → ℝ := fun ω ↦ gmolQuantileFormula α lam τ_sim β_sim ω.1
    α ∈ Set.Ioc 0 1 ∧
      lam ∈ Set.Icc 0 1 ∧
      α ≠ 1 ∧
      lam ≠ 1 ∧
      0 < τ_sim ∧
      0 < β_sim ∧
      IsProbabilityMeasure P ∧
      (∀ u ∈ Set.Ioo 0 1,
        (gmolMeasure α lam τ_sim β_sim).quantile u = gmolQuantileFormula α lam τ_sim β_sim u ∧
          gmolCdf α lam τ_sim β_sim (gmolQuantileFormula α lam τ_sim β_sim u) = u) ∧
      bowleySkewness (gmolMeasure α lam τ_sim β_sim) ∈ Set.Ioo (-1) 1 ∧
      0 < moorsKurtosis (gmolMeasure α lam τ_sim β_sim) ∧
      HasLaw X_star (gmolMeasure α lam τ_sim β_sim) P ∧
      ∀ t : ℝ,
        ProbabilityTheory.survivalFun
            (P.map (ProbabilityTheory.censoredTime X_star Prod.snd)) t =
          (1 - gmolCdf α lam τ_sim β_sim t) *
            (if t ≤ 0 then 1 else if (10 : ℝ) ≤ t then 0 else 1 - t / 10) := by
  intro α lam τ_sim β_sim P X_star
  have hα : α ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hlam : lam ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hτ : 0 < τ_sim := simShapeParam_pos (1 / 5) (2 / 5) (1 / 2)
  have hβ : 0 < β_sim := simScaleParam_pos (3 / 5) (4 / 5) (1 / 2)
  have hprob1 : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprob10 : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 10) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hprobP : IsProbabilityMeasure P := inferInstance
  have hU : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (TauCeti.Probability.uniformMeasure 0 1) P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hC : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (TauCeti.Probability.uniformMeasure 0 10) P :=
    ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hIndepUC : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    indepFun_prod measurable_id measurable_id
  have hsim := survivalFun_map_censoredTime_gmol_of_hasLaw_uniform (3 / 5) (4 / 5) (1 / 5) (2 / 5)
    (1 / 2) hα hlam (by norm_num : (0 : ℝ) < 10) hU hC hIndepUC
  refine ⟨hα, hlam, by norm_num, by norm_num, hτ, hβ, hprobP, ?_,
    bowleySkewness_gmolMeasure_mem_Ioo hα hlam hτ hβ,
    moorsKurtosis_gmolMeasure_pos hα hlam hτ hβ,
    hsim.1, hsim.2.2.2.1⟩
  intro u hu
  exact ⟨quantile_gmolMeasure_eq_formula hα hlam hτ hβ hu,
    gmolCdf_gmolQuantileFormula hα hlam hτ hβ hu⟩

end SimulationMechanism

end Papers.arxiv_2510_13605
