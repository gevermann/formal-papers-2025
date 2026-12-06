module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Anthony J. Kearsley,
   "Inequalities for Optimization of Classification Algorithms: A Perspective Motivated by
   Diagnostic Testing", arXiv:2508.01065 (v1), https://arxiv.org/abs/2508.01065. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2508_01065.Defs
public import Papers.arxiv_2508_01065.WaterLeveling

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Density

/-!
# Noise Sensitivity Examples from Section 5.2

This module formalizes the two Gaussian noise sensitivity examples from Section 5.2 of Patrone and
Kearsley (`arXiv:2508.01065v1`):
- **Example 2: Noise increasing accuracy for a non-optimal partition (Section 5.2, Eq. 68)**:
  A two-piece density and a far-separated uniform density on the fixed partition `(-∞, 1), [1, ∞)`
  where adding Gaussian noise strictly reduces `maxGershgorinRadius` below `2 / 5`, together with
  the exact remainder formula and exponentially small remainder bound.
- **Example 3: Competition of scales (Section 5.2, Eqs. 69a–72b)**: Symmetric shifted unit-variance
  Gaussians under additive Gaussian noise, convolution bridge for `sSq ≥ 0`, optimality of the
  zero-threshold partition at every noise variance, strict monotonicity of `ρ_max*(s^2)`, and its
  limiting values at `0` and `∞`.

## Main declarations

- `Papers.«arxiv-2508.01065».twoPiecePDF₁`, `Papers.«arxiv-2508.01065».shiftedUniformPDF₂`,
  `Papers.«arxiv-2508.01065».fixedThresholdPartition`,
  `Papers.«arxiv-2508.01065».noise_decreases_maxGershgorinRadius_nonoptimal`,
  `Papers.«arxiv-2508.01065».example2_remainder_eq_and_bound`: Example 2 (Eq. 68).
- `Papers.«arxiv-2508.01065».shiftedGaussPDF₁`, `Papers.«arxiv-2508.01065».shiftedGaussPDF₂`,
  `Papers.«arxiv-2508.01065».zeroThresholdPartition`,
  `Papers.«arxiv-2508.01065».zeroThresholdPartition_waterLevel_optimal`,
  `Papers.«arxiv-2508.01065».conv1DPDF`,
  `Papers.«arxiv-2508.01065».conv1DPDF_gaussian_shiftedGaussPDF₁`,
  `Papers.«arxiv-2508.01065».conv1DPDF_gaussian_shiftedGaussPDF₂`,
  `Papers.«arxiv-2508.01065».scaleCompNoisyPDF`,
  `Papers.«arxiv-2508.01065».zeroThresholdPartition_waterLevel_optimal_noisy`,
  `Papers.«arxiv-2508.01065».scaleCompOptRadius`,
  `Papers.«arxiv-2508.01065».scaleCompOptRadius_strictMono`,
  `Papers.«arxiv-2508.01065».tendsto_scaleCompOptRadius_zero`,
  `Papers.«arxiv-2508.01065».tendsto_scaleCompOptRadius_atTop`: Example 3 (Eqs. 69a–72b).

## Source correspondence

- `subsec:noise`, Example 2, Eq. (68) (`Assay_Inequalities_7_02.tex`, lines 696–721):
  `twoPiecePDF₁`, `shiftedUniformPDF₂`, `fixedThresholdPartition`,
  `maxGershgorinRadius_fixedThresholdPartition`, `noise_decreases_maxGershgorinRadius_nonoptimal`,
  `example2_remainder_eq_and_bound`.
- Example 3, Eqs. (69a)–(72b) (lines 727–750):
  `shiftedGaussPDF₁`, `shiftedGaussPDF₂`, `zeroThresholdPartition`,
  `zeroThresholdPartition_waterLevel_optimal`, `conv1DPDF`,
  `conv1DPDF_gaussian_shiftedGaussPDF₁`, `conv1DPDF_gaussian_shiftedGaussPDF₂`,
  `scaleCompNoisyPDF`, `zeroThresholdPartition_waterLevel_optimal_noisy`, `scaleCompOptRadius`,
  `scaleCompOptRadius_strictMono`, `tendsto_scaleCompOptRadius_zero`,
  `tendsto_scaleCompOptRadius_atTop`.
-/

public section

open Filter Function Matrix MeasureTheory Set Topology
open scoped Convolution

namespace Papers.arxiv_2508_01065

/-! ### Section 5.2, Example 2: Noise Increasing Accuracy for a Non-Optimal Partition -/

/-- Two-piece disjoint uniform density `p₁(r)` supported on `[0, 3 / 5] ∪ [1, 7 / 5]` (Eq. 68). -/
@[nolint defsWithUnderscore]
noncomputable def twoPiecePDF₁ (r : ℝ) : ℝ :=
  if (0 ≤ r ∧ r ≤ 3 / 5) ∨ (1 ≤ r ∧ r ≤ 7 / 5) then 1 else 0

/-- Unfolding lemma for `twoPiecePDF₁`. -/
lemma twoPiecePDF₁_def :
    twoPiecePDF₁ = fun r ↦ if (0 ≤ r ∧ r ≤ 3 / 5) ∨ (1 ≤ r ∧ r ≤ 7 / 5) then 1 else 0 := by
  unfold twoPiecePDF₁; rfl

/-- Pointwise evaluation of `twoPiecePDF₁`. -/
@[simp]
lemma twoPiecePDF₁_apply (r : ℝ) :
    twoPiecePDF₁ r = if (0 ≤ r ∧ r ≤ 3 / 5) ∨ (1 ≤ r ∧ r ≤ 7 / 5) then 1 else 0 := by
  unfold twoPiecePDF₁; rfl

/-- Far-separated uniform density `p₂(r)` supported on `[10, 11]` (Section 5.2, line 708). -/
@[nolint defsWithUnderscore]
noncomputable def shiftedUniformPDF₂ (r : ℝ) : ℝ :=
  if 10 ≤ r ∧ r ≤ 11 then 1 else 0

/-- Unfolding lemma for `shiftedUniformPDF₂`. -/
lemma shiftedUniformPDF₂_def :
    shiftedUniformPDF₂ = fun r ↦ if 10 ≤ r ∧ r ≤ 11 then 1 else 0 := by
  unfold shiftedUniformPDF₂; rfl

/-- Pointwise evaluation of `shiftedUniformPDF₂`. -/
@[simp]
lemma shiftedUniformPDF₂_apply (r : ℝ) :
    shiftedUniformPDF₂ r = if 10 ≤ r ∧ r ≤ 11 then 1 else 0 := by
  unfold shiftedUniformPDF₂; rfl

/-- Non-optimal fixed threshold partition `D₁ = (-∞, 1)`, `D₂ = [1, ∞)` (Section 5.2, line 714). -/
@[nolint defsWithUnderscore]
def fixedThresholdPartition : Fin 2 → Set ℝ :=
  ![Set.Iio 1, Set.Ici 1]

private lemma inter_Iio_Icc_of_lt {a b c : ℝ} (hc : c < b) :
    Set.Iio b ∩ Set.Icc a c = Set.Icc a c := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨h2.trans_lt hc, h1, h2⟩⟩

private lemma inter_Ici_Icc_of_le {a c d : ℝ} (ha : a ≤ c) :
    Set.Ici a ∩ Set.Icc c d = Set.Icc c d := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h1, h2⟩ ↦ ⟨ha.trans h1, h1, h2⟩⟩

private lemma twoPiecePDF₁_eq_add_indicator :
    twoPiecePDF₁ =
      (Set.Icc (0 : ℝ) (3 / 5)).indicator (fun _ ↦ (1 : ℝ)) +
        (Set.Icc (1 : ℝ) (7 / 5)).indicator (fun _ ↦ (1 : ℝ)) := by
  ext r
  simp only [twoPiecePDF₁_apply, Pi.add_apply, Set.indicator_apply, Set.mem_Icc]
  by_cases h1 : 0 ≤ r ∧ r ≤ 3 / 5
  · have h2 : ¬(1 ≤ r ∧ r ≤ 7 / 5) := fun ⟨hr, _⟩ ↦ by linarith [h1.2]
    simp [h1, h2]
  · by_cases h2 : 1 ≤ r ∧ r ≤ 7 / 5
    · simp [h1, h2]
    · simp [h1, h2]

private lemma shiftedUniformPDF₂_eq_indicator :
    shiftedUniformPDF₂ = (Set.Icc (10 : ℝ) 11).indicator (fun _ ↦ (1 : ℝ)) := by
  ext r; simp [shiftedUniformPDF₂_apply, Set.indicator_apply]

/-- `twoPiecePDF₁` is a valid conditional PDF on `ℝ` with respect to Lebesgue measure. -/
theorem isCondPDF_twoPiecePDF₁ : IsCondPDF volume twoPiecePDF₁ := by
  rw [isCondPDF_iff]
  refine ⟨by rw [twoPiecePDF₁_eq_add_indicator]; exact (measurable_const.indicator
      measurableSet_Icc).add (measurable_const.indicator measurableSet_Icc),
    fun r ↦ by rw [twoPiecePDF₁_apply]; split_ifs <;> norm_num, ?_⟩
  rw [twoPiecePDF₁_eq_add_indicator, Pi.add_def,
    integral_add (continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc)
      (continuousOn_const.integrableOn_Icc.integrable_indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    Real.volume_real_Icc, Real.volume_real_Icc]
  norm_num

/-- `shiftedUniformPDF₂` is a valid conditional PDF on `ℝ` with respect to Lebesgue measure. -/
theorem isCondPDF_shiftedUniformPDF₂ : IsCondPDF volume shiftedUniformPDF₂ := by
  rw [isCondPDF_iff]
  refine ⟨?_, fun r ↦ by rw [shiftedUniformPDF₂_apply]; split_ifs <;> norm_num, ?_⟩
  · rw [shiftedUniformPDF₂_eq_indicator]; exact measurable_const.indicator measurableSet_Icc
  · rw [shiftedUniformPDF₂_eq_indicator, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc]
    norm_num

/-- `fixedThresholdPartition` is a measurable partition of `ℝ`. -/
theorem isMeasurablePartition_fixedThresholdPartition :
    IsMeasurablePartition fixedThresholdPartition := by
  rw [isMeasurablePartition_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro j; fin_cases j
    · exact measurableSet_Iio
    · exact measurableSet_Ici
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fixedThresholdPartition, Set.disjoint_left]
  · ext r; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hr : r < 1
    · exact ⟨0, hr⟩
    · exact ⟨1, not_lt.mp hr⟩

/-- Without noise (`s = 0`), `fixedThresholdPartition` gives `maxGershgorinRadius = 2 / 5`
(Section 5.2, line 714). -/
theorem maxGershgorinRadius_fixedThresholdPartition :
    maxGershgorinRadius
        (confusionMatrix volume ![twoPiecePDF₁, shiftedUniformPDF₂] fixedThresholdPartition) =
      2 / 5 := by
  let P := confusionMatrix volume ![twoPiecePDF₁, shiftedUniformPDF₂] fixedThresholdPartition
  have hP00 : P 0 0 = 3 / 5 := by
    have h00 : P 0 0 = ∫ r in Set.Iio 1, twoPiecePDF₁ r := by
      simp [P, confusionMatrix_apply, fixedThresholdPartition]
    rw [h00]
    have heq : EqOn twoPiecePDF₁ ((Set.Icc (0 : ℝ) (3 / 5)).indicator (fun _ ↦ (1 : ℝ)))
        (Set.Iio 1) := by
      intro r hr; rw [Set.mem_Iio] at hr
      rw [twoPiecePDF₁_apply, Set.indicator_apply]
      by_cases h1 : 0 ≤ r ∧ r ≤ 3 / 5
      · have hmem : r ∈ Set.Icc (0 : ℝ) (3 / 5) := h1
        simp [h1, hmem]
      · have h2 : ¬(1 ≤ r ∧ r ≤ 7 / 5) := fun ⟨h, _⟩ ↦ hr.not_ge h
        have hmem : r ∉ Set.Icc (0 : ℝ) (3 / 5) := h1
        simp [h1, h2, hmem]
    rw [setIntegral_congr_fun measurableSet_Iio heq,
      setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      inter_Iio_Icc_of_lt (by norm_num), Real.volume_real_Icc]
    norm_num
  have hP11 : P 1 1 = 1 := by
    have h11 : P 1 1 = ∫ r in Set.Ici 1, shiftedUniformPDF₂ r := by
      simp [P, confusionMatrix_apply, fixedThresholdPartition]
    rw [h11]
    have heq : EqOn shiftedUniformPDF₂ ((Set.Icc (10 : ℝ) 11).indicator (fun _ ↦ (1 : ℝ)))
        (Set.Ici 1) := by
      intro r _; simp [shiftedUniformPDF₂_apply, Set.indicator_apply]
    rw [setIntegral_congr_fun measurableSet_Ici heq,
      setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      inter_Ici_Icc_of_le (by norm_num), Real.volume_real_Icc]
    norm_num
  change maxGershgorinRadius P = 2 / 5
  apply le_antisymm
  · rw [maxGershgorinRadius_le_iff]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [gershgorinColRadius_apply, hP00]; norm_num
    · rw [gershgorinColRadius_apply, hP11]; norm_num
  · have h0 := gershgorinColRadius_le_maxGershgorinRadius P 0
    rw [gershgorinColRadius_apply, hP00] at h0; linarith

private lemma two_lt_sqrt_two_pi : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
  have hsq : (2 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_d2]
  calc
    (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt (2 * Real.pi) := Real.sqrt_lt_sqrt (by norm_num) hsq

private lemma sqrt_two_pi_lt_251_div_100 : Real.sqrt (2 * Real.pi) < 251 / 100 := by
  have hsq : 2 * Real.pi < (251 / 100 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
  calc
    Real.sqrt (2 * Real.pi) < Real.sqrt ((251 / 100 : ℝ) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hsq
    _ = 251 / 100 := Real.sqrt_sq (by norm_num)

private lemma integrable_gaussianKernel_mul {p : ℝ → ℝ} (hp : IsCondPDF volume p)
    {v : NNReal} (hv : v ≠ 0) :
    Integrable (fun z : ℝ × ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v (z.1 - z.2) * p z.2)
      (volume.prod volume) := by
  have hmeas : Measurable
      (fun z : ℝ × ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v (z.1 - z.2) * p z.2) :=
    ((ProbabilityTheory.measurable_gaussianPDFReal 0 v).comp
      (measurable_fst.sub measurable_snd)).mul (hp.measurable.comp measurable_snd)
  have hnn : ∀ z : ℝ × ℝ,
      0 ≤ ProbabilityTheory.gaussianPDFReal 0 v (z.1 - z.2) * p z.2 := fun z ↦
    mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 v _) (hp.nonneg z.2)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  simp_rw [Real.eNorm_eq_ofReal (hnn _)]
  rw [lintegral_prod_symm _ hmeas.ennreal_ofReal.aemeasurable]
  have hinner : ∀ x : ℝ,
      (∫⁻ r : ℝ, ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 v (r - x) * p x)) =
        ENNReal.ofReal (p x) := by
    intro x
    have hcongr :
        (fun r : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 v (r - x) * p x)) =
        fun r : ℝ ↦
          ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal x v r) * ENNReal.ofReal (p x) := by
      ext r
      rw [ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg 0 v _),
        ProbabilityTheory.gaussianPDFReal_sub, zero_add]
    rw [hcongr,
      lintegral_mul_const _ (ProbabilityTheory.measurable_gaussianPDFReal x v).ennreal_ofReal,
      ProbabilityTheory.lintegral_gaussianPDFReal_eq_one x hv, one_mul]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all _ hp.nonneg),
    hp.integral_eq_one]
  exact ENNReal.ofReal_lt_top

private lemma setIntegral_conv_eq {p : ℝ → ℝ} (hp : IsCondPDF volume p)
    {v : NNReal} (hv : v ≠ 0) {D : Set ℝ} (hD : MeasurableSet D) :
    (∫ r in D, ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (r - x) * p x) =
      ∫ x : ℝ, p x * ∫ r in D, ProbabilityTheory.gaussianPDFReal x v r := by
  have hint := integrable_gaussianKernel_mul hp hv
  have hind : Integrable
      (fun z : ℝ × ℝ ↦ (D ×ˢ (Set.univ : Set ℝ)).indicator
        (fun w : ℝ × ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v (w.1 - w.2) * p w.2) z)
      (volume.prod volume) :=
    hint.indicator (hD.prod MeasurableSet.univ)
  have hlhs : (∫ r in D, ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 v (r - x) * p x) =
      ∫ z : ℝ × ℝ, (D ×ˢ (Set.univ : Set ℝ)).indicator
        (fun w : ℝ × ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v (w.1 - w.2) * p w.2) z
        ∂(volume.prod volume) := by
    rw [integral_prod _ hind, ← integral_indicator hD]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    by_cases hr : r ∈ D <;> simp [hr]
  rw [hlhs, integral_prod_symm _ hind]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hinner : (fun r : ℝ ↦ (D ×ˢ (Set.univ : Set ℝ)).indicator
      (fun w : ℝ × ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 v (w.1 - w.2) * p w.2) (r, x)) =
      D.indicator (fun r : ℝ ↦ p x * ProbabilityTheory.gaussianPDFReal x v r) := by
    ext r; by_cases hr : r ∈ D <;> simp [hr, ProbabilityTheory.gaussianPDFReal_sub, mul_comm]
  dsimp only
  rw [hinner, integral_indicator hD, integral_const_mul]

private lemma gaussian_upperTail_le {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    (∫ u in Set.Ioi c, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (s ^ 2)) u) ≤
      (s / (c * Real.sqrt (2 * Real.pi))) * Real.exp (-c ^ 2 / (2 * s ^ 2)) := by
  let v : NNReal := Real.toNNReal (s ^ 2)
  have hv_coe : (v : ℝ) = s ^ 2 := Real.coe_toNNReal _ (sq_nonneg s)
  have hsqrt_v : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt (2 * Real.pi) * s := by
    rw [hv_coe, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  let A : ℝ := s / (c * Real.sqrt (2 * Real.pi))
  have hderiv : ∀ u : ℝ, HasDerivAt
      (fun t : ℝ ↦ -A * Real.exp (-t ^ 2 / (2 * s ^ 2)))
      ((u / c) * ProbabilityTheory.gaussianPDFReal 0 v u) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * s ^ 2)) (-u / s ^ 2) u :=
      ((((hasDerivAt_id u).pow 2).neg).div_const (2 * s ^ 2)).congr_deriv (by simp; ring)
    have h2 := ((Real.hasDerivAt_exp _).comp u h1).const_mul (-A)
    refine h2.congr_deriv ?_
    rw [ProbabilityTheory.gaussianPDFReal_def, hsqrt_v, hv_coe]
    dsimp [A]
    simp only [sub_zero]
    have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne2 : s ≠ 0 := hs.ne'
    have hne3 : c ≠ 0 := hc.ne'
    field_simp
  have htend : Tendsto (fun t : ℝ ↦ -A * Real.exp (-t ^ 2 / (2 * s ^ 2))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / (2 * s ^ 2)) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).atBot_div_const
        (mul_pos two_pos (sq_pos_of_pos hs))
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (-A)
  have hint_int : IntegrableOn
      (fun u : ℝ ↦ (u / c) * ProbabilityTheory.gaussianPDFReal 0 v u) (Set.Ioi c) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun u _ ↦ hderiv u)
      (fun u hu ↦ mul_nonneg (div_nonneg (le_trans hc.le (le_of_lt hu)) hc.le)
        (ProbabilityTheory.gaussianPDFReal_nonneg 0 v u))
      htend
  have hint_major :
      (∫ u in Set.Ioi c, (u / c) * ProbabilityTheory.gaussianPDFReal 0 v u) =
        A * Real.exp (-c ^ 2 / (2 * s ^ 2)) := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ ↦ hderiv u)
      (fun u hu ↦ mul_nonneg (div_nonneg (le_trans hc.le (le_of_lt hu)) hc.le)
        (ProbabilityTheory.gaussianPDFReal_nonneg 0 v u))
      htend]
    ring
  calc
    (∫ u in Set.Ioi c, ProbabilityTheory.gaussianPDFReal 0 v u)
      ≤ ∫ u in Set.Ioi c, (u / c) * ProbabilityTheory.gaussianPDFReal 0 v u := by
          refine setIntegral_mono_on (ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn
            hint_int measurableSet_Ioi fun u hu ↦ ?_
          rw [Set.mem_Ioi] at hu
          exact le_mul_of_one_le_left (ProbabilityTheory.gaussianPDFReal_nonneg 0 v u)
            ((one_le_div hc).mpr hu.le)
    _ = A * Real.exp (-c ^ 2 / (2 * s ^ 2)) := hint_major

private lemma stdGaussian_integral_Ioi_zero :
    (∫ u in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u) = 1 / 2 := by
  have heven : ∫ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 |u| =
      ∫ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 u := by
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    simp [ProbabilityTheory.gaussianPDFReal_def, sq_abs]
  have h2 := integral_comp_abs (f := ProbabilityTheory.gaussianPDFReal 0 1)
  rw [heven, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h2
  linarith

private lemma gaussian_Iio_shift_eq_std_Ioi {s x b : ℝ} (hs : 0 < s) :
    (∫ r in Set.Iio b, ProbabilityTheory.gaussianPDFReal x (Real.toNNReal (s ^ 2)) r) =
      ∫ u in Set.Ioi ((x - b) / s), ProbabilityTheory.gaussianPDFReal 0 1 u := by
  let v : NNReal := Real.toNNReal (s ^ 2)
  have hv_coe : (v : ℝ) = s ^ 2 := Real.coe_toNNReal _ (sq_nonneg s)
  have hsqrt_v : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt (2 * Real.pi) * s := by
    rw [hv_coe, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have hneg : (∫ r in Set.Iio b, ProbabilityTheory.gaussianPDFReal x v r) =
      ∫ y in Set.Ioi (-b), ProbabilityTheory.gaussianPDFReal (-x) v y := by
    have h1 := integral_comp_neg_Iic b (fun y : ℝ ↦ ProbabilityTheory.gaussianPDFReal (-x) v y)
    rw [← integral_Iic_eq_integral_Iio, ← h1]
    refine setIntegral_congr_fun measurableSet_Iic fun r _ ↦ ?_
    simp only [ProbabilityTheory.gaussianPDFReal_def]
    congr 2; ring
  rw [hneg]
  calc
    (∫ y in Set.Ioi (-b), ProbabilityTheory.gaussianPDFReal (-x) v y)
      = ∫ y in Set.Ioi (-b),
          s⁻¹ * ProbabilityTheory.gaussianPDFReal 0 1 ((y + x) * s⁻¹) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
            hsqrt_v, hv_coe]
          simp only [NNReal.coe_one, mul_one]
          have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hne2 : s ≠ 0 := hs.ne'
          have harg : -(y - -x) ^ 2 / (2 * s ^ 2) = -((y + x) * s⁻¹ - 0) ^ 2 / 2 := by
            field_simp; ring
          rw [harg, Real.sqrt_mul (by positivity)]
          field_simp
    _ = s⁻¹ * ∫ y in Set.Ioi (-b), ProbabilityTheory.gaussianPDFReal 0 1 ((y + x) * s⁻¹) :=
          integral_const_mul _ _
    _ = s⁻¹ * ∫ u in Set.Ioi (x - b), ProbabilityTheory.gaussianPDFReal 0 1 (u * s⁻¹) := by
          congr 1
          rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
            ← integral_add_right_eq_self
              (fun u : ℝ ↦ (Set.Ioi (x - b)).indicator
                (fun w : ℝ ↦ ProbabilityTheory.gaussianPDFReal 0 1 (w * s⁻¹)) u) x]
          congr 1; ext y; simp only [Set.indicator_apply, Set.mem_Ioi]
          split_ifs <;> linarith
    _ = ∫ u in Set.Ioi ((x - b) * s⁻¹), ProbabilityTheory.gaussianPDFReal 0 1 u := by
          have h1 := integral_comp_mul_right_Ioi (ProbabilityTheory.gaussianPDFReal 0 1)
            (x - b) (inv_pos.mpr hs)
          rw [inv_inv, smul_eq_mul] at h1
          rw [h1, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
    _ = ∫ u in Set.Ioi ((x - b) / s), ProbabilityTheory.gaussianPDFReal 0 1 u := by
          rw [div_eq_mul_inv]

private lemma stdGaussian_tail_complement {z : ℝ} :
    (∫ u in Set.Ioi (-z), ProbabilityTheory.gaussianPDFReal 0 1 u) =
      1 - ∫ u in Set.Ioi z, ProbabilityTheory.gaussianPDFReal 0 1 u := by
  have h1 : (∫ u in Set.Ioi (-z), ProbabilityTheory.gaussianPDFReal 0 1 u) =
      ∫ u in Set.Iic z, ProbabilityTheory.gaussianPDFReal 0 1 u := by
    rw [← integral_comp_neg_Iic z (ProbabilityTheory.gaussianPDFReal 0 1)]
    refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
    simp [ProbabilityTheory.gaussianPDFReal_def]
  rw [h1]
  have huniv : (∫ u in Set.Iic z, ProbabilityTheory.gaussianPDFReal 0 1 u) +
      (∫ u in Set.Ioi z, ProbabilityTheory.gaussianPDFReal 0 1 u) =
      ∫ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 u := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  rw [ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero] at huniv
  linarith

private lemma stdGaussian_tail_antitone {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    (∫ u in Set.Ioi z₂, ProbabilityTheory.gaussianPDFReal 0 1 u) ≤
      ∫ u in Set.Ioi z₁, ProbabilityTheory.gaussianPDFReal 0 1 u :=
  setIntegral_mono_set (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
    (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
    (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hz))

private lemma stdGaussian_tail_strictAnti {z₁ z₂ : ℝ} (hz : z₁ < z₂) :
    (∫ u in Set.Ioi z₂, ProbabilityTheory.gaussianPDFReal 0 1 u) <
      ∫ u in Set.Ioi z₁, ProbabilityTheory.gaussianPDFReal 0 1 u := by
  have hsplit : Set.Ioi z₁ = Set.Ioc z₁ z₂ ∪ Set.Ioi z₂ := (Set.Ioc_union_Ioi_eq_Ioi hz.le).symm
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
  have hpos : 0 < ∫ u in Set.Ioc z₁ z₂, ProbabilityTheory.gaussianPDFReal 0 1 u := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
    have hsupp : Function.support (ProbabilityTheory.gaussianPDFReal 0 1) = Set.univ := by
      ext u; simp [(ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero).ne']
    rw [hsupp, Set.univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hz)
  linarith

private lemma stdGaussian_tail_eq_half_sub_intervalIntegral (z : ℝ) :
    (∫ u in Set.Ioi z, ProbabilityTheory.gaussianPDFReal 0 1 u) =
      (1 / 2 : ℝ) - ∫ u in (0 : ℝ)..z, ProbabilityTheory.gaussianPDFReal 0 1 u := by
  have htot : (∫ u in Set.Iic z, ProbabilityTheory.gaussianPDFReal 0 1 u) +
      (∫ u in Set.Ioi z, ProbabilityTheory.gaussianPDFReal 0 1 u) = 1 := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero]
  have hhalf : (∫ u in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u) = 1 / 2 := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (ProbabilityTheory.gaussianPDFReal 0 1)
    rw [neg_zero] at hcomp; rw [← hcomp]
    have hsymm : (∫ x in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 (-x)) =
        ∫ u in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        simp [ProbabilityTheory.gaussianPDFReal_def]
    rw [hsymm, stdGaussian_integral_Ioi_zero]
  have hint_diff : (∫ u in Set.Iic z, ProbabilityTheory.gaussianPDFReal 0 1 u) -
      (∫ u in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u) =
      ∫ u in (0 : ℝ)..z, ProbabilityTheory.gaussianPDFReal 0 1 u := by
    rcases le_total 0 z with hz | hz
    · rw [intervalIntegral.integral_of_le hz, ← Set.Iic_union_Ioc_eq_Iic hz,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
      ring
    · rw [intervalIntegral.integral_of_ge hz, ← Set.Iic_union_Ioc_eq_Iic hz,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
          (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
      ring
  linarith

private lemma continuous_stdGaussian_tail :
    Continuous fun z : ℝ ↦ ∫ u in Set.Ioi z, ProbabilityTheory.gaussianPDFReal 0 1 u := by
  have heq : (fun z : ℝ ↦ ∫ u in Set.Ioi z, ProbabilityTheory.gaussianPDFReal 0 1 u) =
      fun z : ℝ ↦ (1 / 2 : ℝ) - ∫ u in (0 : ℝ)..z, ProbabilityTheory.gaussianPDFReal 0 1 u :=
    funext stdGaussian_tail_eq_half_sub_intervalIntegral
  rw [heq]
  exact continuous_const.sub (intervalIntegral.continuous_primitive
    (fun u w ↦ (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable) 0)

private lemma stdGaussian_tail_four_fifths_lt :
    (∫ u in Set.Ioi (4 / 5 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u) < 11 / 50 := by
  rw [stdGaussian_tail_eq_half_sub_intervalIntegral]
  let C : ℝ := 1 / Real.sqrt (2 * Real.pi)
  have hC_gt : (100 / 251 : ℝ) < C := by
    dsimp [C]; rw [one_div, show (100 / 251 : ℝ) = (251 / 100 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr sqrt_two_pi_lt_251_div_100
  have hpoly_le : ∀ u : ℝ, C * (1 - u ^ 2 / 2) ≤ ProbabilityTheory.gaussianPDFReal 0 1 u := by
    intro u
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have hexp : 1 - u ^ 2 / 2 ≤ Real.exp (-u ^ 2 / 2) := by
      linarith [Real.add_one_le_exp (-u ^ 2 / 2)]
    rw [show C = (Real.sqrt (2 * Real.pi))⁻¹ by simp [C]]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have hpoly_int : (∫ u in (0 : ℝ)..(4 / 5), C * (1 - u ^ 2 / 2)) = C * (268 / 375) := by
    have hderiv : ∀ u : ℝ,
        HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 6) (1 - u ^ 2 / 2) u := fun u ↦
      ((hasDerivAt_id u).sub (((hasDerivAt_id u).pow 3).div_const 6)).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
        ((by fun_prop : Continuous fun u : ℝ ↦ 1 - u ^ 2 / 2).intervalIntegrable 0 (4 / 5))]
    norm_num
  have hmono : (∫ u in (0 : ℝ)..(4 / 5), C * (1 - u ^ 2 / 2)) ≤
      ∫ u in (0 : ℝ)..(4 / 5), ProbabilityTheory.gaussianPDFReal 0 1 u :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun u : ℝ ↦ C * (1 - u ^ 2 / 2)).intervalIntegrable 0 (4 / 5))
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable
      fun u _ ↦ hpoly_le u
  linarith

private lemma tail_diff_pos_of_ge_two_fifths {a : ℝ} (ha : 2 / 5 ≤ a) :
    let T : ℝ → ℝ := fun z ↦ ∫ u in Set.Ioi z, ProbabilityTheory.gaussianPDFReal 0 1 u
    (∫ z in Set.Ioo a (5 * a / 2), T z) < ∫ z in Set.Ioo 0 a, T z := by
  intro T
  have ha_pos : 0 < a := by linarith
  have hT_cont : Continuous T := continuous_stdGaussian_tail
  have hshift : (∫ z in Set.Ioo a (2 * a), T z) = ∫ z in Set.Ioo 0 a, T (z + a) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le ha_pos.le,
      intervalIntegral.integral_comp_add_right T a]
    ring_nf
  have hsplit_rhs : (∫ z in Set.Ioo a (5 * a / 2), T z) =
      (∫ z in Set.Ioo a (2 * a), T z) + ∫ z in Set.Ioo (2 * a) (5 * a / 2), T z := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,
      ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le (le_refl (2 * a))) measurableSet_Ioc
        hT_cont.integrableOn_Ioc hT_cont.integrableOn_Ioc,
      Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
  have hsub_lhs : (∫ z in Set.Ioo 0 a, T z) - (∫ z in Set.Ioo a (2 * a), T z) =
      ∫ z in Set.Ioo 0 a, (T z - T (z + a)) := by
    rw [hshift]
    exact (integral_sub (hT_cont.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self)
      (((hT_cont.comp (continuous_id.add continuous_const)).integrableOn_Ioc).mono_set
        Set.Ioo_subset_Ioc_self)).symm
  have htail_upper : (∫ z in Set.Ioo (2 * a) (5 * a / 2), T z) ≤ (a / 2) * T (2 * a) := by
    calc
      (∫ z in Set.Ioo (2 * a) (5 * a / 2), T z)
        ≤ ∫ _z in Set.Ioo (2 * a) (5 * a / 2), T (2 * a) :=
            setIntegral_mono_on (hT_cont.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self)
              (continuousOn_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
              measurableSet_Ioo fun z hz ↦ stdGaussian_tail_antitone hz.1.le
      _ = (a / 2) * T (2 * a) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, max_eq_left (by linarith)]
            ring
  have hdiff_eq : ∀ z : ℝ, T z - T (z + a) =
      ∫ u in Set.Ioc z (z + a), ProbabilityTheory.gaussianPDFReal 0 1 u := by
    intro z; dsimp [T]
    have hsp : Set.Ioi z = Set.Ioc z (z + a) ∪ Set.Ioi (z + a) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hsp, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
    ring
  have hphi_anti : ∀ {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ ≤ u₂ →
      ProbabilityTheory.gaussianPDFReal 0 1 u₂ ≤ ProbabilityTheory.gaussianPDFReal 0 1 u₁ := by
    intro u₁ u₂ hu₁ hu
    simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hstep_lb : ∀ z ∈ Set.Ioo 0 a, a * ProbabilityTheory.gaussianPDFReal 0 1 (z + a) ≤
      T z - T (z + a) := by
    intro z hz; rw [hdiff_eq]
    calc
      a * ProbabilityTheory.gaussianPDFReal 0 1 (z + a)
        = ∫ _u in Set.Ioc z (z + a), ProbabilityTheory.gaussianPDFReal 0 1 (z + a) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, max_eq_left (by linarith)]
            ring
      _ ≤ ∫ u in Set.Ioc z (z + a), ProbabilityTheory.gaussianPDFReal 0 1 u :=
            setIntegral_mono_on
              (continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
              measurableSet_Ioc fun u hu ↦ hphi_anti (by linarith [hz.1, hu.1]) hu.2
  by_cases ha_half : 1 / 2 ≤ a
  · have hstrict_tail :
        T (2 * a) < (1 / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 (2 * a) := by
      dsimp [T]
      have hsp : Set.Ioi (2 * a) = Set.Ioc (2 * a) (2 * a + 1) ∪ Set.Ioi (2 * a + 1) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
      have hderiv : ∀ u : ℝ, HasDerivAt
          (fun t : ℝ ↦ -(1 / (2 * a * Real.sqrt (2 * Real.pi))) * Real.exp (-t ^ 2 / 2))
          ((u / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 u) u := by
        intro u
        have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-u) u :=
          ((((hasDerivAt_id u).pow 2).neg).div_const 2).congr_deriv (by simp; ring)
        have h2 := ((Real.hasDerivAt_exp _).comp u h1).const_mul
          (-(1 / (2 * a * Real.sqrt (2 * Real.pi))))
        refine h2.congr_deriv ?_
        simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hne2 : a ≠ 0 := ha_pos.ne'
        field_simp
      have htend : Tendsto
          (fun t : ℝ ↦ -(1 / (2 * a * Real.sqrt (2 * Real.pi))) * Real.exp (-t ^ 2 / 2))
          atTop (𝓝 0) := by
        have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).atBot_div_const
            two_pos
        simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul
          (-(1 / (2 * a * Real.sqrt (2 * Real.pi))))
      have hint_u : IntegrableOn
          (fun u : ℝ ↦ (u / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 u)
          (Set.Ioi (2 * a)) volume :=
        integrableOn_Ioi_deriv_of_nonneg' (fun u _ ↦ hderiv u)
          (fun u hu ↦ mul_nonneg (div_nonneg (by linarith [Set.mem_Ioi.mp hu]) (by positivity))
            (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u))
          htend
      have htail_val :
          (∫ u in Set.Ioi (2 * a), (u / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 u) =
            (1 / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 (2 * a) := by
        rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ ↦ hderiv u)
          (fun u hu ↦ mul_nonneg (div_nonneg (by linarith [Set.mem_Ioi.mp hu]) (by positivity))
            (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u))
          htend]
        simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
        ring
      have hpiece1 :
          (∫ u in Set.Ioc (2 * a) (2 * a + 1), ProbabilityTheory.gaussianPDFReal 0 1 u) <
            ∫ u in Set.Ioc (2 * a) (2 * a + 1),
              (u / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 u := by
        have hsp2 : Set.Ioc (2 * a) (2 * a + 1) =
            Set.Ioc (2 * a) (2 * a + 1 / 2) ∪ Set.Ioc (2 * a + 1 / 2) (2 * a + 1) :=
          (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
        have hdisj2 : Disjoint (Set.Ioc (2 * a) (2 * a + 1 / 2))
            (Set.Ioc (2 * a + 1 / 2) (2 * a + 1)) :=
          Set.Ioc_disjoint_Ioc_of_le (le_refl _)
        have hsubA : Set.Ioc (2 * a) (2 * a + 1 / 2) ⊆ Set.Ioi (2 * a) := fun u hu ↦ hu.1
        have hsubB : Set.Ioc (2 * a + 1 / 2) (2 * a + 1) ⊆ Set.Ioi (2 * a) :=
          fun u hu ↦ lt_trans (by linarith) hu.1
        have ha_le :
            (∫ u in Set.Ioc (2 * a) (2 * a + 1 / 2), ProbabilityTheory.gaussianPDFReal 0 1 u) ≤
              ∫ u in Set.Ioc (2 * a) (2 * a + 1 / 2),
                (u / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 u :=
          setIntegral_mono_on (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
            (hint_u.mono_set hsubA) measurableSet_Ioc fun u hu ↦
              le_mul_of_one_le_left (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u)
                ((one_le_div (by positivity)).mpr hu.1.le)
        have hb_lt : (∫ u in Set.Ioc (2 * a + 1 / 2) (2 * a + 1),
              ProbabilityTheory.gaussianPDFReal 0 1 u) <
            ∫ u in Set.Ioc (2 * a + 1 / 2) (2 * a + 1),
              (u / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 u := by
          let c0 : ℝ := (2 * a + 1 / 2) / (2 * a)
          have hc0_gt : 1 < c0 := (one_lt_div (by positivity)).mpr (by linarith)
          have hpos_int : 0 < ∫ u in Set.Ioc (2 * a + 1 / 2) (2 * a + 1),
              ProbabilityTheory.gaussianPDFReal 0 1 u := by
            rw [setIntegral_pos_iff_support_of_nonneg_ae
              (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
              (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
            have hsupp : Function.support (ProbabilityTheory.gaussianPDFReal 0 1) = Set.univ := by
              ext u; simp [(ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero).ne']
            rw [hsupp, Set.univ_inter, Real.volume_Ioc]
            exact ENNReal.ofReal_pos.mpr (by norm_num)
          have hmul_le : c0 * (∫ u in Set.Ioc (2 * a + 1 / 2) (2 * a + 1),
                ProbabilityTheory.gaussianPDFReal 0 1 u) ≤
              ∫ u in Set.Ioc (2 * a + 1 / 2) (2 * a + 1),
                (u / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 u := by
            rw [← integral_const_mul]
            refine setIntegral_mono_on
              ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn.const_mul c0)
              (hint_u.mono_set hsubB) measurableSet_Ioc fun u hu ↦
                mul_le_mul_of_nonneg_right
                  ((div_le_div_iff_of_pos_right (by positivity)).mpr hu.1.le)
                  (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u)
          nlinarith
        rw [hsp2, setIntegral_union hdisj2 measurableSet_Ioc
            (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
            (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn,
          setIntegral_union hdisj2 measurableSet_Ioc
            (hint_u.mono_set hsubA) (hint_u.mono_set hsubB)]
        linarith
      have hrest :
          (∫ u in Set.Ioi (2 * a + 1), ProbabilityTheory.gaussianPDFReal 0 1 u) ≤
            ∫ u in Set.Ioi (2 * a + 1),
              (u / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 u :=
        setIntegral_mono_on (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
          (hint_u.mono_set (Set.Ioi_subset_Ioi (by linarith))) measurableSet_Ioi
          fun u hu ↦ le_mul_of_one_le_left (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 u)
            ((one_le_div (by positivity)).mpr (by linarith [Set.mem_Ioi.mp hu]))
      rw [hsp, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn
        (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn, ← htail_val]
      rw [hsp, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_u.mono_set Set.Ioc_subset_Ioi_self)
        (hint_u.mono_set (Set.Ioi_subset_Ioi (by linarith)))]
      linarith
    have hlhs_lb : a ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 (2 * a) ≤
        ∫ z in Set.Ioo 0 a, (T z - T (z + a)) := by
      calc
        a ^ 2 * ProbabilityTheory.gaussianPDFReal 0 1 (2 * a)
          = ∫ _z in Set.Ioo 0 a, a * ProbabilityTheory.gaussianPDFReal 0 1 (2 * a) := by
              rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo,
                show a - 0 = a by ring, max_eq_left ha_pos.le]
              ring
        _ ≤ ∫ z in Set.Ioo 0 a, (T z - T (z + a)) :=
              setIntegral_mono_on
                (continuousOn_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
                ((hT_cont.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self).sub
                  (((hT_cont.comp (continuous_id.add continuous_const)).integrableOn_Ioc).mono_set
                    Set.Ioo_subset_Ioc_self))
                measurableSet_Ioo fun z hz ↦
                  (mul_le_mul_of_nonneg_left (hphi_anti (by linarith [hz.1]) (by linarith [hz.2]))
                    ha_pos.le).trans (hstep_lb z hz)
    have hphi_pos : 0 < ProbabilityTheory.gaussianPDFReal 0 1 (2 * a) :=
      ProbabilityTheory.gaussianPDFReal_pos 0 1 (2 * a) one_ne_zero
    have ha_sq_ge : (1 / 4 : ℝ) ≤ a ^ 2 := by nlinarith
    have hmul_a :
        (a / 2) * T (2 * a) < (1 / 4 : ℝ) * ProbabilityTheory.gaussianPDFReal 0 1 (2 * a) := by
      have h1 : (a / 2) * ((1 / (2 * a)) * ProbabilityTheory.gaussianPDFReal 0 1 (2 * a)) =
          (1 / 4 : ℝ) * ProbabilityTheory.gaussianPDFReal 0 1 (2 * a) := by
        have hne : a ≠ 0 := ha_pos.ne'; field_simp; ring
      nlinarith
    nlinarith
  · push Not at ha_half
    let C : ℝ := 1 / Real.sqrt (2 * Real.pi)
    have hC_gt : (100 / 251 : ℝ) < C := by
      dsimp [C]; rw [one_div, show (100 / 251 : ℝ) = (251 / 100 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num) (by positivity)).mpr sqrt_two_pi_lt_251_div_100
    have hlhs_lb : a * (C * (a * (1 - 7 * a ^ 2 / 6))) ≤
        ∫ z in Set.Ioo 0 a, (T z - T (z + a)) := by
      have hquad : ∀ z ∈ Set.Ioo 0 a,
          a * (C * (1 - (z + a) ^ 2 / 2)) ≤ T z - T (z + a) := by
        intro z hz; refine le_trans ?_ (hstep_lb z hz)
        rw [ProbabilityTheory.gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero]
        have hexp : 1 - (z + a) ^ 2 / 2 ≤ Real.exp (-(z + a) ^ 2 / 2) := by
          linarith [Real.add_one_le_exp (-(z + a) ^ 2 / 2)]
        rw [show C = (Real.sqrt (2 * Real.pi))⁻¹ by simp [C]]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) ha_pos.le
      have hint_q : (∫ z in Set.Ioo 0 a, a * (C * (1 - (z + a) ^ 2 / 2))) =
          a * (C * (a * (1 - 7 * a ^ 2 / 6))) := by
        have hderiv : ∀ z : ℝ,
            HasDerivAt (fun x : ℝ ↦ x - (x + a) ^ 3 / 6) (1 - (z + a) ^ 2 / 2) z := fun z ↦
          ((hasDerivAt_id z).sub ((((hasDerivAt_id z).add_const a).pow 3).div_const 6)).congr_deriv
            (by simp; ring)
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha_pos.le,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv z)
            ((by fun_prop : Continuous fun z : ℝ ↦ 1 - (z + a) ^ 2 / 2).intervalIntegrable 0 a)]
        ring
      rw [← hint_q]
      exact setIntegral_mono_on
        ((by fun_prop :
          Continuous fun z : ℝ ↦ a * (C * (1 - (z + a) ^ 2 / 2))).integrableOn_Ioc.mono_set
          Set.Ioo_subset_Ioc_self)
        ((hT_cont.integrableOn_Ioc.mono_set Set.Ioo_subset_Ioc_self).sub
          (((hT_cont.comp (continuous_id.add continuous_const)).integrableOn_Ioc).mono_set
            Set.Ioo_subset_Ioc_self))
        measurableSet_Ioo hquad
    have hT_le : T (2 * a) ≤ 11 / 50 :=
      (stdGaussian_tail_antitone (by linarith)).trans stdGaussian_tail_four_fifths_lt.le
    have h17 : (17 / 24 : ℝ) ≤ 1 - 7 * a ^ 2 / 6 := by nlinarith
    have h1 : (40 / 251 : ℝ) ≤ a * C := by nlinarith
    have h2 : (85 / 753 : ℝ) ≤ (a * C) * (1 - 7 * a ^ 2 / 6) := by nlinarith
    have hnum : (11 / 100 : ℝ) * a < a * (C * (a * (1 - 7 * a ^ 2 / 6))) := by nlinarith
    nlinarith

private lemma toNNReal_sq_ne_zero {s : ℝ} (hs : 0 < s) : Real.toNNReal (s ^ 2) ≠ 0 :=
  ne_of_gt <| NNReal.coe_pos.mp <| by rw [Real.coe_toNNReal _ (sq_nonneg s)]; positivity

private lemma gaussian_Iio_add_Ici_one {v : NNReal} (hv : v ≠ 0) (x : ℝ) :
    (∫ r in Set.Iio (1 : ℝ), ProbabilityTheory.gaussianPDFReal x v r) +
      ∫ r in Set.Ici (1 : ℝ), ProbabilityTheory.gaussianPDFReal x v r = 1 := by
  have hi := ProbabilityTheory.integrable_gaussianPDFReal x v
  rw [← setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hi.integrableOn
    hi.integrableOn, Set.Iio_union_Ici, setIntegral_univ,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one x hv]

private lemma continuous_gaussian_Iio {s : ℝ} (hs0 : 0 < s) (b : ℝ) :
    Continuous fun x : ℝ ↦
      ∫ r in Set.Iio b, ProbabilityTheory.gaussianPDFReal x (Real.toNNReal (s ^ 2)) r := by
  have heq : (fun x : ℝ ↦ ∫ r in Set.Iio b,
        ProbabilityTheory.gaussianPDFReal x (Real.toNNReal (s ^ 2)) r) =
      fun x ↦ (1 / 2 : ℝ) -
        ∫ u in (0 : ℝ)..((x - b) / s), ProbabilityTheory.gaussianPDFReal 0 1 u := by
    ext x; rw [gaussian_Iio_shift_eq_std_Ioi hs0, stdGaussian_tail_eq_half_sub_intervalIntegral]
  exact heq ▸ continuous_const.sub ((intervalIntegral.continuous_primitive
    (fun _ _ ↦ (ProbabilityTheory.integrable_gaussianPDFReal 0 1).intervalIntegrable) 0).comp
    ((continuous_id.sub continuous_const).div_const s))

private lemma example2_P00_eq {s : ℝ} (hs0 : 0 < s) :
    let v : NNReal := Real.toNNReal (s ^ 2)
    let ptilde : Fin 2 → ℝ → ℝ := fun k r ↦
      ∫ x, ProbabilityTheory.gaussianPDFReal 0 v (r - x) *
        ![twoPiecePDF₁, shiftedUniformPDF₂] k x
    confusionMatrix volume ptilde fixedThresholdPartition 0 0 =
      (∫ x in Set.Icc (0 : ℝ) (3 / 5),
        ∫ r in Set.Iio 1, ProbabilityTheory.gaussianPDFReal x v r) +
        ∫ x in Set.Icc (1 : ℝ) (7 / 5),
          ∫ r in Set.Iio 1, ProbabilityTheory.gaussianPDFReal x v r := by
  intro v ptilde
  simp only [confusionMatrix_apply, fixedThresholdPartition, Matrix.cons_val_zero]
  dsimp only [ptilde, Matrix.cons_val_zero]
  rw [setIntegral_conv_eq isCondPDF_twoPiecePDF₁ (toNNReal_sq_ne_zero hs0) measurableSet_Iio]
  let Φ : ℝ → ℝ := fun x ↦ ∫ r in Set.Iio 1, ProbabilityTheory.gaussianPDFReal x v r
  have heq : (fun x : ℝ ↦ twoPiecePDF₁ x * Φ x) = fun x ↦
      (Set.Icc (0 : ℝ) (3 / 5)).indicator Φ x + (Set.Icc (1 : ℝ) (7 / 5)).indicator Φ x := by
    ext x; simp only [twoPiecePDF₁_apply, Set.indicator_apply, Set.mem_Icc]
    by_cases h1 : 0 ≤ x ∧ x ≤ 3 / 5
    · have h2 : ¬(1 ≤ x ∧ x ≤ 7 / 5) := fun ⟨h, _⟩ ↦ by linarith [h1.2]
      simp [h1, h2]
    · by_cases h2 : 1 ≤ x ∧ x ≤ 7 / 5 <;> simp [h1, h2]
  have hintΦ : Continuous Φ := continuous_gaussian_Iio hs0 1
  rw [heq, integral_add (hintΦ.integrableOn_Icc.integrable_indicator measurableSet_Icc)
    (hintΦ.integrableOn_Icc.integrable_indicator measurableSet_Icc),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]

private lemma example2_P11_ge {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let ptilde : Fin 2 → ℝ → ℝ := fun k r ↦
      ∫ x, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (s ^ 2)) (r - x) *
        ![twoPiecePDF₁, shiftedUniformPDF₂] k x
    (17 / 18 : ℝ) ≤ confusionMatrix volume ptilde fixedThresholdPartition 1 1 := by
  intro ptilde
  let v : NNReal := Real.toNNReal (s ^ 2)
  have hv_ne : v ≠ 0 := toNNReal_sq_ne_zero hs0
  simp only [confusionMatrix_apply, fixedThresholdPartition, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hconv : (∫ r in Set.Ici 1, ptilde 1 r) =
      ∫ x : ℝ, shiftedUniformPDF₂ x * ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x v r :=
    setIntegral_conv_eq isCondPDF_shiftedUniformPDF₂ hv_ne measurableSet_Ici
  rw [hconv, show (∫ x : ℝ, shiftedUniformPDF₂ x *
        ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x v r) =
      ∫ x in Set.Icc (10 : ℝ) 11, ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x v r from by
    rw [show (fun x : ℝ ↦ shiftedUniformPDF₂ x *
          ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x v r) =
        (Set.Icc (10 : ℝ) 11).indicator
          (fun x ↦ ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x v r) from by
        ext x; simp only [shiftedUniformPDF₂_apply, Set.indicator_apply, Set.mem_Icc]
        split_ifs <;> ring, integral_indicator measurableSet_Icc]]
  have hpt_bound : ∀ x ∈ Set.Icc (10 : ℝ) 11,
      (17 / 18 : ℝ) ≤ ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x v r := fun x hx ↦ by
    have htail : (∫ r in Set.Iio 1, ProbabilityTheory.gaussianPDFReal x v r) ≤ 1 / 18 := by
      dsimp [v]; rw [gaussian_Iio_shift_eq_std_Ioi hs0]
      calc (∫ u in Set.Ioi ((x - 1) / s), ProbabilityTheory.gaussianPDFReal 0 1 u)
        _ ≤ ∫ u in Set.Ioi (9 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u :=
            stdGaussian_tail_antitone (by rw [le_div_iff₀ hs0]; nlinarith [hx.1])
        _ ≤ (1 / (9 * Real.sqrt (2 * Real.pi))) * Real.exp (-9 ^ 2 / (2 * 1 ^ 2)) := by
            simpa only [one_pow, Real.toNNReal_one] using
              gaussian_upperTail_le (s := 1) (c := 9) zero_lt_one (by norm_num)
        _ ≤ 1 / 18 := by
            have hfrac : 1 / (9 * Real.sqrt (2 * Real.pi)) ≤ 1 / 18 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith [two_lt_sqrt_two_pi])
            nlinarith [Real.exp_le_one_iff.mpr (by norm_num : -9 ^ 2 / (2 * 1 ^ 2 : ℝ) ≤ 0),
              Real.exp_pos (-9 ^ 2 / (2 * 1 ^ 2))]
    linarith [gaussian_Iio_add_Ici_one hv_ne x]
  have hcont_Ici :
      Continuous fun x : ℝ ↦ ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x v r :=
    (funext fun x ↦ by linarith [gaussian_Iio_add_Ici_one hv_ne x] :
      (fun x ↦ ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x v r) =
        fun x ↦ 1 - ∫ r in Set.Iio 1, ProbabilityTheory.gaussianPDFReal x v r) ▸
      continuous_const.sub (continuous_gaussian_Iio hs0 1)
  refine le_trans (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num)
    (setIntegral_mono_on continuousOn_const.integrableOn_Icc hcont_Ici.integrableOn_Icc
      measurableSet_Icc hpt_bound)

/-- **Example 2: Noise Increasing Accuracy for a Non-Optimal Partition (Section 5.2, Eq. 68)**:
For the fixed partition `(-∞, 1), [1, ∞)` and any Gaussian noise scale `0 < s ≤ 1`, convolving
`![twoPiecePDF₁, shiftedUniformPDF₂]` with `𝒩(0, s^2)` strictly decreases `maxGershgorinRadius`
below its noise-free value `2 / 5`. -/
theorem noise_decreases_maxGershgorinRadius_nonoptimal {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let ptilde : Fin 2 → ℝ → ℝ := fun k r ↦
      ∫ x, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (s ^ 2)) (r - x) *
        ![twoPiecePDF₁, shiftedUniformPDF₂] k x
    maxGershgorinRadius (confusionMatrix volume ptilde fixedThresholdPartition) < 2 / 5 := by
  intro ptilde
  let v : NNReal := Real.toNNReal (s ^ 2)
  rw [maxGershgorinRadius_lt_iff]
  refine Fin.forall_fin_two.mpr
    ⟨?_, by rw [gershgorinColRadius_apply]; linarith [example2_P11_ge hs0 hs1]⟩
  rw [gershgorinColRadius_apply, example2_P00_eq hs0]
  let Φ : ℝ → ℝ := fun x ↦ ∫ r in Set.Iio 1, ProbabilityTheory.gaussianPDFReal x v r
  let T : ℝ → ℝ := fun z ↦ ∫ u in Set.Ioi z, ProbabilityTheory.gaussianPDFReal 0 1 u
  let a : ℝ := 2 / (5 * s)
  have ha_ge : 2 / 5 ≤ a := by
    dsimp [a]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hpiece1 : (∫ x in Set.Icc (0 : ℝ) (3 / 5), Φ x) =
      3 / 5 - s * ∫ z in Set.Ioo a (5 * a / 2), T z := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hcongr : EqOn Φ (fun x ↦ 1 - T ((1 - x) / s)) (Set.uIcc 0 (3 / 5)) := fun x _ ↦ by
      dsimp [Φ, T, v]
      rw [gaussian_Iio_shift_eq_std_Ioi hs0, show (x - 1) / s = -((1 - x) / s) by ring,
        stdGaussian_tail_complement]
    have hcomp_cont : Continuous fun x : ℝ ↦ T ((1 - x) / s) :=
      continuous_stdGaussian_tail.comp ((continuous_const.sub continuous_id).div_const s)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub intervalIntegrable_const (hcomp_cont.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hsub' := intervalIntegral.integral_comp_sub_left (fun w ↦ T (w / s)) (1 : ℝ)
      (a := 0) (b := 3 / 5)
    simp only [sub_zero] at hsub'
    have hdiv := intervalIntegral.integral_comp_div (f := T) hs0.ne' (a := 1 - 3 / 5) (b := 1)
    rw [smul_eq_mul, show (1 - (3 / 5 : ℝ)) / s = a by dsimp [a]; field_simp; ring,
      show (1 : ℝ) / s = 5 * a / 2 by dsimp [a]; field_simp] at hdiv
    rw [hsub', hdiv, intervalIntegral.integral_of_le (by linarith [ha_ge]),
      integral_Ioc_eq_integral_Ioo]
  have hpiece2 : (∫ x in Set.Icc (1 : ℝ) (7 / 5), Φ x) = s * ∫ z in Set.Ioo 0 a, T z := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_congr (fun x _ ↦ gaussian_Iio_shift_eq_std_Ioi hs0)]
    have hcomp' := intervalIntegral.integral_comp_sub_right (fun w ↦ T (w / s)) 1
      (a := 1) (b := 7 / 5)
    simp only [sub_self, show (7 / 5 : ℝ) - 1 = 2 / 5 by norm_num] at hcomp'
    have hdiv := intervalIntegral.integral_comp_div (f := T) hs0.ne' (a := 0) (b := 2 / 5)
    rw [zero_div, smul_eq_mul, show (2 / 5 : ℝ) / s = a by dsimp [a]; ring] at hdiv
    rw [hcomp', hdiv, intervalIntegral.integral_of_le (by linarith [ha_ge]),
      integral_Ioc_eq_integral_Ioo]
  have hpos_diff := tail_diff_pos_of_ge_two_fifths ha_ge
  dsimp [T] at hpos_diff
  linarith [mul_pos hs0 (sub_pos.mpr hpos_diff)]

/-- **Example 2 Eq. (68) Exact Remainder Identity and Exponentially Small Bound (Section 5.2)**:
For `0 < s ≤ 1`, `(2 / 5 - ρ_max(s^2)) - gain` equals the negative right-tail leakage from
`[0, 3 / 5]` across `[1, ∞)` and is exponentially small in `1 / s^2`. -/
theorem example2_remainder_eq_and_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let ptilde : Fin 2 → ℝ → ℝ := fun k r ↦
      ∫ x, ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (s ^ 2)) (r - x) *
        ![twoPiecePDF₁, shiftedUniformPDF₂] k x
    let gain : ℝ := ∫ r in Set.Iio 1, ∫ x in Set.Icc (1 : ℝ) (7 / 5),
      ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (s ^ 2)) (r - x)
    maxGershgorinRadius (confusionMatrix volume ptilde fixedThresholdPartition) =
        1 - confusionMatrix volume ptilde fixedThresholdPartition 0 0 ∧
      (2 / 5 - maxGershgorinRadius (confusionMatrix volume ptilde fixedThresholdPartition)) -
          gain =
        -(∫ x in Set.Icc (0 : ℝ) (3 / 5),
          ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x (Real.toNNReal (s ^ 2)) r) ∧
      |(2 / 5 - maxGershgorinRadius (confusionMatrix volume ptilde fixedThresholdPartition)) -
          gain| ≤
        (3 / 5) * (5 * s / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-2 / (25 * s ^ 2)) := by
  intro ptilde gain
  let v : NNReal := Real.toNNReal (s ^ 2)
  have hv_ne : v ≠ 0 := toNNReal_sq_ne_zero hs0
  let P := confusionMatrix volume ptilde fixedThresholdPartition
  let Φ : ℝ → ℝ := fun x ↦ ∫ r in Set.Iio 1, ProbabilityTheory.gaussianPDFReal x v r
  let Ψ : ℝ → ℝ := fun x ↦ ∫ r in Set.Ici 1, ProbabilityTheory.gaussianPDFReal x v r
  have hP00_eq : P 0 0 =
      (∫ x in Set.Icc (0 : ℝ) (3 / 5), Φ x) + ∫ x in Set.Icc (1 : ℝ) (7 / 5), Φ x :=
    example2_P00_eq hs0
  have hP11_ge : (17 / 18 : ℝ) ≤ P 1 1 := example2_P11_ge hs0 hs1
  have hΦ_cont : Continuous Φ := continuous_gaussian_Iio hs0 1
  have hI1_le : (∫ x in Set.Icc (0 : ℝ) (3 / 5), Φ x) ≤ 3 / 5 :=
    (setIntegral_mono_on hΦ_cont.integrableOn_Icc continuousOn_const.integrableOn_Icc
      measurableSet_Icc fun x _ ↦ (setIntegral_le_integral
        (ProbabilityTheory.integrable_gaussianPDFReal x v) (ae_of_all _
        (ProbabilityTheory.gaussianPDFReal_nonneg x v))).trans_eq
        (ProbabilityTheory.integral_gaussianPDFReal_eq_one x hv_ne)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num)
  have hI2_le : (∫ x in Set.Icc (1 : ℝ) (7 / 5), Φ x) ≤ 1 / 5 :=
    (setIntegral_mono_on hΦ_cont.integrableOn_Icc (g := fun _ ↦ (1 / 2 : ℝ))
      continuousOn_const.integrableOn_Icc measurableSet_Icc fun x hx ↦ by
        dsimp [Φ, v]; rw [gaussian_Iio_shift_eq_std_Ioi hs0, ← stdGaussian_integral_Ioi_zero]
        exact stdGaussian_tail_antitone (div_nonneg (sub_nonneg.mpr hx.1) hs0.le)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num)
  have hmax : maxGershgorinRadius P = 1 - P 0 0 :=
    le_antisymm ((maxGershgorinRadius_le_iff _).mpr <| Fin.forall_fin_two.mpr
      ⟨by rw [gershgorinColRadius_apply], by rw [gershgorinColRadius_apply]; linarith⟩)
      (gershgorinColRadius_apply P 0 ▸ gershgorinColRadius_le_maxGershgorinRadius P 0)
  have hgain_eq : gain = ∫ x in Set.Icc (1 : ℝ) (7 / 5), Φ x := by
    let q : ℝ → ℝ := (Set.Icc (1 : ℝ) (7 / 5)).indicator (fun _ ↦ (5 / 2 : ℝ))
    have hq : IsCondPDF volume q := by
      rw [isCondPDF_iff]
      exact ⟨measurable_const.indicator measurableSet_Icc,
        Set.indicator_nonneg fun _ _ ↦ by norm_num,
        by rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
          Real.volume_real_Icc]; norm_num⟩
    have hconv := setIntegral_conv_eq hq hv_ne (D := Set.Iio (1 : ℝ)) measurableSet_Iio
    have hinner : ∀ r : ℝ,
        (∫ x, ProbabilityTheory.gaussianPDFReal 0 v (r - x) * q x) =
          (5 / 2 : ℝ) * ∫ x in Set.Icc (1 : ℝ) (7 / 5),
            ProbabilityTheory.gaussianPDFReal 0 v (r - x) := fun r ↦ by
      rw [show (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 v (r - x) * q x) =
          (Set.Icc (1 : ℝ) (7 / 5)).indicator
            (fun y ↦ (5 / 2 : ℝ) * ProbabilityTheory.gaussianPDFReal 0 v (r - y)) from by
          ext x; simp only [q, Set.indicator_apply]; split_ifs <;> ring,
        integral_indicator measurableSet_Icc, integral_const_mul]
    rw [show (∫ r in Set.Iio 1, ∫ x, ProbabilityTheory.gaussianPDFReal 0 v (r - x) * q x) =
        (5 / 2 : ℝ) * gain from by simp_rw [hinner]; exact integral_const_mul _ _,
      show (∫ x, q x * ∫ r in Set.Iio 1, ProbabilityTheory.gaussianPDFReal x v r) =
        (5 / 2 : ℝ) * ∫ x in Set.Icc (1 : ℝ) (7 / 5), Φ x from by
      rw [show (fun x ↦ q x * ∫ r in Set.Iio 1, ProbabilityTheory.gaussianPDFReal x v r) =
          (Set.Icc (1 : ℝ) (7 / 5)).indicator (fun x ↦ (5 / 2 : ℝ) * Φ x) from by
          ext x; simp only [q, Φ, Set.indicator_apply]; split_ifs <;> ring,
        integral_indicator measurableSet_Icc, integral_const_mul]] at hconv
    linarith
  have hΨ_cont : Continuous Ψ := (funext fun x ↦ by
    linarith [gaussian_Iio_add_Ici_one hv_ne x] : Ψ = fun x ↦ 1 - Φ x) ▸
    continuous_const.sub hΦ_cont
  have hI1_eq : (∫ x in Set.Icc (0 : ℝ) (3 / 5), Φ x) =
      3 / 5 - ∫ x in Set.Icc (0 : ℝ) (3 / 5), Ψ x := by
    rw [show Φ = fun x ↦ 1 - Ψ x from funext fun x ↦ by
        linarith [gaussian_Iio_add_Ici_one hv_ne x],
      integral_sub continuousOn_const.integrableOn_Icc hΨ_cont.integrableOn_Icc,
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; norm_num
  have hrem_eq : (2 / 5 - maxGershgorinRadius P) - gain =
      -(∫ x in Set.Icc (0 : ℝ) (3 / 5), Ψ x) := by linarith
  refine ⟨hmax, hrem_eq, ?_⟩
  rw [hrem_eq, abs_neg, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun x _ ↦
    setIntegral_nonneg measurableSet_Ici fun r _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg x v r)]
  let B : ℝ := (5 * s / (2 * Real.sqrt (2 * Real.pi))) * Real.exp (-2 / (25 * s ^ 2))
  have hpt_le : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 5), Ψ x ≤ B := fun x hx ↦ by
    have hx_shift : Ψ x = ∫ u in Set.Ioi (1 - x), ProbabilityTheory.gaussianPDFReal 0 v u := by
      rw [show Ψ x = ∫ r in Set.Ioi 1, ProbabilityTheory.gaussianPDFReal x v r from
          integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self
          (fun r ↦ (Set.Ioi (1 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal x v) r) x]
      congr 1; ext u; simp only [Set.indicator_apply, Set.mem_Ioi]
      split_ifs <;> try linarith
      simp only [ProbabilityTheory.gaussianPDFReal_def]; congr 2; ring
    rw [hx_shift]
    calc (∫ u in Set.Ioi (1 - x), ProbabilityTheory.gaussianPDFReal 0 v u)
      _ ≤ ∫ u in Set.Ioi (2 / 5 : ℝ), ProbabilityTheory.gaussianPDFReal 0 v u :=
          setIntegral_mono_set (ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn
            (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 v))
            (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi (by linarith [hx.2])))
      _ ≤ (s / ((2 / 5 : ℝ) * Real.sqrt (2 * Real.pi))) *
            Real.exp (-(2 / 5 : ℝ) ^ 2 / (2 * s ^ 2)) := gaussian_upperTail_le hs0 (by norm_num)
      _ = B := by rw [show -(2 / 5 : ℝ) ^ 2 / (2 * s ^ 2) =
        -2 / (25 * s ^ 2) by ring]; dsimp [B]; ring
  refine (setIntegral_mono_on hΨ_cont.integrableOn_Icc continuousOn_const.integrableOn_Icc
    measurableSet_Icc hpt_le).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]; dsimp [B]; norm_num; ring

/-! ### Section 5.2, Example 3: Competition of Scales -/

/-- First shifted unit-variance Gaussian PDF `p₁(r) = 𝒩(-1, 1)(r)` (Eq. 69a). -/
@[nolint defsWithUnderscore]
noncomputable def shiftedGaussPDF₁ (r : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal (-1) 1 r

/-- Second shifted unit-variance Gaussian PDF `p₂(r) = 𝒩(1, 1)(r)` (Eq. 69b). -/
@[nolint defsWithUnderscore]
noncomputable def shiftedGaussPDF₂ (r : ℝ) : ℝ := ProbabilityTheory.gaussianPDFReal 1 1 r

/-- Symmetric threshold partition `D₁ = (-∞, 0)`, `D₂ = [0, ∞)` (Section 5.2, line 735). -/
@[nolint defsWithUnderscore]
def zeroThresholdPartition : Fin 2 → Set ℝ := ![Set.Iio 0, Set.Ici 0]

/-- `shiftedGaussPDF₁` is a valid conditional PDF on `ℝ` with respect to Lebesgue measure. -/
theorem isCondPDF_shiftedGaussPDF₁ : IsCondPDF volume shiftedGaussPDF₁ := by
  rw [isCondPDF_iff]
  exact ⟨ProbabilityTheory.measurable_gaussianPDFReal (-1) 1,
    ProbabilityTheory.gaussianPDFReal_nonneg (-1) 1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one (-1) one_ne_zero⟩

/-- `shiftedGaussPDF₂` is a valid conditional PDF on `ℝ` with respect to Lebesgue measure. -/
theorem isCondPDF_shiftedGaussPDF₂ : IsCondPDF volume shiftedGaussPDF₂ := by
  rw [isCondPDF_iff]
  exact ⟨ProbabilityTheory.measurable_gaussianPDFReal 1 1,
    ProbabilityTheory.gaussianPDFReal_nonneg 1 1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 1 one_ne_zero⟩

/-- `zeroThresholdPartition` is a measurable partition of `ℝ`. -/
theorem isMeasurablePartition_zeroThresholdPartition :
    IsMeasurablePartition zeroThresholdPartition := by
  rw [isMeasurablePartition_iff]
  refine ⟨fun j ↦ by fin_cases j <;> simp [zeroThresholdPartition],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
      simp_all [zeroThresholdPartition, Set.disjoint_left], ?_⟩
  ext r; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact if hr : r < 0 then ⟨0, hr⟩ else ⟨1, not_lt.mp hr⟩

private lemma gaussianPair_waterLevel_optimal {v : NNReal} (hv : v ≠ 0) :
    let g₁ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal (-1) v
    let g₂ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 1 v
    let p : Fin 2 → ℝ → ℝ := ![g₁, g₂]
    maxGershgorinRadius (confusionMatrix volume p zeroThresholdPartition) =
        ∫ r in Set.Ioi (0 : ℝ), g₁ r ∧
      (confusionMatrix volume p zeroThresholdPartition).IsSymm ∧
      (∀ U' : Fin 2 → Set ℝ, IsMeasurablePartition U' →
        maxGershgorinRadius (confusionMatrix volume p zeroThresholdPartition) ≤
          maxGershgorinRadius (confusionMatrix volume p U')) := by
  intro g₁ g₂ p
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hg₁ : IsCondPDF volume g₁ := by
    rw [isCondPDF_iff]
    exact ⟨ProbabilityTheory.measurable_gaussianPDFReal (-1) v,
      ProbabilityTheory.gaussianPDFReal_nonneg (-1) v,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one (-1) hv⟩
  have hg₂ : IsCondPDF volume g₂ := by
    rw [isCondPDF_iff]
    exact ⟨ProbabilityTheory.measurable_gaussianPDFReal 1 v,
      ProbabilityTheory.gaussianPDFReal_nonneg 1 v,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 1 hv⟩
  have hs1 : binaryStrictSet₁ g₁ g₂ 1 = Set.Iio 0 := by
    ext r; simp only [mem_binaryStrictSet₁_iff, g₁, g₂, ProbabilityTheory.gaussianPDFReal_def,
      one_mul, Set.mem_Iio]
    rw [mul_lt_mul_iff_right₀ (by positivity), Real.exp_lt_exp, div_eq_mul_inv, div_eq_mul_inv,
      mul_lt_mul_iff_left₀ (by positivity)]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hs2 : binaryStrictSet₂ g₁ g₂ 1 = Set.Ioi 0 := by
    ext r; simp only [mem_binaryStrictSet₂_iff, g₁, g₂, ProbabilityTheory.gaussianPDFReal_def,
      one_mul, Set.mem_Ioi]
    rw [mul_lt_mul_iff_right₀ (by positivity), Real.exp_lt_exp, div_eq_mul_inv, div_eq_mul_inv,
      mul_lt_mul_iff_left₀ (by positivity)]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have hb : binaryBoundarySet g₁ g₂ 1 = {0} := by
    ext r; simp only [mem_binaryBoundarySet_iff, g₁, g₂, ProbabilityTheory.gaussianPDFReal_def,
      one_mul, Set.mem_singleton_iff]
    rw [mul_eq_mul_left_iff, Real.exp_eq_exp]
    refine ⟨?_, fun hr ↦ by subst hr; exact Or.inl (by ring)⟩
    rintro (h | h)
    · rw [div_eq_mul_inv, div_eq_mul_inv, mul_eq_mul_right_iff] at h
      exact h.elim (fun hsq ↦ by linarith) fun h0 ↦ absurd h0 (inv_ne_zero (by positivity))
    · exact absurd h (by positivity : (0 : ℝ) < (Real.sqrt (2 * Real.pi * v))⁻¹).ne'
  have hpart : binaryPartition g₁ g₂ 1 ∅ {0} = zeroThresholdPartition := by
    ext j r; fin_cases j
    · change r ∈ binaryPartition g₁ g₂ 1 ∅ {0} 0 ↔ r ∈ zeroThresholdPartition 0
      rw [binaryPartition_zero, binaryDomain₁_def, hs1]; simp [zeroThresholdPartition]
    · change r ∈ binaryPartition g₁ g₂ 1 ∅ {0} 1 ↔ r ∈ zeroThresholdPartition 1
      rw [binaryPartition_one, binaryDomain₂_def, hs2]
      simp only [zeroThresholdPartition, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff, Set.mem_Ici]
      exact ⟨fun h ↦ h.elim le_of_lt (fun e ↦ e ▸ le_rfl),
        fun h ↦ (lt_or_eq_of_le h).imp_right Eq.symm⟩
  have hsymm_int : (∫ r in Set.Iio (0 : ℝ), g₁ r) = ∫ r in Set.Ioi (0 : ℝ), g₂ r := by
    have hc := integral_comp_neg_Iic (0 : ℝ) g₂
    rw [neg_zero] at hc; rw [← integral_Iic_eq_integral_Iio, ← hc]
    refine setIntegral_congr_fun measurableSet_Iic fun r _ ↦ ?_
    simp only [g₁, g₂, ProbabilityTheory.gaussianPDFReal_def]; congr 2; ring
  have hbal : binaryMass₁ volume g₁ g₂ 1 + binaryBoundaryMass₁ volume g₁ ∅ =
      binaryMass₂ volume g₁ g₂ 1 + binaryBoundaryMass₂ volume g₂ {0} := by
    rw [binaryMass₁_def, binaryMass₂_def, binaryBoundaryMass₁_def, binaryBoundaryMass₂_def,
      hs1, hs2, hsymm_int, setIntegral_empty,
      IsCondPDF.setIntegral_eq_zero_of_measure_zero g₂ (measure_singleton 0)]
  have hopt := waterLeveling_minimizes_maxGershgorinRadius hg₁ hg₂ zero_lt_one
    MeasurableSet.empty (measurableSet_singleton 0) (Set.disjoint_empty _).symm
    (by rw [Set.empty_union, hb]) hbal
  rw [hpart] at hopt
  have htot : (∫ r in Set.Iio (0 : ℝ), g₁ r) + (∫ r in Set.Ioi (0 : ℝ), g₁ r) = 1 := by
    rw [← integral_Iic_eq_integral_Iio, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hg₁.integrableOn _) (hg₁.integrableOn _), Set.Iic_union_Ioi,
      setIntegral_univ, hg₁.integral_eq_one]
  have hP00 : confusionMatrix volume p zeroThresholdPartition 0 0 =
      1 - ∫ r in Set.Ioi (0 : ℝ), g₁ r := by
    simp only [p, confusionMatrix_apply, zeroThresholdPartition, Matrix.cons_val_zero]; linarith
  have hP11 : confusionMatrix volume p zeroThresholdPartition 1 1 =
      1 - ∫ r in Set.Ioi (0 : ℝ), g₁ r := by
    simp only [p, confusionMatrix_apply, zeroThresholdPartition, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; rw [integral_Ici_eq_integral_Ioi, ← hsymm_int]; linarith
  have hrad_eq : maxGershgorinRadius (confusionMatrix volume p zeroThresholdPartition) =
      ∫ r in Set.Ioi (0 : ℝ), g₁ r := by
    refine le_antisymm ((maxGershgorinRadius_le_iff _).mpr <| Fin.forall_fin_two.mpr
      ⟨by rw [gershgorinColRadius_apply, hP00]; linarith,
        by rw [gershgorinColRadius_apply, hP11]; linarith⟩) ?_
    have h0 := gershgorinColRadius_le_maxGershgorinRadius
      (confusionMatrix volume p zeroThresholdPartition) 0
    rw [gershgorinColRadius_apply, hP00] at h0; linarith
  exact ⟨hrad_eq, hopt.1, hopt.2⟩

/-- **Example 3 Noise-Free Optimality (Section 5.2, Eq. 70)**: For `shiftedGaussPDF₁` and
`shiftedGaussPDF₂`, `zeroThresholdPartition` is water-level optimal at `tStar = 1`, induces a
symmetric confusion matrix, and satisfies `ρ_max*(0) = ∫_0^∞ p₁(r) dr ∈ (0, 1 / 2)`. -/
theorem zeroThresholdPartition_waterLevel_optimal :
    let p : Fin 2 → ℝ → ℝ := ![shiftedGaussPDF₁, shiftedGaussPDF₂]
    (confusionMatrix volume p zeroThresholdPartition).IsSymm ∧
      (∀ U' : Fin 2 → Set ℝ, IsMeasurablePartition U' →
        maxGershgorinRadius (confusionMatrix volume p zeroThresholdPartition) ≤
          maxGershgorinRadius (confusionMatrix volume p U')) ∧
      maxGershgorinRadius (confusionMatrix volume p zeroThresholdPartition) =
        ∫ r in Set.Ioi (0 : ℝ), shiftedGaussPDF₁ r ∧
      0 < maxGershgorinRadius (confusionMatrix volume p zeroThresholdPartition) ∧
      maxGershgorinRadius (confusionMatrix volume p zeroThresholdPartition) < 1 / 2 := by
  intro p
  have h1 : shiftedGaussPDF₁ = ProbabilityTheory.gaussianPDFReal (-1) 1 :=
    funext fun _ ↦ by unfold shiftedGaussPDF₁; rfl
  have h2 : shiftedGaussPDF₂ = ProbabilityTheory.gaussianPDFReal 1 1 :=
    funext fun _ ↦ by unfold shiftedGaussPDF₂; rfl
  have hp_eq : p = ![ProbabilityTheory.gaussianPDFReal (-1) 1,
      ProbabilityTheory.gaussianPDFReal 1 1] := by simp only [p, h1, h2]
  have hbase := gaussianPair_waterLevel_optimal (v := 1) one_ne_zero
  dsimp only at hbase
  rw [← hp_eq, ← h1] at hbase
  have hpos : 0 < ∫ r in Set.Ioi (0 : ℝ), shiftedGaussPDF₁ r := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ isCondPDF_shiftedGaussPDF₁.nonneg)
      (isCondPDF_shiftedGaussPDF₁.integrableOn _), show Function.support shiftedGaussPDF₁ =
        Set.univ from by ext r; simp [shiftedGaussPDF₁,
          (ProbabilityTheory.gaussianPDFReal_pos (-1) 1 r one_ne_zero).ne'],
      Set.univ_inter, Real.volume_Ioi]; simp
  have hlt_half : (∫ r in Set.Ioi (0 : ℝ), shiftedGaussPDF₁ r) < 1 / 2 := by
    have hshift : (∫ r in Set.Ioi (0 : ℝ), shiftedGaussPDF₁ r) =
        ∫ u in Set.Ioi (1 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 u := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (fun u ↦
          (Set.Ioi (1 : ℝ)).indicator (ProbabilityTheory.gaussianPDFReal 0 1) u) 1]
      congr 1; ext r; simp only [shiftedGaussPDF₁, Set.indicator_apply, Set.mem_Ioi,
        ProbabilityTheory.gaussianPDFReal_def]
      split_ifs <;> try linarith
      congr 2; ring
    rw [hshift, ← stdGaussian_integral_Ioi_zero]; exact stdGaussian_tail_strictAnti zero_lt_one
  exact ⟨hbase.2.1, hbase.2.2, hbase.1, hbase.1 ▸ hpos, hbase.1 ▸ hlt_half⟩

/-- 1D additive convolution `(N * p)(r) = ∫ x, N (r - x) * p x` of real densities. -/
@[nolint defsWithUnderscore]
noncomputable def conv1DPDF (N p : ℝ → ℝ) (r : ℝ) : ℝ := ∫ x, N (r - x) * p x

/-- Unfolding lemma for `conv1DPDF`. -/
lemma conv1DPDF_def (N p : ℝ → ℝ) : conv1DPDF N p = fun r ↦ ∫ x, N (r - x) * p x := by
  unfold conv1DPDF; rfl

/-- Pointwise evaluation of `conv1DPDF`. -/
@[simp]
lemma conv1DPDF_apply (N p : ℝ → ℝ) (r : ℝ) : conv1DPDF N p r = ∫ x, N (r - x) * p x := by
  unfold conv1DPDF; rfl

private lemma conv1DPDF_gaussianPDFReal {m₁ m₂ : ℝ} {v₁ v₂ : NNReal}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    conv1DPDF (ProbabilityTheory.gaussianPDFReal m₁ v₁)
      (ProbabilityTheory.gaussianPDFReal m₂ v₂) =
      ProbabilityTheory.gaussianPDFReal (m₁ + m₂) (v₁ + v₂) := by
  let N := ProbabilityTheory.gaussianPDFReal m₁ v₁
  let p := ProbabilityTheory.gaussianPDFReal m₂ v₂
  let M : ℝ := (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹
  have hN_le : ∀ y : ℝ, N y ≤ M := fun y ↦ by
    dsimp [N, M]; rw [ProbabilityTheory.gaussianPDFReal_def]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hconv_eq : conv1DPDF N p = p ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] N := by
    ext r; simp only [conv1DPDF_apply, convolution_def, ContinuousLinearMap.mul_apply', mul_comm]
  have hcex : ConvolutionExists p N (ContinuousLinearMap.mul ℝ ℝ) volume :=
    convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.mul ℝ ℝ)
      (ProbabilityTheory.integrable_gaussianPDFReal m₂ v₂)
      (ProbabilityTheory.measurable_gaussianPDFReal m₁ v₁).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg m₁ v₁ y)]; exact hN_le y)
  have hw : volume.withDensity (fun x ↦ ENNReal.ofReal (conv1DPDF N p x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal
        (ProbabilityTheory.gaussianPDFReal (m₁ + m₂) (v₁ + v₂) x)) := by
    rw [hconv_eq, ← conv_withDensity_ofReal_eq_withDensity_convolution
      (ProbabilityTheory.measurable_gaussianPDFReal m₂ v₂)
      (ProbabilityTheory.measurable_gaussianPDFReal m₁ v₁)
      (ProbabilityTheory.gaussianPDFReal_nonneg m₂ v₂)
      (ProbabilityTheory.gaussianPDFReal_nonneg m₁ v₁) (.of_forall hcex)]
    simp_rw [← ProbabilityTheory.gaussianPDF_def]
    rw [← ProbabilityTheory.gaussianReal_of_var_ne_zero m₂ hv₂,
      ← ProbabilityTheory.gaussianReal_of_var_ne_zero m₁ hv₁,
      ← ProbabilityTheory.gaussianReal_of_var_ne_zero (m₁ + m₂) (add_ne_zero.mpr (Or.inl hv₁)),
      ProbabilityTheory.gaussianReal_conv_gaussianReal, add_comm m₂ m₁, add_comm v₂ v₁]
  have hcontN : Continuous N := by dsimp [N]; rw [ProbabilityTheory.gaussianPDFReal_def]; fun_prop
  have hcontL : Continuous (conv1DPDF N p) := by
    rw [continuous_iff_seqContinuous]; intro u r hu; simp only [conv1DPDF_apply]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ M * p x)
      (fun k ↦ ((hcontN.measurable.comp (measurable_const.sub measurable_id)).mul
        (ProbabilityTheory.measurable_gaussianPDFReal m₂ v₂)).aestronglyMeasurable)
      ((ProbabilityTheory.integrable_gaussianPDFReal m₂ v₂).const_mul M)
      (fun k ↦ .of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
          (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))]
        exact mul_le_mul_of_nonneg_right (hN_le _) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))
      (.of_forall fun x ↦
        (hcontN.continuousAt.tendsto.comp (hu.sub tendsto_const_nhds)).mul tendsto_const_nhds)
  have hcontR : Continuous (ProbabilityTheory.gaussianPDFReal (m₁ + m₂) (v₁ + v₂)) := by
    rw [ProbabilityTheory.gaussianPDFReal_def]; fun_prop
  have hae := (withDensity_eq_iff_of_sigmaFinite
    hcontL.measurable.ennreal_ofReal.aemeasurable
    hcontR.measurable.ennreal_ofReal.aemeasurable).mp hw
  refine (hcontL.ae_eq_iff_eq volume hcontR).mp ?_
  filter_upwards [hae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y ↦ mul_nonneg
    (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _))
    (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)).mp hx

/-- Convolution of `shiftedGaussPDF₁` with mean-zero Gaussian noise of variance `sSq > 0`. -/
theorem conv1DPDF_gaussian_shiftedGaussPDF₁ {sSq : ℝ} (hs : 0 < sSq) :
    conv1DPDF (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal sSq)) shiftedGaussPDF₁ =
      ProbabilityTheory.gaussianPDFReal (-1) (1 + Real.toNNReal sSq) := by
  have hv : Real.toNNReal sSq ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal sSq hs.le]; exact hs.ne'
  rw [show shiftedGaussPDF₁ = ProbabilityTheory.gaussianPDFReal (-1) 1 from
    funext fun r ↦ by unfold shiftedGaussPDF₁; rfl]
  simpa only [zero_add, add_comm (1 : NNReal)] using
    conv1DPDF_gaussianPDFReal hv one_ne_zero (m₁ := 0) (m₂ := -1)

/-- Convolution of `shiftedGaussPDF₂` with mean-zero Gaussian noise of variance `sSq > 0`. -/
theorem conv1DPDF_gaussian_shiftedGaussPDF₂ {sSq : ℝ} (hs : 0 < sSq) :
    conv1DPDF (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal sSq)) shiftedGaussPDF₂ =
      ProbabilityTheory.gaussianPDFReal 1 (1 + Real.toNNReal sSq) := by
  have hv : Real.toNNReal sSq ≠ 0 := by
    rw [← NNReal.coe_ne_zero, Real.coe_toNNReal sSq hs.le]; exact hs.ne'
  rw [show shiftedGaussPDF₂ = ProbabilityTheory.gaussianPDFReal 1 1 from
    funext fun r ↦ by unfold shiftedGaussPDF₂; rfl]
  simpa only [zero_add, add_comm (1 : NNReal)] using
    conv1DPDF_gaussianPDFReal hv one_ne_zero (m₁ := 0) (m₂ := 1)

/-- Optimal maximum Gershgorin radius `ρ_max*(s^2)` as a function of additive Gaussian noise
variance `sSq = s^2 ≥ 0` in Example 3 (Eq. 71). -/
@[nolint defsWithUnderscore]
noncomputable def scaleCompOptRadius (sSq : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal (-1) (1 + Real.toNNReal sSq) r

/-- Conditional densities in Example 3 under additive Gaussian noise of variance `sSq ≥ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def scaleCompNoisyPDF (sSq : ℝ) (k : Fin 2) (r : ℝ) : ℝ :=
  if sSq ≤ 0 then ![shiftedGaussPDF₁, shiftedGaussPDF₂] k r
  else conv1DPDF (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal sSq))
    (![shiftedGaussPDF₁, shiftedGaussPDF₂] k) r

/-- Unfolding lemma for `scaleCompNoisyPDF`. -/
lemma scaleCompNoisyPDF_def (sSq : ℝ) (k : Fin 2) :
    scaleCompNoisyPDF sSq k = fun r ↦
      if sSq ≤ 0 then ![shiftedGaussPDF₁, shiftedGaussPDF₂] k r
      else conv1DPDF (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal sSq))
        (![shiftedGaussPDF₁, shiftedGaussPDF₂] k) r := by unfold scaleCompNoisyPDF; rfl

/-- Pointwise evaluation of `scaleCompNoisyPDF`. -/
@[simp]
lemma scaleCompNoisyPDF_apply (sSq : ℝ) (k : Fin 2) (r : ℝ) :
    scaleCompNoisyPDF sSq k r =
      if sSq ≤ 0 then ![shiftedGaussPDF₁, shiftedGaussPDF₂] k r
      else conv1DPDF (ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal sSq))
        (![shiftedGaussPDF₁, shiftedGaussPDF₂] k) r := by unfold scaleCompNoisyPDF; rfl

/-- **Example 3 Noisy Optimality (Section 5.2, Eqs. 69a–71)**: For every `sSq ≥ 0`,
`zeroThresholdPartition` remains optimal for `scaleCompNoisyPDF sSq`, induces a symmetric
confusion matrix, and achieves optimal radius `scaleCompOptRadius sSq`. -/
theorem zeroThresholdPartition_waterLevel_optimal_noisy {sSq : ℝ} (hs : 0 ≤ sSq) :
    let p : Fin 2 → ℝ → ℝ := scaleCompNoisyPDF sSq
    (confusionMatrix volume p zeroThresholdPartition).IsSymm ∧
      (∀ U' : Fin 2 → Set ℝ, IsMeasurablePartition U' →
        maxGershgorinRadius (confusionMatrix volume p zeroThresholdPartition) ≤
          maxGershgorinRadius (confusionMatrix volume p U')) ∧
      maxGershgorinRadius (confusionMatrix volume p zeroThresholdPartition) =
        scaleCompOptRadius sSq := by
  intro p
  let v : NNReal := 1 + Real.toNNReal sSq
  have hv_ne : v ≠ 0 := ne_of_gt <| NNReal.coe_pos.mp <| by
    simp [v, Real.coe_toNNReal sSq hs]; linarith
  have hp_eq : p = ![ProbabilityTheory.gaussianPDFReal (-1) v,
      ProbabilityTheory.gaussianPDFReal 1 v] := by
    ext k r
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have hv1 : v = 1 := by simp [v]
      fin_cases k <;> simp [p, hv1, shiftedGaussPDF₁, shiftedGaussPDF₂]
    · have hne : ¬ sSq ≤ 0 := not_le.mpr hs_pos
      fin_cases k
      · dsimp only [p]; rw [scaleCompNoisyPDF_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        change conv1DPDF _ shiftedGaussPDF₁ r = ProbabilityTheory.gaussianPDFReal (-1) v r
        rw [conv1DPDF_gaussian_shiftedGaussPDF₁ hs_pos]
      · dsimp only [p]; rw [scaleCompNoisyPDF_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
        change conv1DPDF _ shiftedGaussPDF₂ r = ProbabilityTheory.gaussianPDFReal 1 v r
        rw [conv1DPDF_gaussian_shiftedGaussPDF₂ hs_pos]
  have hbase := gaussianPair_waterLevel_optimal hv_ne
  dsimp only at hbase
  rw [← hp_eq] at hbase
  exact ⟨hbase.2.1, hbase.2.2, by dsimp [scaleCompOptRadius]; exact hbase.1⟩

private lemma scaleCompOptRadius_eq_std {sSq : ℝ} (hs : 0 ≤ sSq) :
    scaleCompOptRadius sSq =
      ∫ u in Set.Ioi (1 / Real.sqrt (1 + sSq)), ProbabilityTheory.gaussianPDFReal 0 1 u := by
  let v : NNReal := 1 + Real.toNNReal sSq
  have hv_coe : (v : ℝ) = 1 + sSq := by simp [v, Real.coe_toNNReal sSq hs]
  let σ : ℝ := Real.sqrt (1 + sSq)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hσ_sq : σ ^ 2 = 1 + sSq := Real.sq_sqrt (by linarith)
  have hsqrt_v : Real.sqrt (2 * Real.pi * (v : ℝ)) = Real.sqrt (2 * Real.pi) * σ := by
    rw [hv_coe, Real.sqrt_mul (by positivity)]
  dsimp [scaleCompOptRadius]
  calc (∫ r in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal (-1) v r)
    _ = ∫ r in Set.Ioi (0 : ℝ), σ⁻¹ * ProbabilityTheory.gaussianPDFReal 0 1 ((r + 1) * σ⁻¹) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
        rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
          hsqrt_v, hv_coe]; simp only [NNReal.coe_one, mul_one]
        have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hne2 : σ ≠ 0 := hσ_pos.ne'
        have harg : -(r - -1) ^ 2 / (2 * (1 + sSq)) = -((r + 1) * σ⁻¹ - 0) ^ 2 / 2 := by
          rw [← hσ_sq]; field_simp; ring
        rw [harg, Real.sqrt_mul (by positivity)]; field_simp
    _ = σ⁻¹ * ∫ r in Set.Ioi (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 ((r + 1) * σ⁻¹) :=
        integral_const_mul _ _
    _ = σ⁻¹ * ∫ y in Set.Ioi (1 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 (y * σ⁻¹) := by
        congr 1; rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
          ← integral_add_right_eq_self (fun y ↦ (Set.Ioi (1 : ℝ)).indicator
            (fun w ↦ ProbabilityTheory.gaussianPDFReal 0 1 (w * σ⁻¹)) y) 1]
        congr 1; ext r; simp only [Set.indicator_apply, Set.mem_Ioi]; split_ifs <;> linarith
    _ = ∫ u in Set.Ioi (1 * σ⁻¹), ProbabilityTheory.gaussianPDFReal 0 1 u := by
        have h1 := integral_comp_mul_right_Ioi (ProbabilityTheory.gaussianPDFReal 0 1)
          (1 : ℝ) (inv_pos.mpr hσ_pos)
        rw [inv_inv, smul_eq_mul] at h1
        rw [h1, ← mul_assoc, inv_mul_cancel₀ hσ_pos.ne', one_mul]
    _ = ∫ u in Set.Ioi (1 / Real.sqrt (1 + sSq)), ProbabilityTheory.gaussianPDFReal 0 1 u := by
        rw [one_mul, ← one_div]

/-- **Example 3 Strict Monotonicity (Section 5.2, line 743)**: `scaleCompOptRadius` is strictly
increasing on `[0, ∞)`. -/
theorem scaleCompOptRadius_strictMono : StrictMonoOn scaleCompOptRadius (Set.Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt; rw [Set.mem_Ici] at hs₁ hs₂
  rw [scaleCompOptRadius_eq_std hs₁, scaleCompOptRadius_eq_std hs₂]
  exact stdGaussian_tail_strictAnti (div_lt_div_of_pos_left zero_lt_one
    (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_lt_sqrt (by linarith) (by linarith)))

/-- For all `sSq ≥ 0`, `0 < scaleCompOptRadius sSq`. -/
theorem scaleCompOptRadius_pos {sSq : ℝ} (hs : 0 ≤ sSq) : 0 < scaleCompOptRadius sSq := by
  rw [scaleCompOptRadius_eq_std hs, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
    (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn]
  have hsupp : Function.support (ProbabilityTheory.gaussianPDFReal 0 1) = Set.univ := by
    ext u; simp [(ProbabilityTheory.gaussianPDFReal_pos 0 1 u one_ne_zero).ne']
  rw [hsupp, Set.univ_inter, Real.volume_Ioi]; simp

/-- **Example 3 Upper Bound (Section 5.2, line 743)**: For all `sSq ≥ 0`,
`scaleCompOptRadius sSq < 1 / 2`. -/
theorem scaleCompOptRadius_lt_half {sSq : ℝ} (hs : 0 ≤ sSq) : scaleCompOptRadius sSq < 1 / 2 := by
  rw [scaleCompOptRadius_eq_std hs, ← stdGaussian_integral_Ioi_zero]
  exact stdGaussian_tail_strictAnti (by positivity)

/-- **Example 3 Small-Noise Limit (Section 5.2, Eq. 72a)**: As `s^2 → 0^+`,
`scaleCompOptRadius s^2 → scaleCompOptRadius 0`. -/
theorem tendsto_scaleCompOptRadius_zero :
    Tendsto scaleCompOptRadius (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (scaleCompOptRadius 0)) := by
  have hc : ContinuousAt (fun sSq : ℝ ↦
      ∫ u in Set.Ioi (1 / Real.sqrt (1 + sSq)), ProbabilityTheory.gaussianPDFReal 0 1 u) 0 :=
    continuous_stdGaussian_tail.continuousAt.comp (ContinuousAt.div continuousAt_const
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id))
      (by norm_num))
  rw [scaleCompOptRadius_eq_std (le_refl (0 : ℝ))]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with sSq hsSq; exact (scaleCompOptRadius_eq_std hsSq.le).symm

/-- **Example 3 Large-Noise Limit (Section 5.2, Eq. 72b)**: As `s^2 → ∞`,
`scaleCompOptRadius s^2 → 1 / 2`. -/
theorem tendsto_scaleCompOptRadius_atTop :
    Tendsto scaleCompOptRadius atTop (𝓝 (1 / 2)) := by
  have hlim : Tendsto (fun sSq : ℝ ↦ 1 / Real.sqrt (1 + sSq)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id))
  have hc := (continuous_stdGaussian_tail.continuousAt.tendsto (x := 0)).comp hlim
  rw [stdGaussian_integral_Ioi_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with sSq hsSq
  exact (scaleCompOptRadius_eq_std hsSq).symm

end Papers.arxiv_2508_01065
