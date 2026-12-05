module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2509_00133.DistributionalLimits

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Singular-Limit Convergence and Refutation of the Hyperplane-Restriction Identity

This module establishes the `ε → 0⁺` singular-integral limit along `rowZeroMeanCoord m j` under a
continuous pushforward Lebesgue density, constructs a concrete non-vacuity witness on `[-1, 1]²`
for the repaired uniform bound of Lemma 4.3 (`abs_integral_rowZeroMeanCoord_smoothSignDeriv_le`),
and proves Case-2 disproofs of the singular-limit identity asserted in Step 3 of Theorem 4.1
(`main.tex` lines 817–820) of Dongwon Kim and Dongseok Lee, *Latent-Space Mean-Field Theory for
Deep BitNet-like Training: Constrained Gradient Flows with Smooth Quantization and STE Limits*
(`arXiv:2509.00133v1`).

## Main declarations

* `tendsto_integral_rowZeroMeanCoord_smoothSignDeriv`,
  `tendsto_integral_mul_rowZeroMeanCoord_smoothSignDeriv_of_ae_eq_one`,
  `tendsto_integral_mul_rowZeroMeanCoord_smoothSignDeriv_of_eqOn_box`: convergence of
  `∫ w, φ w * sgn_ε'(P(w)_j) dμ(w)` to `2 * ρ 0` as `ε → 0⁺` when `(P(·)_j)_# μ = ρ dz`.
* `uniformIntervalMeasure`, `uniformSquareMeasure`, `triangleDensity`,
  `uniformSquareMeasure_map_rowZeroMeanCoord`, `uniformSquareMeasure_hyperplane_zero`: uniform
  probability measure on `[-1, 1]² ⊆ EuclideanSpace ℝ (Fin 2)` whose pushforward along
  `rowZeroMeanCoord 2 0` has triangular Lebesgue density `z ↦ max 0 (1 - |z|)` and gives measure
  `0` to the hyperplane `{w | rowZeroMeanCoord 2 0 w = 0}`.
* `abs_integral_rowZeroMeanCoord_smoothSignDeriv_le_witness`: non-vacuity witness instantiating
  `abs_integral_rowZeroMeanCoord_smoothSignDeriv_le` on `uniformSquareMeasure`.
* `unitSquareBump`, `not_ste_singular_limit_claim_smooth_witness`,
  `not_ste_singular_limit_claim_dirac_witness`, `not_ste_singular_limit_claim`: `C_c^∞` test
  function and two counterexample probability measures (`uniformSquareMeasure` and
  `Measure.dirac 0`) refuting the Theorem 4.1 Step 3 singular-limit identity
  (`main.tex` lines 817–820).

## Source correspondence

* Section 4.2 (`lem:uniform_singular`, lines 611–638):
  `tendsto_integral_rowZeroMeanCoord_smoothSignDeriv`,
  `abs_integral_rowZeroMeanCoord_smoothSignDeriv_le_witness`.
* Section 4.3 (`thm:stability_ste`, Step 3, lines 817–820):
  `not_ste_singular_limit_claim_smooth_witness`, `not_ste_singular_limit_claim_dirac_witness`,
  `not_ste_singular_limit_claim`.

## Formalization Notes

* **Irreparable statement discrepancy in Theorem 4.1 Step 3 (`thm:stability_ste`, `main.tex`
  lines 817–820) (`arXiv:2509.00133v1`)**: The source claims that for every test function
  `φ ∈ C_c^1(ℝ^{m_ℓ})` and coordinate `(i, j)`,
  `lim_{k → ∞} ∫_K φ(w) sgn'_{ε_k}(P^(ℓ)(w)_{ij}) dμ^(ℓ)_{ε_k}(w, t) =`
  `2 ∫_{P^(ℓ)(w)_{ij} = 0} φ(w) dμ^(ℓ)_0(w, t)`.
  Even for a constant family `μ_ε = μ` of probability measures supported in the unit box
  `{w | ‖w‖_∞ ≤ 1}` and a smooth compactly supported bump `φ ∈ C_c^∞` equal to `1` on that box:
  1. For `μ = uniformSquareMeasure` (uniform on `[-1, 1]²`), the left-hand side converges to
     `2 * triangleDensity 0 = 2`, while the hyperplane `{w | rowZeroMeanCoord 2 0 w = 0}` has
     `μ`-measure `0`, so the right-hand side equals `0`
     (`not_ste_singular_limit_claim_smooth_witness`).
  2. For `μ = Measure.dirac 0`, the left-hand side equals `ε⁻¹ → +∞` as `ε → 0⁺`, whereas the
     right-hand side equals `2` (`not_ste_singular_limit_claim_dirac_witness`).
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_00133

/-! ### Singular-integral limit under continuous pushforward Lebesgue density -/

/-- If the pushforward of `μ` along `rowZeroMeanCoord m j` has a bounded measurable Lebesgue
density `ρ` continuous at `0` with `0 ≤ ρ 0`, then
`∫ w, smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ → 2 * ρ 0` as `ε → 0⁺`. -/
theorem tendsto_integral_rowZeroMeanCoord_smoothSignDeriv {m : ℕ} (j : Fin m)
    (μ : Measure (EuclideanSpace ℝ (Fin m)))
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) {Cρ : ℝ} (hCρ : ∀ z, |ρ z| ≤ Cρ)
    (hρ0 : ContinuousAt ρ 0) (hρ0_nonneg : 0 ≤ ρ 0)
    (hdens : μ.map (rowZeroMeanCoord m j) = volume.withDensity fun z ↦ ENNReal.ofReal (ρ z)) :
    Filter.Tendsto (fun ε ↦ ∫ w, smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * ρ 0)) := by
  have hcoord : Measurable (rowZeroMeanCoord m j) := (rowZeroMeanCoord m j).continuous.measurable
  let r : ℝ → ℝ := fun z ↦ (ENNReal.ofReal (ρ z)).toReal
  have hr_eq : ∀ z, r z = max (ρ z) 0 := fun z ↦ ENNReal.toReal_ofReal'
  have hr_meas : Measurable r := hρm.ennreal_ofReal.ennreal_toReal
  have hr_bd : ∀ z, |r z| ≤ Cρ := fun z ↦ by
    rw [hr_eq, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self (ρ z)).trans (hCρ z)) ((abs_nonneg (ρ z)).trans (hCρ z))
  have hr_cont : ContinuousAt r 0 := by
    have hfun : r = fun z ↦ max (ρ z) 0 := funext hr_eq
    rw [hfun]
    exact hρ0.max continuousAt_const
  have hr_zero : r 0 = ρ 0 := by rw [hr_eq, max_eq_left hρ0_nonneg]
  have hrewrite : ∀ ε : ℝ,
      ∫ w, smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ =
        ∫ z : ℝ, smoothSignDeriv ε z * r z := fun ε ↦ by
    have hsm : AEStronglyMeasurable (smoothSignDeriv ε) (μ.map (rowZeroMeanCoord m j)) :=
      (contDiff_smoothSignDeriv ε).continuous.aestronglyMeasurable
    rw [← integral_map hcoord.aemeasurable hsm, hdens,
      integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [r, smul_eq_mul, mul_comm]
  simp_rw [hrewrite, ← hr_zero]
  exact tendsto_integral_smoothSignDeriv_mul_of_continuousAt
    hr_meas.aestronglyMeasurable hr_bd hr_cont

/-- Singular-integral limit with a test function `φ` equal to `1` almost everywhere with respect
to `μ`. -/
theorem tendsto_integral_mul_rowZeroMeanCoord_smoothSignDeriv_of_ae_eq_one {m : ℕ} (j : Fin m)
    (μ : Measure (EuclideanSpace ℝ (Fin m)))
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) {Cρ : ℝ} (hCρ : ∀ z, |ρ z| ≤ Cρ)
    (hρ0 : ContinuousAt ρ 0) (hρ0_nonneg : 0 ≤ ρ 0)
    (hdens : μ.map (rowZeroMeanCoord m j) = volume.withDensity fun z ↦ ENNReal.ofReal (ρ z))
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ∀ᵐ w ∂μ, φ w = 1) :
    Filter.Tendsto (fun ε ↦ ∫ w, φ w * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * ρ 0)) := by
  have heq : ∀ ε : ℝ,
      ∫ w, φ w * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ =
        ∫ w, smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ := fun ε ↦
    integral_congr_ae (hφ.mono fun w hw ↦ by dsimp only; rw [hw, one_mul])
  simp_rw [heq]
  exact tendsto_integral_rowZeroMeanCoord_smoothSignDeriv j μ hρm hCρ hρ0 hρ0_nonneg hdens

/-- Singular-integral limit for a measure supported in `{w | vecMaxNorm w ≤ Mstar}` and a test
function `φ` equal to `1` on that box. -/
theorem tendsto_integral_mul_rowZeroMeanCoord_smoothSignDeriv_of_eqOn_box {m : ℕ} (j : Fin m)
    (μ : Measure (EuclideanSpace ℝ (Fin m))) {Mstar : ℝ}
    (hsupp : ∀ᵐ w ∂μ, vecMaxNorm w ≤ Mstar)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) {Cρ : ℝ} (hCρ : ∀ z, |ρ z| ≤ Cρ)
    (hρ0 : ContinuousAt ρ 0) (hρ0_nonneg : 0 ≤ ρ 0)
    (hdens : μ.map (rowZeroMeanCoord m j) = volume.withDensity fun z ↦ ENNReal.ofReal (ρ z))
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : ∀ w, vecMaxNorm w ≤ Mstar → φ w = 1) :
    Filter.Tendsto (fun ε ↦ ∫ w, φ w * smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (2 * ρ 0)) :=
  tendsto_integral_mul_rowZeroMeanCoord_smoothSignDeriv_of_ae_eq_one j μ hρm hCρ hρ0 hρ0_nonneg
    hdens (hsupp.mono hφ)

/-! ### Uniform probability measure on `[-1, 1]²` and triangular pushforward density -/

/-- The uniform probability measure on `[-1, 1] ⊆ ℝ`. -/
@[expose] def uniformIntervalMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1)

theorem uniformIntervalMeasure_def :
    uniformIntervalMeasure = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Set.Icc (-1 : ℝ) 1) := rfl

/-- `uniformIntervalMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUniformIntervalMeasure :
    IsProbabilityMeasure uniformIntervalMeasure := by
  refine ⟨?_⟩
  rw [uniformIntervalMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply_univ, Real.volume_Icc]
  have h2 : ENNReal.ofReal ((1 : ℝ) - -1) = 2 := by norm_num
  rw [h2, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top]

/-- The uniform probability measure on the unit square `[-1, 1]² ⊆ EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def uniformSquareMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (uniformIntervalMeasure.prod uniformIntervalMeasure).map
    (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2])

theorem uniformSquareMeasure_def :
    uniformSquareMeasure =
      (uniformIntervalMeasure.prod uniformIntervalMeasure).map
        (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) := rfl

private lemma measurable_pairToEuclidean :
    Measurable (fun p : ℝ × ℝ ↦ (WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2))) := by
  refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

/-- `uniformSquareMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance instIsProbabilityMeasureUniformSquareMeasure :
    IsProbabilityMeasure uniformSquareMeasure := by
  rw [uniformSquareMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_pairToEuclidean.aemeasurable).mpr
    inferInstance

private lemma ae_mem_Icc_uniformIntervalMeasure :
    ∀ᵐ x ∂uniformIntervalMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [ae_iff, uniformIntervalMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc]
  have hempty : {x : ℝ | ¬x ∈ Set.Icc (-1 : ℝ) 1} ∩ Set.Icc (-1 : ℝ) 1 = ∅ := by
    ext x; simp
  rw [hempty, measure_empty, mul_zero]

/-- `uniformSquareMeasure` is almost surely supported in the unit `ℓ^∞` box
`{w | vecMaxNorm w ≤ 1}`. -/
theorem ae_vecMaxNorm_le_one_uniformSquareMeasure :
    ∀ᵐ w ∂uniformSquareMeasure, vecMaxNorm w ≤ 1 := by
  have hmeas : MeasurableSet {w : EuclideanSpace ℝ (Fin 2) | vecMaxNorm w ≤ 1} :=
    isClosed_le (lipschitzWith_vecMaxNorm 2).continuous continuous_const |>.measurableSet
  rw [uniformSquareMeasure_def, ae_map_iff measurable_pairToEuclidean.aemeasurable hmeas]
  have hprod : ∀ᵐ p : ℝ × ℝ ∂(uniformIntervalMeasure.prod uniformIntervalMeasure),
      p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : ∀ᵐ p : ℝ × ℝ ∂(uniformIntervalMeasure.prod uniformIntervalMeasure),
        p.1 ∈ Set.Icc (-1 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        ae_mem_Icc_uniformIntervalMeasure
    have h2 : ∀ᵐ p : ℝ × ℝ ∂(uniformIntervalMeasure.prod uniformIntervalMeasure),
        p.2 ∈ Set.Icc (-1 : ℝ) 1 :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        ae_mem_Icc_uniformIntervalMeasure
    exact h1.and h2
  filter_upwards [hprod] with p hp
  rw [vecMaxNorm_le_iff zero_le_one]
  intro j
  fin_cases j
  · exact abs_le.mpr hp.1
  · exact abs_le.mpr hp.2

/-- The triangular Lebesgue density `z ↦ max 0 (1 - |z|)` on `ℝ`. -/
@[expose] def triangleDensity (z : ℝ) : ℝ := max 0 (1 - |z|)

theorem triangleDensity_def : triangleDensity = fun z : ℝ ↦ max 0 (1 - |z|) := rfl

@[simp, grind =]
theorem triangleDensity_apply (z : ℝ) : triangleDensity z = max 0 (1 - |z|) := rfl

theorem triangleDensity_nonneg (z : ℝ) : 0 ≤ triangleDensity z := le_max_left _ _

theorem triangleDensity_le_one (z : ℝ) : triangleDensity z ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg z])

theorem abs_triangleDensity_le_one (z : ℝ) : |triangleDensity z| ≤ 1 := by
  rw [abs_of_nonneg (triangleDensity_nonneg z)]
  exact triangleDensity_le_one z

theorem triangleDensity_zero : triangleDensity 0 = 1 := by simp [triangleDensity_apply]

theorem continuous_triangleDensity : Continuous triangleDensity :=
  continuous_const.max (continuous_const.sub continuous_abs)

private lemma rowZeroMeanCoord_pairToEuclidean (p : ℝ × ℝ) :
    rowZeroMeanCoord 2 0 (WithLp.toLp 2 ![p.1, p.2]) = (p.1 - p.2) / 2 := by
  simp only [rowZeroMeanCoord_apply, rowMean_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  ring

private lemma lintegral_comp_two_mul_add (y : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ z, f (2 * z + y) ∂volume = (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, f x ∂volume := by
  have hadd : ∫⁻ x, f (x + y) ∂volume = ∫⁻ x, f x ∂volume :=
    MeasureTheory.lintegral_add_right_eq_self f y
  have hmul : ∫⁻ z, f (2 * z + y) ∂volume =
      ENNReal.ofReal |(2 : ℝ)⁻¹| * ∫⁻ x, f (x + y) ∂volume := by
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ (2 : ℝ) (by norm_num)
    have hmap : Measure.map e volume = ENNReal.ofReal |(2 : ℝ)⁻¹| • volume :=
      Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0)
    have hlin := lintegral_map_equiv (fun x : ℝ ↦ f (x + y)) e (μ := volume)
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at hlin
    simpa [e, MeasurableEquiv.mulLeft₀] using hlin.symm
  rw [hmul, hadd, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma lintegral_indicator_Icc_shift (z : ℝ) :
    ∫⁻ y, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (2 * z + y)
      ∂uniformIntervalMeasure = ENNReal.ofReal (triangleDensity z) := by
  rw [uniformIntervalMeasure_def, lintegral_smul_measure, smul_eq_mul]
  have hset : {y : ℝ | y ∈ Set.Icc (-1 : ℝ) 1 ∧ 2 * z + y ∈ Set.Icc (-1 : ℝ) 1} =
      Set.Icc (max (-1 : ℝ) (-1 - 2 * z)) (min (1 : ℝ) (1 - 2 * z)) := by
    ext y
    simp only [Set.mem_Icc, max_le_iff, le_min_iff]
    constructor <;> intro h <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [h.1.1, h.1.2, h.2.1,
      h.2.2]
  have hind : ∫⁻ y, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (2 * z + y)
        ∂volume.restrict (Set.Icc (-1 : ℝ) 1) =
      volume (Set.Icc (max (-1 : ℝ) (-1 - 2 * z)) (min (1 : ℝ) (1 - 2 * z))) := by
    have hpre : (fun y : ℝ ↦ 2 * z + y) ⁻¹' Set.Icc (-1 : ℝ) 1 =
        Set.Icc (-1 - 2 * z) (1 - 2 * z) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Icc]; constructor <;> intro h <;> constructor <;>
        linarith
    have hmeas_pre : MeasurableSet ((fun y : ℝ ↦ 2 * z + y) ⁻¹' Set.Icc (-1 : ℝ) 1) := by
      rw [hpre]; exact measurableSet_Icc
    have heq : (fun y : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (2 * z + y)) =
        ((fun y : ℝ ↦ 2 * z + y) ⁻¹' Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) := by
      ext y
      by_cases hy : 2 * z + y ∈ Set.Icc (-1 : ℝ) 1
      · simp only [Set.indicator, Set.mem_preimage, hy, ↓reduceIte, Pi.one_apply]
      · simp only [Set.indicator, Set.mem_preimage, hy, ↓reduceIte]
    rw [heq, lintegral_indicator_one hmeas_pre, Measure.restrict_apply hmeas_pre]
    congr 1
    rw [← hset]
    ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, and_comm]; rfl
  rw [hind, Real.volume_Icc]
  have hlen : min (1 : ℝ) (1 - 2 * z) - max (-1 : ℝ) (-1 - 2 * z) = 2 * (1 - |z|) := by
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_nonpos hz, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [hlen, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
  rw [triangleDensity_apply]
  rcases le_total 0 (1 - |z|) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]

/-- The pushforward of `uniformSquareMeasure` along `rowZeroMeanCoord 2 0` has exact Lebesgue
density `triangleDensity` (`z ↦ max 0 (1 - |z|)`). -/
theorem uniformSquareMeasure_map_rowZeroMeanCoord :
    uniformSquareMeasure.map (rowZeroMeanCoord 2 0) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (triangleDensity z)) := by
  have hcoord : Measurable (rowZeroMeanCoord 2 0) := (rowZeroMeanCoord 2 0).continuous.measurable
  rw [uniformSquareMeasure_def, Measure.map_map hcoord measurable_pairToEuclidean]
  have hcomp : rowZeroMeanCoord 2 0 ∘ (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) =
      fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2 := funext rowZeroMeanCoord_pairToEuclidean
  rw [hcomp]
  ext s hs
  have hmeas_g : Measurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2) :=
    (measurable_fst.sub measurable_snd).div_const 2
  rw [Measure.map_apply hmeas_g hs, withDensity_apply _ hs]
  rw [Measure.prod_apply_symm (hmeas_g hs)]
  have hinner : ∀ y : ℝ,
      uniformIntervalMeasure ((Prod.mk · y) ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2) ⁻¹' s)) =
        ∫⁻ z, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (2 * z + y) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂volume := fun y ↦ by
    have hpre_meas : MeasurableSet
        ((Prod.mk · y) ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2) ⁻¹' s)) :=
      ((measurable_id.sub measurable_const).div_const 2) hs
    rw [← lintegral_indicator_one hpre_meas, uniformIntervalMeasure_def, lintegral_smul_measure,
      smul_eq_mul, ← lintegral_indicator measurableSet_Icc]
    have hfun : (fun x : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator
          (((Prod.mk · y) ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1 - p.2) / 2) ⁻¹' s)).indicator
            (1 : ℝ → ℝ≥0∞)) x) =
        fun x : ℝ ↦ (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) x *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x - y) / 2) := by
      ext x
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> by_cases hsx : (x - y) / 2 ∈ s <;>
        simp [hx, hsx]
    rw [hfun, ← lintegral_comp_two_mul_add y]
    refine lintegral_congr fun z ↦ ?_
    have hz : (2 * z + y - y) / 2 = z := by ring
    rw [hz]
  simp_rw [hinner]
  have hmeas_int : Measurable fun p : ℝ × ℝ ↦
      (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (2 * p.2 + p.1) *
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 := by
    have h1 : Measurable fun p : ℝ × ℝ ↦
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (2 * p.2 + p.1) :=
      (measurable_const.indicator measurableSet_Icc).comp
        ((measurable_const.mul measurable_snd).add measurable_fst)
    have h2 : Measurable fun p : ℝ × ℝ ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 :=
      (measurable_const.indicator hs).comp measurable_snd
    exact h1.mul h2
  rw [lintegral_lintegral_swap hmeas_int.aemeasurable]
  have hswap : ∀ z : ℝ,
      ∫⁻ y, (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (2 * z + y) *
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂uniformIntervalMeasure =
        s.indicator (fun z ↦ ENNReal.ofReal (triangleDensity z)) z := fun z ↦ by
    have hmeas_z : Measurable fun y : ℝ ↦
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) (2 * z + y) :=
      (measurable_const.indicator measurableSet_Icc).comp (measurable_const.add measurable_id)
    rw [lintegral_mul_const _ hmeas_z, lintegral_indicator_Icc_shift z]
    by_cases hz : z ∈ s <;> simp [hz]
  simp_rw [hswap]
  rw [lintegral_indicator hs]

/-- The zero-mean hyperplane `{w | rowZeroMeanCoord 2 0 w = 0}` has `uniformSquareMeasure`-measure
zero. -/
theorem uniformSquareMeasure_hyperplane_zero :
    uniformSquareMeasure {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0} = 0 := by
  have hcoord : Measurable (rowZeroMeanCoord 2 0) := (rowZeroMeanCoord 2 0).continuous.measurable
  have hset : {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0} =
      rowZeroMeanCoord 2 0 ⁻¹' ({0} : Set ℝ) := rfl
  rw [hset, ← Measure.map_apply hcoord (measurableSet_singleton 0),
    uniformSquareMeasure_map_rowZeroMeanCoord, withDensity_apply _ (measurableSet_singleton 0),
    Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]

/-! ### Non-vacuity witness for repaired Lemma 4.3 -/

/-- Non-vacuity witness instantiating the repaired uniform singular-integral bound
`abs_integral_rowZeroMeanCoord_smoothSignDeriv_le` on `uniformSquareMeasure` and `φ ≡ 1`. -/
theorem abs_integral_rowZeroMeanCoord_smoothSignDeriv_le_witness :
    IsProbabilityMeasure uniformSquareMeasure ∧
      (∀ᵐ w ∂uniformSquareMeasure, vecMaxNorm w ≤ 1) ∧
      uniformSquareMeasure.map (rowZeroMeanCoord 2 0) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (triangleDensity z)) ∧
      (∀ z, |triangleDensity z| ≤ 1) ∧
      ∀ {ε : ℝ}, 0 < ε →
        |∫ w, (1 : ℝ) * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w) ∂uniformSquareMeasure| ≤
          2 * 1 * 1 := by
  refine ⟨inferInstance, ae_vecMaxNorm_le_one_uniformSquareMeasure,
    uniformSquareMeasure_map_rowZeroMeanCoord, abs_triangleDensity_le_one, ?_⟩
  intro ε hε
  exact abs_integral_rowZeroMeanCoord_smoothSignDeriv_le (0 : Fin 2) uniformSquareMeasure
    continuous_triangleDensity.measurable abs_triangleDensity_le_one
    uniformSquareMeasure_map_rowZeroMeanCoord aestronglyMeasurable_const
    (fun _ ↦ by norm_num) hε

/-! ### Case-2 disproofs of the Theorem 4.1 Step 3 singular-limit identity -/

private def unitSquareBumpStruct : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Explicit `C_c^∞` bump test function on `EuclideanSpace ℝ (Fin 2)` equal to `1` on the closed
ball of radius `2` (hence on the entire unit box `{w | vecMaxNorm w ≤ 1}`). -/
def unitSquareBump : EuclideanSpace ℝ (Fin 2) → ℝ := unitSquareBumpStruct

theorem unitSquareBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) unitSquareBump :=
  unitSquareBumpStruct.contDiff

theorem unitSquareBump_hasCompactSupport : HasCompactSupport unitSquareBump :=
  unitSquareBumpStruct.hasCompactSupport

theorem unitSquareBump_eq_one_of_vecMaxNorm_le_one {w : EuclideanSpace ℝ (Fin 2)}
    (hw : vecMaxNorm w ≤ 1) : unitSquareBump w = 1 := by
  refine unitSquareBumpStruct.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖w‖ ≤ √(2 : ℝ) * vecMaxNorm w := norm_le_sqrt_mul_vecMaxNorm w
  have hsqrt : √(2 : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  calc
    ‖w‖ ≤ √(2 : ℝ) * vecMaxNorm w := hnorm
    _ ≤ √(2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)
    _ = √(2 : ℝ) := mul_one _
    _ ≤ 2 := hsqrt

@[simp]
theorem unitSquareBump_zero : unitSquareBump 0 = 1 := by
  refine unitSquareBump_eq_one_of_vecMaxNorm_le_one ?_
  rw [vecMaxNorm_le_iff zero_le_one]
  intro j
  simp

/-- Case-2 disproof of the Theorem 4.1 Step 3 singular-limit claim (`main.tex` lines 817–820) via
the smooth uniform measure `uniformSquareMeasure` on `[-1, 1]²`: the singular integral converges
to `2 * triangleDensity 0 = 2`, whereas the hyperplane integral against `uniformSquareMeasure` is
`0`. -/
theorem not_ste_singular_limit_claim_smooth_witness :
    (ContDiff ℝ (⊤ : ℕ∞) unitSquareBump ∧ HasCompactSupport unitSquareBump) ∧
      (IsProbabilityMeasure uniformSquareMeasure ∧
        (∀ᵐ w ∂uniformSquareMeasure, vecMaxNorm w ≤ 1)) ∧
      Filter.Tendsto
        (fun ε ↦ ∫ w, unitSquareBump w * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w)
          ∂uniformSquareMeasure)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 2) ∧
      2 * ∫ w in {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0},
          unitSquareBump w ∂uniformSquareMeasure = 0 ∧
      ¬ Filter.Tendsto
        (fun ε ↦ ∫ w, unitSquareBump w * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w)
          ∂uniformSquareMeasure)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (2 * ∫ w in {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0},
          unitSquareBump w ∂uniformSquareMeasure)) := by
  have htendsto : Filter.Tendsto
      (fun ε ↦ ∫ w, unitSquareBump w * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w)
        ∂uniformSquareMeasure)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 2) := by
    simpa only [triangleDensity_zero, mul_one] using
      tendsto_integral_mul_rowZeroMeanCoord_smoothSignDeriv_of_eqOn_box (0 : Fin 2)
        uniformSquareMeasure ae_vecMaxNorm_le_one_uniformSquareMeasure
        continuous_triangleDensity.measurable abs_triangleDensity_le_one
        continuous_triangleDensity.continuousAt (triangleDensity_nonneg 0)
        uniformSquareMeasure_map_rowZeroMeanCoord
        (fun _ hw ↦ unitSquareBump_eq_one_of_vecMaxNorm_le_one hw)
  have hzero :
      2 * ∫ w in {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0},
          unitSquareBump w ∂uniformSquareMeasure = 0 := by
    rw [setIntegral_measure_zero _ uniformSquareMeasure_hyperplane_zero, mul_zero]
  refine ⟨⟨unitSquareBump_contDiff, unitSquareBump_hasCompactSupport⟩,
    ⟨inferInstance, ae_vecMaxNorm_le_one_uniformSquareMeasure⟩, htendsto, hzero, ?_⟩
  rw [hzero]
  intro hfalse
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique htendsto hfalse
  norm_num at h20

/-- Case-2 disproof of the Theorem 4.1 Step 3 singular-limit claim (`main.tex` lines 817–820) via
the atomic probability measure `Measure.dirac 0`: the singular integral equals `ε⁻¹` and diverges
to `+∞`, whereas `2 * ∫_{P(w)_0 = 0} φ dδ₀ = 2`. -/
theorem not_ste_singular_limit_claim_dirac_witness :
    (∀ {ε : ℝ}, 0 < ε →
        ∫ w, unitSquareBump w * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w)
          ∂Measure.dirac 0 = ε⁻¹) ∧
      Filter.Tendsto
        (fun ε ↦ ∫ w, unitSquareBump w * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w)
          ∂Measure.dirac 0)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧
      2 * ∫ w in {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0},
          unitSquareBump w ∂Measure.dirac 0 = 2 ∧
      ¬ Filter.Tendsto
        (fun ε ↦ ∫ w, unitSquareBump w * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w)
          ∂Measure.dirac 0)
        (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (2 * ∫ w in {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0},
          unitSquareBump w ∂Measure.dirac 0)) := by
  have heval : ∀ ε : ℝ,
      ∫ w, unitSquareBump w * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w) ∂Measure.dirac 0 =
        ε⁻¹ := fun ε ↦ by
    rw [integral_dirac, unitSquareBump_zero]
    simp [rowZeroMeanCoord_apply, smoothSignDeriv_def]
  have hatTop : Filter.Tendsto
      (fun ε ↦ ∫ w, unitSquareBump w * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w)
        ∂Measure.dirac 0)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simp_rw [heval]
    exact tendsto_inv_nhdsGT_zero
  have hrhs :
      2 * ∫ w in {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0},
          unitSquareBump w ∂Measure.dirac 0 = 2 := by
    have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0} := by
      simp [rowZeroMeanCoord_apply]
    have hmeas : MeasurableSet
        {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0} :=
      isClosed_eq (rowZeroMeanCoord 2 0).continuous continuous_const |>.measurableSet
    rw [MeasureTheory.restrict_dirac' hmeas, ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
      integral_dirac, unitSquareBump_zero, mul_one]
  refine ⟨fun {_} _ ↦ heval _, hatTop, hrhs, ?_⟩
  rw [hrhs]
  intro hfalse
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (3 : ℝ) < ε⁻¹ :=
    (Filter.tendsto_atTop.mp tendsto_inv_nhdsGT_zero) 4 |>.mono fun _ h ↦ by linarith
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε⁻¹ < 3 := by
    simpa only [heval] using hfalse.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < 3))
  rcases (h1.and h2).exists with ⟨ε, hlt, hgt⟩
  linarith

/-- Direct negation of the universal Theorem 4.1 Step 3 singular-limit identity on the unit box
`{w | vecMaxNorm w ≤ 1}` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_ste_singular_limit_claim :
    ¬ ∀ (μ : Measure (EuclideanSpace ℝ (Fin 2))),
        IsProbabilityMeasure μ →
        (∀ᵐ w ∂μ, vecMaxNorm w ≤ 1) →
        ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ →
          HasCompactSupport φ →
          Filter.Tendsto
            (fun ε ↦ ∫ w, φ w * smoothSignDeriv ε (rowZeroMeanCoord 2 0 w) ∂μ)
            (nhdsWithin 0 (Set.Ioi 0))
            (𝓝 (2 * ∫ w in {w : EuclideanSpace ℝ (Fin 2) | rowZeroMeanCoord 2 0 w = 0},
              φ w ∂μ)) := by
  intro h
  rcases not_ste_singular_limit_claim_smooth_witness with
    ⟨⟨hcd, hcs⟩, ⟨hprob, hsupp⟩, _, _, hnot⟩
  exact hnot (h uniformSquareMeasure hprob hsupp unitSquareBump hcd hcs)

end Papers.arxiv_2509_00133
