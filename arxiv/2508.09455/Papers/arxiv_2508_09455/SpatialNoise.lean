module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. McGinnis, Xinbo Li, Toshiyuki
   Ogawa, Yoichiro Mori, "Isochronal Phase Reduction and Speed Correction of a Pulse in a
   Stochastic Kinematic Model", arXiv:2508.09455 (v1), https://arxiv.org/abs/2508.09455v1, DOI:
   https://doi.org/10.1137/25m1787720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Spatially Correlated Periodic Noise and Periodized Gaussian Covariance

Translationally invariant spatially correlated Fourier Brownian forcing, its correlation kernel on
`ℝ` and `AddCircle L`, orthogonal Gaussian mode rotations establishing distributional shift
invariance, scalar and single-wavenumber specializations, and the normalized periodized Gaussian
covariance kernel `C_{ℓ, L}`.

## Main declarations

* **Fourier spatial covariance**: `spatialFourierCovariance`, `circleFourierCovariance`,
  `summable_spatialFourierCovariance_term`, `spatialFourierCovariance_neg`,
  `spatialFourierCovariance_periodic`, `continuous_spatialFourierCovariance`,
  `spatialFourierCovariance_zero`, `spatialFourierCovariance_zero_eq_one_iff`,
  `abs_spatialFourierCovariance_le`, `spatialFourierCovariance_posSemidef`,
  `continuous_circleFourierCovariance`.
* **Fourier Brownian forcing and translation invariance**: `spatialNoiseTrunc`, `spatialNoise`,
  `rotatedSpatialModes`, `spatialNoiseTrunc_add_eq_rotated`, `integral_spatialNoiseTrunc`,
  `integral_spatialNoiseTrunc_mul`, `tendsto_integral_spatialNoiseTrunc_mul`,
  `hasLaw_gaussianRotation_fst`, `hasLaw_gaussianRotation_snd`, `indepFun_gaussianRotation`,
  `hasLaw_gaussianRotation_prod`, `hasLaw_spatialNoiseTrunc`, `hasLaw_spatialNoiseTrunc_shift`,
  `integral_spatialNoiseTrunc_shift_mul`, `sin_cos_sq_eq_iff_shift_invariant_mode`,
  `spatialFourierCovariance_of_scalarNoise`, `spatialNoiseTrunc_of_scalarNoise`,
  `tsum_sq_of_singleWavenumberFive`, `spatialFourierCovariance_of_singleWavenumberFive`.
* **Normalized periodized Gaussian covariance**: `periodizedGaussianCovariance`,
  `tsum_exp_neg_mul_add_int_mul_sq`, `periodizedGaussianCovariance_eq_gaussianLatticeSum`,
  `periodizedGaussianCovariance_zero`, `periodizedGaussianCovariance_neg`,
  `periodizedGaussianCovariance_periodic`, `periodizedGaussianCovariance_pos`,
  `contDiff_periodizedGaussianCovariance`, `circlePeriodizedGaussianCovariance`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2508.09455v1`):
`\label{E:Noise_expansion}` (lines 416–420), `\label{Correlation}` (420–425),
`\label{Normalization}` (427–430, 905–907), translation invariance (420, 437, 651–664),
scalar noise (1042), single-wavenumber `a_5 = 1` forcing (1163–1166), and normalized periodized
Gaussian covariance `C_{ℓ, L}` (1279–1282).

## Formalization Notes
None in the results formalized in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_09455

open MeasureTheory Filter Finset ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

private lemma hasLaw_finsetSum_gaussianReal {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {X : ι → Ω → ℝ} {m : ι → ℝ} {v : ι → ℝ≥0}
    (hLaw : ∀ i ∈ s, HasLaw (X i) (gaussianReal (m i) (v i)) P)
    (hInd : iIndepFun (s.restrict X) P) :
    HasLaw (fun ω ↦ ∑ i ∈ s, X i ω) (gaussianReal (∑ i ∈ s, m i) (∑ i ∈ s, v i)) P where
  aemeasurable := Finset.aemeasurable_fun_sum s fun i hi ↦ (hLaw i hi).aemeasurable
  map_eq := Measure.ext_of_charFun <| funext fun z ↦ by
    rw [hInd.charFun_map_fun_finsetSum_eq_prod (fun i hi ↦ (hLaw i hi).aemeasurable),
      Finset.prod_apply, charFun_gaussianReal, Finset.prod_congr rfl fun i hi ↦ by
        rw [(hLaw i hi).map_eq, charFun_gaussianReal], ← Complex.exp_sum]
    congr 1
    simp only [Complex.ofReal_sum, NNReal.coe_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Finset.sum_div]

private lemma iIndepFun_restrict_of_comp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ι → Ω → ℝ} (c : ι → ℝ) (s : Finset ι) (hind : iIndepFun W P) :
    iIndepFun (s.restrict (fun i ω ↦ c i * W i ω)) P :=
  (hind.comp (fun i x ↦ c i * x) (fun _ ↦ by fun_prop)).restrict s

/-! ### 1. Spatially correlated Fourier noise and correlation function -/

/-- Spatial correlation function `C(z) = a_0^2 + ∑' n, a_{n+1}^2 cos(2 π (n+1) z / L)`. -/
def spatialFourierCovariance (L : ℝ) (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  (a 0) ^ 2 + ∑' n : ℕ, (a (n + 1)) ^ 2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z / L)

theorem spatialFourierCovariance_def (L : ℝ) (a : ℕ → ℝ) (z : ℝ) :
    spatialFourierCovariance L a z =
      (a 0) ^ 2 + ∑' n : ℕ, (a (n + 1)) ^ 2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z / L) :=
  rfl

/-- Under `ℓ²` summability of `a`, the cosine series in `spatialFourierCovariance` converges. -/
theorem summable_spatialFourierCovariance_term (L : ℝ) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ (a n) ^ 2)) (z : ℝ) :
    Summable (fun n : ℕ ↦
      (a (n + 1)) ^ 2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z / L)) := by
  refine (ha.comp_injective (add_left_injective 1)).of_norm_bounded fun n ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

/-- Evenness of the spatial Fourier correlation function: `C(-z) = C(z)`. -/
@[simp]
theorem spatialFourierCovariance_neg (L : ℝ) (a : ℕ → ℝ) (z : ℝ) :
    spatialFourierCovariance L a (-z) = spatialFourierCovariance L a z := by
  rw [spatialFourierCovariance_def, spatialFourierCovariance_def]; congr 1
  refine tsum_congr fun n ↦ ?_
  rw [show 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (-z) / L =
    -(2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z / L) by ring, Real.cos_neg]

/-- `L`-periodicity of the spatial Fourier correlation function for `L ≠ 0`. -/
theorem spatialFourierCovariance_periodic {L : ℝ} (hL : L ≠ 0) (a : ℕ → ℝ) :
    Function.Periodic (spatialFourierCovariance L a) L := fun z ↦ by
  rw [spatialFourierCovariance_def, spatialFourierCovariance_def]; congr 1
  refine tsum_congr fun n ↦ ?_
  have harg : 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (z + L) / L =
      2 * Real.pi * ((n + 1 : ℕ) : ℝ) * z / L + (n + 1 : ℕ) * (2 * Real.pi) := by field_simp
  rw [harg, Real.cos_add_nat_mul_two_pi]

/-- Period shift identity `C(z + L) = C(z)` for `spatialFourierCovariance`. -/
@[simp]
theorem spatialFourierCovariance_add_period (L : ℝ) (a : ℕ → ℝ) (z : ℝ) :
    spatialFourierCovariance L a (z + L) = spatialFourierCovariance L a z := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · exact spatialFourierCovariance_periodic hL a z

/-- Continuity of `spatialFourierCovariance L a` under `ℓ²` summability of `a`. -/
theorem continuous_spatialFourierCovariance (L : ℝ) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ (a n) ^ 2)) : Continuous (spatialFourierCovariance L a) := by
  refine continuous_const.add (continuous_tsum (fun _ ↦ by fun_prop)
    (ha.comp_injective (add_left_injective 1)) fun n z ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

/-- At zero separation, `C(0) = ∑' n, (a n)^2` under `ℓ²` summability. -/
theorem spatialFourierCovariance_zero {L : ℝ} {a : ℕ → ℝ} (ha : Summable (fun n ↦ (a n) ^ 2)) :
    spatialFourierCovariance L a 0 = ∑' n : ℕ, (a n) ^ 2 := by
  rw [spatialFourierCovariance_def]; simp only [mul_zero, zero_div, Real.cos_zero, mul_one]
  simpa using ha.sum_add_tsum_nat_add 1

/-- Unit-energy normalization `C(0) = 1 ↔ ∑' n, (a n)^2 = 1` under `ℓ²` summability. -/
theorem spatialFourierCovariance_zero_eq_one_iff {L : ℝ} {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ (a n) ^ 2)) :
    spatialFourierCovariance L a 0 = 1 ↔ ∑' n : ℕ, (a n) ^ 2 = 1 := by
  rw [spatialFourierCovariance_zero ha]

/-- Uniform Cauchy-Schwarz bound `|C(z)| ≤ C(0)` for the spatial Fourier covariance kernel. -/
theorem abs_spatialFourierCovariance_le (L : ℝ) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ (a n) ^ 2)) (z : ℝ) :
    |spatialFourierCovariance L a z| ≤ spatialFourierCovariance L a 0 := by
  rw [spatialFourierCovariance_zero ha, ← ha.sum_add_tsum_nat_add 1, Finset.sum_range_one,
    spatialFourierCovariance_def]
  have hterm := summable_spatialFourierCovariance_term L ha z
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs]; gcongr
  refine (norm_tsum_le_tsum_norm hterm.norm).trans (Summable.tsum_le_tsum (fun n ↦ ?_)
    hterm.norm (ha.comp_injective (add_left_injective 1)))
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

/-- Positive semi-definiteness of the translation-invariant kernel `(x, y) ↦ C(x - y)`. -/
theorem spatialFourierCovariance_posSemidef (L : ℝ) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ (a n) ^ 2)) {m : ℕ} (pts c : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * spatialFourierCovariance L a (pts i - pts j) := by
  have hterm (i j : Fin m) : c i * c j * spatialFourierCovariance L a (pts i - pts j) =
      (a 0) ^ 2 * (c i * c j) + ∑' n : ℕ, c i * c j *
        ((a (n + 1)) ^ 2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (pts i - pts j) / L)) := by
    rw [spatialFourierCovariance_def, mul_add, ← tsum_mul_left]; ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hfirst : (∑ i : Fin m, ∑ j : Fin m, (a 0) ^ 2 * (c i * c j)) =
      (a 0) ^ 2 * (∑ i : Fin m, c i) ^ 2 := by simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
  rw [hfirst]; refine add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  have hsumm (i j : Fin m) :=
    (summable_spatialFourierCovariance_term L ha (pts i - pts j)).mul_left (c i * c j)
  simp_rw [← Summable.tsum_finsetSum fun j _ ↦ hsumm _ j]
  rw [← Summable.tsum_finsetSum fun i _ ↦ summable_sum fun j _ ↦ hsumm i j]
  refine tsum_nonneg fun n ↦ ?_
  let ω : ℝ := 2 * Real.pi * ((n + 1 : ℕ) : ℝ) / L
  have hcos : (∑ i : Fin m, ∑ j : Fin m, c i * c j *
        ((a (n + 1)) ^ 2 * Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (pts i - pts j) / L))) =
      (a (n + 1)) ^ 2 * ((∑ i : Fin m, c i * Real.cos (ω * pts i)) ^ 2 +
        (∑ i : Fin m, c i * Real.sin (ω * pts i)) ^ 2) := by
    simp_rw [show ∀ i j : Fin m, 2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (pts i - pts j) / L =
      ω * pts i - ω * pts j from fun _ _ ↦ by dsimp only [ω]; ring,
      Real.cos_sub, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcos]; positivity

/-- Torus descent of `spatialFourierCovariance L a` to `AddCircle L` for `0 < L`. -/
def circleFourierCovariance {L : ℝ} (hL : 0 < L) (a : ℕ → ℝ) : AddCircle L → ℝ :=
  (spatialFourierCovariance_periodic hL.ne' a).lift

theorem circleFourierCovariance_def {L : ℝ} (hL : 0 < L) (a : ℕ → ℝ) :
    circleFourierCovariance hL a = (spatialFourierCovariance_periodic hL.ne' a).lift := rfl

@[simp, grind =]
theorem circleFourierCovariance_coe {L : ℝ} (hL : 0 < L) (a : ℕ → ℝ) (z : ℝ) :
    circleFourierCovariance hL a (z : AddCircle L) = spatialFourierCovariance L a z := rfl

/-- Evenness of `circleFourierCovariance` on `AddCircle L`. -/
@[simp]
theorem circleFourierCovariance_neg {L : ℝ} (hL : 0 < L) (a : ℕ → ℝ) (z : AddCircle L) :
    circleFourierCovariance hL a (-z) = circleFourierCovariance hL a z := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rw [← AddCircle.coe_neg, circleFourierCovariance_coe, circleFourierCovariance_coe,
      spatialFourierCovariance_neg]

/-- Value at zero on `AddCircle L`: `C(0) = ∑' n, (a n)^2` under `ℓ²` summability. -/
theorem circleFourierCovariance_zero {L : ℝ} (hL : 0 < L) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ (a n) ^ 2)) : circleFourierCovariance hL a 0 = ∑' n : ℕ, (a n) ^ 2 := by
  rw [← AddCircle.coe_zero, circleFourierCovariance_coe, spatialFourierCovariance_zero ha]

/-- Continuity of `circleFourierCovariance hL a` on `AddCircle L` under `ℓ²` summability. -/
theorem continuous_circleFourierCovariance {L : ℝ} (hL : 0 < L) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ (a n) ^ 2)) : Continuous (circleFourierCovariance hL a) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_spatialFourierCovariance L ha)

/-- Uniform bound `|C(z)| ≤ C(0)` on `AddCircle L`. -/
theorem abs_circleFourierCovariance_le {L : ℝ} (hL : 0 < L) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ (a n) ^ 2)) (z : AddCircle L) :
    |circleFourierCovariance hL a z| ≤ circleFourierCovariance hL a 0 := by
  induction z using QuotientAddGroup.induction_on with
  | H x => rw [← AddCircle.coe_zero, circleFourierCovariance_coe, circleFourierCovariance_coe]
           exact abs_spatialFourierCovariance_le L ha x

/-! ### 2. Truncated and infinite Fourier spatial Brownian noise -/

/-- `N`-mode truncated spatially correlated periodic Fourier Brownian forcing on `[0, L]`. -/
def spatialNoiseTrunc {Ω : Type*} (L : ℝ) (a : ℕ → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ) (N : ℕ)
    (t : ℝ≥0) (x : ℝ) (ω : Ω) : ℝ :=
  a 0 * W 0 t ω + ∑ k ∈ Finset.range N,
    (a (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 1) t ω +
      a (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 2) t ω)

theorem spatialNoiseTrunc_def {Ω : Type*} (L : ℝ) (a : ℕ → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ) (N : ℕ)
    (t : ℝ≥0) (x : ℝ) (ω : Ω) :
    spatialNoiseTrunc L a W N t x ω = a 0 * W 0 t ω + ∑ k ∈ Finset.range N,
      (a (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 1) t ω +
        a (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 2) t ω) := rfl

/-- Infinite Fourier series spatially correlated periodic Brownian forcing. -/
def spatialNoise {Ω : Type*} (L : ℝ) (a : ℕ → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (x : ℝ) (ω : Ω) : ℝ :=
  a 0 * W 0 t ω + ∑' k : ℕ,
    (a (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 1) t ω +
      a (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 2) t ω)

theorem spatialNoise_def {Ω : Type*} (L : ℝ) (a : ℕ → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (x : ℝ) (ω : Ω) :
    spatialNoise L a W t x ω = a 0 * W 0 t ω + ∑' k : ℕ,
      (a (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 1) t ω +
        a (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 2) t ω) := rfl

@[simp, grind =]
theorem spatialNoiseTrunc_zero {Ω : Type*} (L : ℝ) (a : ℕ → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (x : ℝ) (ω : Ω) : spatialNoiseTrunc L a W 0 t x ω = a 0 * W 0 t ω := by
  simp [spatialNoiseTrunc_def]

/-- Pointwise convergence `spatialNoiseTrunc → spatialNoise` when the mode series is summable. -/
theorem tendsto_spatialNoiseTrunc_of_summable {Ω : Type*} (L : ℝ) (a : ℕ → ℝ)
    (W : ℕ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (x : ℝ) (ω : Ω)
    (hsum : Summable (fun k : ℕ ↦
      a (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 1) t ω +
        a (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) * W (2 * k + 2) t ω)) :
    Tendsto (fun N ↦ spatialNoiseTrunc L a W N t x ω) atTop (𝓝 (spatialNoise L a W t x ω)) := by
  simp_rw [spatialNoiseTrunc_def, spatialNoise_def]
  exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat

private def spatialModeWeight (L : ℝ) (a : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => a 0
  | n + 1 =>
    if Even n then a (n / 2 + 1) * Real.sin (2 * Real.pi * ((n / 2 + 1 : ℕ) : ℝ) * x / L)
    else a (n / 2 + 1) * Real.cos (2 * Real.pi * ((n / 2 + 1 : ℕ) : ℝ) * x / L)

private lemma spatialModeWeight_odd (L : ℝ) (a : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    spatialModeWeight L a x (2 * k + 1) =
      a (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) := by
  change (if Even (2 * k) then _ else _) = _
  simp only [even_two_mul k, ↓reduceIte, show (2 * k) / 2 = k by omega]

private lemma spatialModeWeight_even (L : ℝ) (a : ℕ → ℝ) (x : ℝ) (k : ℕ) :
    spatialModeWeight L a x (2 * k + 2) =
      a (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L) := by
  have ho : ¬ Even (2 * k + 1) := by simp
  change (if Even (2 * k + 1) then _ else _) = _
  simp only [ho, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]

private lemma spatialNoiseTrunc_eq_sum_range {Ω : Type*} (L : ℝ) (a : ℕ → ℝ)
    (W : ℕ → ℝ≥0 → Ω → ℝ) (N : ℕ) (t : ℝ≥0) (x : ℝ) (ω : Ω) :
    spatialNoiseTrunc L a W N t x ω =
      ∑ j ∈ Finset.range (2 * N + 1), spatialModeWeight L a x j * W j t ω := by
  induction N with
  | zero => simp [spatialNoiseTrunc_def, spatialModeWeight]
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ← ih, show (2 * N + 1) + 1 = 2 * N + 2 by omega,
      spatialModeWeight_odd, spatialModeWeight_even]
    simp_rw [spatialNoiseTrunc_def]; rw [Finset.sum_range_succ]; ring

private lemma sum_spatialModeWeight_mul (L : ℝ) (a : ℕ → ℝ) (N : ℕ) (x y : ℝ) :
    (∑ j ∈ Finset.range (2 * N + 1), spatialModeWeight L a x j * spatialModeWeight L a y j) =
      (a 0) ^ 2 + ∑ k ∈ Finset.range N,
        (a (k + 1)) ^ 2 * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x - y) / L) := by
  induction N with
  | zero => simp [spatialModeWeight, sq]
  | succ N ih =>
    rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, show (2 * N + 1) + 1 = 2 * N + 2 by omega,
      spatialModeWeight_odd, spatialModeWeight_odd, spatialModeWeight_even,
      spatialModeWeight_even, Finset.sum_range_succ,
      show 2 * Real.pi * ((N + 1 : ℕ) : ℝ) * (x - y) / L =
        2 * Real.pi * ((N + 1 : ℕ) : ℝ) * x / L - 2 * Real.pi * ((N + 1 : ℕ) : ℝ) * y / L by ring,
      Real.cos_sub]; ring

/-- Rotated Brownian mode family associated with a spatial shift `s` on a domain of period `L`. -/
def rotatedSpatialModes {Ω : Type*} (L s : ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ) : ℕ → ℝ≥0 → Ω → ℝ
  | 0, t, ω => W 0 t ω
  | n + 1, t, ω =>
    let k := n / 2; let φ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s / L
    if Even n then Real.cos φ * W (2 * k + 1) t ω - Real.sin φ * W (2 * k + 2) t ω
    else Real.sin φ * W (2 * k + 1) t ω + Real.cos φ * W (2 * k + 2) t ω

theorem rotatedSpatialModes_def {Ω : Type*} (L s : ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ) :
    rotatedSpatialModes L s W = fun j t ω ↦ match j with
      | 0 => W 0 t ω
      | n + 1 =>
        let k := n / 2; let φ := 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s / L
        if Even n then Real.cos φ * W (2 * k + 1) t ω - Real.sin φ * W (2 * k + 2) t ω
        else Real.sin φ * W (2 * k + 1) t ω + Real.cos φ * W (2 * k + 2) t ω := by
  ext (_ | n) t ω <;> rfl

/-- Spatial shift `x ↦ x + s` of `spatialNoiseTrunc` equals rotating each mode pair. -/
theorem spatialNoiseTrunc_add_eq_rotated {Ω : Type*} (L : ℝ) (a : ℕ → ℝ)
    (W : ℕ → ℝ≥0 → Ω → ℝ) (N : ℕ) (t : ℝ≥0) (x s : ℝ) (ω : Ω) :
    spatialNoiseTrunc L a W N t (x + s) ω =
      spatialNoiseTrunc L a (rotatedSpatialModes L s W) N t x ω := by
  rw [spatialNoiseTrunc_def, spatialNoiseTrunc_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have ho : ¬ Even (2 * k + 1) := by simp
  have h1 : rotatedSpatialModes L s W (2 * k + 1) t ω =
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s / L) * W (2 * k + 1) t ω -
        Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s / L) * W (2 * k + 2) t ω := by
    simp only [rotatedSpatialModes, even_two_mul k, ↓reduceIte, show (2 * k) / 2 = k by omega]
  have h2 : rotatedSpatialModes L s W (2 * k + 2) t ω =
      Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s / L) * W (2 * k + 1) t ω +
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s / L) * W (2 * k + 2) t ω := by
    change rotatedSpatialModes L s W ((2 * k + 1) + 1) t ω = _
    simp only [rotatedSpatialModes, ho, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]
  rw [h1, h2, show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x + s) / L =
    2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L + 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * s / L by ring,
    Real.sin_add, Real.cos_add]; ring

section SpatialNoiseMoments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The truncated spatial Fourier Brownian forcing has mean zero at every `(t, x)`. -/
theorem integral_spatialNoiseTrunc (L : ℝ) (a : ℕ → ℝ) {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsPreBrownianReal (W k) P) (N : ℕ) (t : ℝ≥0) (x : ℝ) :
    ∫ ω, spatialNoiseTrunc L a W N t x ω ∂P = 0 := by
  simp_rw [spatialNoiseTrunc_eq_sum_range]
  rw [integral_finsetSum _ fun j _ ↦ ((hW j).integrable_eval t).const_mul _]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, (hW j).integral_eval t, mul_zero]

private lemma memLp_two_spatialNoiseTrunc (L : ℝ) (a : ℕ → ℝ) {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsPreBrownianReal (W k) P) (N : ℕ) (t : ℝ≥0) (x : ℝ) :
    MemLp (spatialNoiseTrunc L a W N t x) 2 P := by
  rw [show spatialNoiseTrunc L a W N t x =
    ∑ j ∈ Finset.range (2 * N + 1), fun ω ↦ spatialModeWeight L a x j * W j t ω by
      ext ω; simp [spatialNoiseTrunc_eq_sum_range]]
  exact memLp_finsetSum' _ fun j _ ↦ (((hW j).hasLaw_eval t).hasGaussianLaw.memLp_two).const_mul _

/-- Exact two-point spatial covariance of the `N`-mode Fourier Brownian forcing. -/
theorem integral_spatialNoiseTrunc_mul [IsProbabilityMeasure P] (L : ℝ) (a : ℕ → ℝ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ k, IsPreBrownianReal (W k) P) {t : ℝ≥0}
    (hind : iIndepFun (fun k ω ↦ W k t ω) P) (N : ℕ) (x y : ℝ) :
    ∫ ω, spatialNoiseTrunc L a W N t x ω * spatialNoiseTrunc L a W N t y ω ∂P =
      (t : ℝ) * ((a 0) ^ 2 + ∑ k ∈ Finset.range N,
        (a (k + 1)) ^ 2 * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (x - y) / L)) := by
  have hcov := covariance_eq_sub (memLp_two_spatialNoiseTrunc L a hW N t x)
    (memLp_two_spatialNoiseTrunc L a hW N t y)
  change cov[spatialNoiseTrunc L a W N t x, spatialNoiseTrunc L a W N t y; P] =
    (∫ ω, spatialNoiseTrunc L a W N t x ω * spatialNoiseTrunc L a W N t y ω ∂P) -
      (∫ ω, spatialNoiseTrunc L a W N t x ω ∂P) *
        (∫ ω, spatialNoiseTrunc L a W N t y ω ∂P) at hcov
  rw [integral_spatialNoiseTrunc L a hW N t x, integral_spatialNoiseTrunc L a hW N t y,
    mul_zero, sub_zero] at hcov
  rw [← hcov, funext (spatialNoiseTrunc_eq_sum_range L a W N t x),
    funext (spatialNoiseTrunc_eq_sum_range L a W N t y), covariance_fun_sum_fun_sum'
      (fun j _ ↦ (((hW j).hasLaw_eval t).hasGaussianLaw.memLp_two).const_mul _)
      (fun j _ ↦ (((hW j).hasLaw_eval t).hasGaussianLaw.memLp_two).const_mul _)]
  have hdiag (i : ℕ) (hi : i ∈ Finset.range (2 * N + 1)) :
      (∑ j ∈ Finset.range (2 * N + 1), cov[fun ω ↦ spatialModeWeight L a x i * W i t ω,
        fun ω ↦ spatialModeWeight L a y j * W j t ω; P]) =
        (t : ℝ) * (spatialModeWeight L a x i * spatialModeWeight L a y i) := by
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [covariance_const_mul_left, covariance_const_mul_right, (hW i).covariance_eval t t,
        min_self]; ring
    · intro j _ hij
      rw [covariance_const_mul_left, covariance_const_mul_right,
        (hind.indepFun hij.symm).covariance_eq_zero
          ((hW i).hasLaw_eval t).hasGaussianLaw.memLp_two
          ((hW j).hasLaw_eval t).hasGaussianLaw.memLp_two, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hdiag, ← Finset.mul_sum, sum_spatialModeWeight_mul]

/-- Convergence of the truncated two-point covariance to `t * C(x - y)` as `N → ∞`. -/
theorem tendsto_integral_spatialNoiseTrunc_mul [IsProbabilityMeasure P] (L : ℝ) {a : ℕ → ℝ}
    (ha : Summable (fun n ↦ (a n) ^ 2)) {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k, IsPreBrownianReal (W k) P) {t : ℝ≥0}
    (hind : iIndepFun (fun k ω ↦ W k t ω) P) (x y : ℝ) :
    Tendsto (fun N ↦ ∫ ω, spatialNoiseTrunc L a W N t x ω * spatialNoiseTrunc L a W N t y ω ∂P)
      atTop (𝓝 ((t : ℝ) * spatialFourierCovariance L a (x - y))) := by
  simp_rw [integral_spatialNoiseTrunc_mul L a hW hind _ x y, spatialFourierCovariance_def]
  exact (tendsto_const_nhds.add
    (summable_spatialFourierCovariance_term L ha (x - y)).hasSum.tendsto_sum_nat).const_mul (t : ℝ)

/-! ### 3. Orthogonal Gaussian rotation and translation invariance in law -/

private lemma hasLaw_unit_linearComb {X Y : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 v) P)
    (hXY : IndepFun X Y P) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    HasLaw (fun ω ↦ c * X ω + s * Y ω) (gaussianReal 0 v) P := by
  have hcX : HasLaw (fun ω ↦ c * X ω) (gaussianReal 0 (.mk (c ^ 2) (sq_nonneg c) * v)) P := by
    simpa using gaussianReal_const_mul hX c
  have hsY : HasLaw (fun ω ↦ s * Y ω) (gaussianReal 0 (.mk (s ^ 2) (sq_nonneg s) * v)) P := by
    simpa using gaussianReal_const_mul hY s
  have hmap := gaussianReal_add_gaussianReal_of_indepFun
    (hXY.comp (by fun_prop) (by fun_prop)) hcX hsY
  have hvar : NNReal.mk (c ^ 2) (sq_nonneg c) * v + NNReal.mk (s ^ 2) (sq_nonneg s) * v = v := by
    ext; push_cast; rw [← add_mul, hcs, one_mul]
  rw [zero_add, hvar] at hmap
  exact ⟨by fun_prop, by simpa [Pi.add_def] using hmap⟩

/-- First rotated coordinate `cos φ * X - sin φ * Y` of an independent `𝒩(0, v)` pair. -/
theorem hasLaw_gaussianRotation_fst {X Y : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 v) P)
    (hXY : IndepFun X Y P) (φ : ℝ) :
    HasLaw (fun ω ↦ Real.cos φ * X ω - Real.sin φ * Y ω) (gaussianReal 0 v) P := by
  simpa [sub_eq_add_neg, neg_mul] using hasLaw_unit_linearComb hX hY hXY
    (c := Real.cos φ) (s := -Real.sin φ) (by simp [Real.cos_sq_add_sin_sq])

/-- Second rotated coordinate `sin φ * X + cos φ * Y` of an independent `𝒩(0, v)` pair. -/
theorem hasLaw_gaussianRotation_snd {X Y : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 v) P)
    (hXY : IndepFun X Y P) (φ : ℝ) :
    HasLaw (fun ω ↦ Real.sin φ * X ω + Real.cos φ * Y ω) (gaussianReal 0 v) P :=
  hasLaw_unit_linearComb hX hY hXY (Real.sin_sq_add_cos_sq φ)

/-- Planar orthogonal rotation preserves independence of an independent `𝒩(0, v)` pair `(X, Y)`. -/
theorem indepFun_gaussianRotation {X Y : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 v) P)
    (hXY : IndepFun X Y P) (φ : ℝ) :
    IndepFun (fun ω ↦ Real.cos φ * X ω - Real.sin φ * Y ω)
      (fun ω ↦ Real.sin φ * X ω + Real.cos φ * Y ω) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Lrot : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := ContinuousLinearMap.prod
    (Real.cos φ • .fst ℝ ℝ ℝ - Real.sin φ • .snd ℝ ℝ ℝ)
    (Real.sin φ • .fst ℝ ℝ ℝ + Real.cos φ • .snd ℝ ℝ ℝ)
  have hJoint : HasGaussianLaw (fun ω ↦
      (Real.cos φ * X ω - Real.sin φ * Y ω, Real.sin φ * X ω + Real.cos φ * Y ω)) P := by
    simpa [Lrot] using (hXY.hasGaussianLaw hX.hasGaussianLaw hY.hasGaussianLaw).map_fun Lrot
  refine hJoint.indepFun_of_covariance_eq_zero ?_
  have hX2 : MemLp X 2 P := hX.hasGaussianLaw.memLp_two
  have hY2 : MemLp Y 2 P := hY.hasGaussianLaw.memLp_two
  rw [show (fun ω ↦ Real.cos φ * X ω - Real.sin φ * Y ω) = Real.cos φ • X - Real.sin φ • Y by
      ext; simp [smul_eq_mul],
    show (fun ω ↦ Real.sin φ * X ω + Real.cos φ * Y ω) = Real.sin φ • X + Real.cos φ • Y by
      ext; simp [smul_eq_mul],
    covariance_sub_left (hX2.const_smul _) (hY2.const_smul _)
      ((hX2.const_smul _).add (hY2.const_smul _)),
    covariance_add_right (hX2.const_smul _) (hX2.const_smul _) (hY2.const_smul _),
    covariance_add_right (hY2.const_smul _) (hX2.const_smul _) (hY2.const_smul _)]
  simp only [covariance_smul_left, covariance_smul_right, covariance_self hX.aemeasurable,
    covariance_self hY.aemeasurable, hXY.covariance_eq_zero hX2 hY2,
    hXY.symm.covariance_eq_zero hY2 hX2, hX.variance_eq, hY.variance_eq, variance_id_gaussianReal]
  ring

/-- Joint product Gaussian law `(gaussianReal 0 v).prod (gaussianReal 0 v)` under 2D rotation. -/
theorem hasLaw_gaussianRotation_prod {X Y : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) (hY : HasLaw Y (gaussianReal 0 v) P)
    (hXY : IndepFun X Y P) (φ : ℝ) :
    HasLaw (fun ω ↦ (Real.cos φ * X ω - Real.sin φ * Y ω, Real.sin φ * X ω + Real.cos φ * Y ω))
      ((gaussianReal 0 v).prod (gaussianReal 0 v)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact (indepFun_gaussianRotation hX hY hXY φ).hasLaw_prod
    (hasLaw_gaussianRotation_fst hX hY hXY φ) (hasLaw_gaussianRotation_snd hX hY hXY φ)

/-- `spatialNoiseTrunc L a W N t x` has `x`-independent centered Gaussian law at every `x : ℝ`. -/
theorem hasLaw_spatialNoiseTrunc [IsProbabilityMeasure P] (L : ℝ) (a : ℕ → ℝ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ k, IsPreBrownianReal (W k) P) {t : ℝ≥0}
    (hind : iIndepFun (fun k ω ↦ W k t ω) P) (N : ℕ) (x : ℝ) :
    HasLaw (spatialNoiseTrunc L a W N t x)
      (gaussianReal 0 (t * NNReal.mk ((a 0) ^ 2 + ∑ k ∈ Finset.range N, (a (k + 1)) ^ 2)
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))) P := by
  rw [funext (spatialNoiseTrunc_eq_sum_range L a W N t x)]
  have hLawTerm (j : ℕ) (_ : j ∈ Finset.range (2 * N + 1)) :
      HasLaw (fun ω ↦ spatialModeWeight L a x j * W j t ω)
        (gaussianReal 0 (NNReal.mk ((spatialModeWeight L a x j) ^ 2) (sq_nonneg _) * t)) P := by
    simpa using gaussianReal_const_mul ((hW j).hasLaw_eval t) (spatialModeWeight L a x j)
  convert hasLaw_finsetSum_gaussianReal hLawTerm
    (iIndepFun_restrict_of_comp (spatialModeWeight L a x) (Finset.range (2 * N + 1)) hind) using 2
  · simp
  · ext; push_cast; rw [← Finset.sum_mul, mul_comm]
    congr 1; simpa [← sq] using (sum_spatialModeWeight_mul L a N x x).symm

/-- Spatial translation invariance in law of `spatialNoiseTrunc` for every shift `s : ℝ`. -/
theorem hasLaw_spatialNoiseTrunc_shift [IsProbabilityMeasure P] (L : ℝ) (a : ℕ → ℝ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ k, IsPreBrownianReal (W k) P) {t : ℝ≥0}
    (hind : iIndepFun (fun k ω ↦ W k t ω) P) (N : ℕ) (x s : ℝ) :
    HasLaw (spatialNoiseTrunc L a W N t (x + s))
      (gaussianReal 0 (t * NNReal.mk ((a 0) ^ 2 + ∑ k ∈ Finset.range N, (a (k + 1)) ^ 2)
        (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))) P :=
  hasLaw_spatialNoiseTrunc L a hW hind N (x + s)

/-- Shift invariance of the two-point spatial covariance of `spatialNoiseTrunc`. -/
theorem integral_spatialNoiseTrunc_shift_mul [IsProbabilityMeasure P] (L : ℝ) (a : ℕ → ℝ)
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ k, IsPreBrownianReal (W k) P) {t : ℝ≥0}
    (hind : iIndepFun (fun k ω ↦ W k t ω) P) (N : ℕ) (x y s : ℝ) :
    ∫ ω, spatialNoiseTrunc L a W N t (x + s) ω * spatialNoiseTrunc L a W N t (y + s) ω ∂P =
      ∫ ω, spatialNoiseTrunc L a W N t x ω * spatialNoiseTrunc L a W N t y ω ∂P := by
  rw [integral_spatialNoiseTrunc_mul L a hW hind N (x + s) (y + s),
    integral_spatialNoiseTrunc_mul L a hW hind N x y, add_sub_add_right_eq_sub]

end SpatialNoiseMoments

/-- For any single Fourier mode `n ≥ 1` on `[0, L)` (`L > 0`), equal sine and cosine squared
amplitudes `b ^ 2 = c ^ 2` are equivalent to translation invariance of the mode covariance kernel
`K(x, y) = b² sin(ω x) sin(ω y) + c² cos(ω x) cos(ω y)` (line 420 of `main.tex`). -/
theorem sin_cos_sq_eq_iff_shift_invariant_mode {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (b c : ℝ) :
    b ^ 2 = c ^ 2 ↔
      ∀ x y s : ℝ,
        b ^ 2 * Real.sin (2 * Real.pi * n * (x + s) / L) *
            Real.sin (2 * Real.pi * n * (y + s) / L) +
          c ^ 2 * Real.cos (2 * Real.pi * n * (x + s) / L) *
            Real.cos (2 * Real.pi * n * (y + s) / L) =
        b ^ 2 * Real.sin (2 * Real.pi * n * x / L) * Real.sin (2 * Real.pi * n * y / L) +
          c ^ 2 * Real.cos (2 * Real.pi * n * x / L) * Real.cos (2 * Real.pi * n * y / L) := by
  constructor
  · intro hbc x y s
    rw [hbc]
    have h1 (u v : ℝ) : c ^ 2 * Real.sin u * Real.sin v + c ^ 2 * Real.cos u * Real.cos v =
        c ^ 2 * Real.cos (u - v) := by rw [Real.cos_sub]; ring
    rw [h1, h1]; congr 2; ring
  · intro hinv
    have h := hinv 0 0 (L / (4 * (n : ℝ)))
    have harg : 2 * Real.pi * (n : ℝ) * (0 + L / (4 * (n : ℝ))) / L = Real.pi / 2 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hL0 : L ≠ 0 := hL.ne'
      field_simp; ring
    rw [harg] at h
    simpa [Real.sin_pi_div_two, Real.cos_pi_div_two] using h

/-! ### 4. Scalar noise and single-wavenumber specializations -/

/-- For scalar additive noise (`a 0 = 1`, `a n = 0` for `n > 0`), `C(z) = 1` identically. -/
theorem spatialFourierCovariance_of_scalarNoise (L : ℝ) {a : ℕ → ℝ}
    (ha0 : a 0 = 1) (han : ∀ n, 0 < n → a n = 0) (z : ℝ) :
    spatialFourierCovariance L a z = 1 := by
  rw [spatialFourierCovariance_def, ha0, one_pow]
  simp_rw [han _ (Nat.succ_pos _), zero_pow two_ne_zero, zero_mul, tsum_zero, add_zero]

/-- Scalar additive noise reduces `spatialNoiseTrunc` to `W 0 t ω`. -/
theorem spatialNoiseTrunc_of_scalarNoise {Ω : Type*} (L : ℝ) {a : ℕ → ℝ}
    (ha0 : a 0 = 1) (han : ∀ n, 0 < n → a n = 0) (W : ℕ → ℝ≥0 → Ω → ℝ)
    (N : ℕ) (t : ℝ≥0) (x : ℝ) (ω : Ω) : spatialNoiseTrunc L a W N t x ω = W 0 t ω := by
  rw [spatialNoiseTrunc_def, ha0, one_mul, Finset.sum_eq_zero, add_zero]
  intro k _; rw [han (k + 1) (Nat.succ_pos k)]; ring

/-- Unit `ℓ²` normalization `∑' n, (a n)^2 = 1` for single-wavenumber forcing at `n = 5`. -/
theorem tsum_sq_of_singleWavenumberFive {a : ℕ → ℝ}
    (ha5 : a 5 = 1) (han : ∀ n, n ≠ 5 → a n = 0) :
    Summable (fun n ↦ (a n) ^ 2) ∧ ∑' n : ℕ, (a n) ^ 2 = 1 := by
  have hsingle : ∀ n : ℕ, n ≠ 5 → (a n) ^ 2 = 0 := fun n hn ↦ by simp [han n hn]
  exact ⟨summable_of_ne_finset_zero (s := {5}) fun n hn ↦ hsingle n (by simpa using hn),
    by rw [tsum_eq_single 5 hsingle, ha5, one_pow]⟩

/-- For single-wavenumber forcing (`a 5 = 1`, `a n = 0` for `n ≠ 5`), `C(z) = cos(10 π z / L)`. -/
theorem spatialFourierCovariance_of_singleWavenumberFive (L : ℝ) {a : ℕ → ℝ}
    (ha5 : a 5 = 1) (han : ∀ n, n ≠ 5 → a n = 0) (z : ℝ) :
    spatialFourierCovariance L a z = Real.cos (10 * Real.pi * z / L) := by
  rw [spatialFourierCovariance_def, han 0 (by decide), zero_pow two_ne_zero, zero_add,
    tsum_eq_single 4]
  · norm_num [ha5]; ring_nf
  · intro n hn; simp [han (n + 1) (by omega)]

/-! ### 5. Normalized periodized Gaussian covariance -/

/-- Normalized `L`-periodized Gaussian covariance kernel `C_{ℓ, L}(x)`. -/
def periodizedGaussianCovariance (ℓ L x : ℝ) : ℝ :=
  (∑' n : ℤ, Real.exp (-ℓ * (x + (n : ℝ) * L) ^ 2)) /
    (∑' n : ℤ, Real.exp (-ℓ * ((n : ℝ) * L) ^ 2))

theorem periodizedGaussianCovariance_def (ℓ L x : ℝ) :
    periodizedGaussianCovariance ℓ L x =
      (∑' n : ℤ, Real.exp (-ℓ * (x + (n : ℝ) * L) ^ 2)) /
        (∑' n : ℤ, Real.exp (-ℓ * ((n : ℝ) * L) ^ 2)) := rfl

/-- Bridge from `∑'_{n : ℤ} exp(-ℓ (x + n L)^2)` to `Real.gaussianLatticeSum`. -/
theorem tsum_exp_neg_mul_add_int_mul_sq {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L) (x : ℝ) :
    (∑' n : ℤ, Real.exp (-ℓ * (x + (n : ℝ) * L) ^ 2)) =
      Real.gaussianLatticeSum (-x / L) (1 / (L * Real.sqrt (2 * ℓ))) := by
  rw [Real.gaussianLatticeSum_def]
  have hLne : L ≠ 0 := hL.ne'
  have hden : 2 * (1 / (L * Real.sqrt (2 * ℓ))) ^ 2 = 1 / (ℓ * L ^ 2) := by
    rw [one_div, inv_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * ℓ)]; field_simp
  refine tsum_congr fun n ↦ ?_
  congr 1; rw [hden]; field_simp; ring

/-- Ratio representation of `periodizedGaussianCovariance` via `Real.gaussianLatticeSum`. -/
theorem periodizedGaussianCovariance_eq_gaussianLatticeSum {ℓ L : ℝ}
    (hℓ : 0 < ℓ) (hL : 0 < L) (x : ℝ) :
    periodizedGaussianCovariance ℓ L x =
      Real.gaussianLatticeSum (-x / L) (1 / (L * Real.sqrt (2 * ℓ))) /
        Real.gaussianLatticeSum 0 (1 / (L * Real.sqrt (2 * ℓ))) := by
  rw [periodizedGaussianCovariance_def, tsum_exp_neg_mul_add_int_mul_sq hℓ hL x]
  have h0 := tsum_exp_neg_mul_add_int_mul_sq hℓ hL 0
  simp only [zero_add, neg_zero, zero_div] at h0; rw [h0]

/-- Unit normalization `C_{ℓ, L}(0) = 1` for `0 < ℓ` and `0 < L`. -/
theorem periodizedGaussianCovariance_zero {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L) :
    periodizedGaussianCovariance ℓ L 0 = 1 := by
  rw [periodizedGaussianCovariance_eq_gaussianLatticeSum hℓ hL 0, neg_zero, zero_div]
  exact div_self (Real.gaussianLatticeSum_pos 0 (by positivity)).ne'

/-- Evenness `C_{ℓ, L}(-x) = C_{ℓ, L}(x)` of the periodized Gaussian covariance kernel. -/
@[simp]
theorem periodizedGaussianCovariance_neg (ℓ L x : ℝ) :
    periodizedGaussianCovariance ℓ L (-x) = periodizedGaussianCovariance ℓ L x := by
  rw [periodizedGaussianCovariance_def, periodizedGaussianCovariance_def]
  congr 1; rw [← (Equiv.neg ℤ).tsum_eq]; refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]; congr 1; ring

/-- `L`-periodicity `C_{ℓ, L}(x + L) = C_{ℓ, L}(x)` of the periodized Gaussian covariance. -/
theorem periodizedGaussianCovariance_periodic (ℓ L : ℝ) :
    Function.Periodic (periodizedGaussianCovariance ℓ L) L := fun x ↦ by
  rw [periodizedGaussianCovariance_def, periodizedGaussianCovariance_def]
  congr 1; conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]; congr 1; ring

/-- Period shift identity `C_{ℓ, L}(x + L) = C_{ℓ, L}(x)`. -/
@[simp]
theorem periodizedGaussianCovariance_add_period (ℓ L x : ℝ) :
    periodizedGaussianCovariance ℓ L (x + L) = periodizedGaussianCovariance ℓ L x :=
  periodizedGaussianCovariance_periodic ℓ L x

/-- Strict positivity `0 < C_{ℓ, L}(x)` for `0 < ℓ` and `0 < L`. -/
theorem periodizedGaussianCovariance_pos {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L) (x : ℝ) :
    0 < periodizedGaussianCovariance ℓ L x := by
  rw [periodizedGaussianCovariance_eq_gaussianLatticeSum hℓ hL x]
  have hs : 1 / (L * Real.sqrt (2 * ℓ)) ≠ 0 := by positivity
  exact div_pos (Real.gaussianLatticeSum_pos (-x / L) hs) (Real.gaussianLatticeSum_pos 0 hs)

open scoped ContDiff in
/-- Smoothness `C^∞` of `x ↦ C_{ℓ, L}(x)` for `0 < ℓ` and `0 < L`. -/
theorem contDiff_periodizedGaussianCovariance {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L) :
    ContDiff ℝ ∞ (periodizedGaussianCovariance ℓ L) := by
  rw [funext (periodizedGaussianCovariance_eq_gaussianLatticeSum hℓ hL)]
  exact ((Real.contDiff_gaussianLatticeSum
    (1 / (L * Real.sqrt (2 * ℓ)))).comp (contDiff_id.neg.div_const L)).div_const _

/-- Descent of `periodizedGaussianCovariance ℓ L` to `AddCircle L`. -/
def circlePeriodizedGaussianCovariance (ℓ L : ℝ) : AddCircle L → ℝ :=
  (periodizedGaussianCovariance_periodic ℓ L).lift

theorem circlePeriodizedGaussianCovariance_def (ℓ L : ℝ) :
    circlePeriodizedGaussianCovariance ℓ L =
      (periodizedGaussianCovariance_periodic ℓ L).lift := rfl

@[simp, grind =]
theorem circlePeriodizedGaussianCovariance_coe (ℓ L x : ℝ) :
    circlePeriodizedGaussianCovariance ℓ L (x : AddCircle L) =
      periodizedGaussianCovariance ℓ L x := rfl

end Papers.arxiv_2508_09455
