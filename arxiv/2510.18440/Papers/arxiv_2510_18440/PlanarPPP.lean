module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bach Hung Luu, Samuel Harry Gardner, Sinh
   Cong Lam, Trong Minh Hoang, "Performance of Modified Fractional Frequency Reuse Algorithm in
   Random Ultra Dense Networks", arXiv:2510.18440 (v1), https://arxiv.org/abs/2510.18440.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import TauCeti.Probability.PointProcess.OccurrenceTime.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.OccurrenceTime

/-!
# Planar Poisson Point Process and Joint Nearest-Neighbor Distance Law

This module formalizes Section 2 (Equation 1, `\label{f}`) of `arXiv:2510.18440v1` (*Performance of
Modified Fractional Frequency Reuse Algorithm in Random Ultra Dense Networks* by Bach Hung Luu,
Samuel Harry Gardner, Sinh Cong Lam, and Trong Minh Hoang):

1. **Homogeneous 2D Poisson Point Process Base-Station Model**:
   - The Euclidean plane `Plane2D = EuclideanSpace ℝ (Fin 2)` hosting the base-station Poisson Point
     Process of density `\lambda > 0` (`TauCeti.Probability.IsPoissonRandomMeasure`).
   - Nearest and second-nearest base-station distances `nearestBSDist` and `secondNearestBSDist`
     from the typical user at the origin, defined via `MeasureTheory.Measure.occurrenceTime` of the
     radial pushforward `(N ω).map (fun x ↦ ‖x‖₊)`.
   - Exact closed-disk spherical contact distribution `1 - \exp(-\pi \lambda r^2)`
     (`toReal_sphericalContact_planar_ppp`).
2. **Joint Nearest-Neighbor Distance PDF and Probability Measure (`\label{f}`, Equation 1)**:
   - Marginal Rayleigh density `nearestDistPDF` (`2 \pi \lambda r_1 \exp(-\pi \lambda r_1^2)`), raw
     joint density `jointNearestDistRawPDF` (`(2 \pi \lambda)^2 r_1 r_2 \exp(-\pi \lambda r_2^2)`),
     ordered-domain joint density `jointNearestDistPDF` supported on `0 < r_1 < r_2`, and induced
     probability measure `jointNearestDistMeasure`.
   - Exact inner marginalization (`integral_jointNearestDistRawPDF_Ioi`), normalization to `1`
     (`iteratedIntegral_jointNearestDistRawPDF`, `isProbabilityMeasure_jointNearestDistMeasure`),
     and a.s. strict ordering `0 < r_1 < r_2` (`ae_lt_jointNearestDistMeasure`).
3. **Derivation of Equation (1) from the Planar Poisson Point Process**:
   - Full proof that for any homogeneous 2D Poisson Point Process `N` of intensity `rate • volume`
     (`0 < rate`), the pair `((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal)`
     has joint law `jointNearestDistMeasure (rate : ℝ)`
     (`hasLaw_nearestBSDist_secondNearestBSDist`), and satisfies
     `0 < nearestBSDist (N ω) < secondNearestBSDist (N ω) < ∞` almost surely
     (`ae_pos_lt_secondNearestBSDist_lt_top`).

## Main declarations

- `Papers.«arxiv-2510.18440».Plane2D`
- `Papers.«arxiv-2510.18440».nearestBSDist`, `Papers.«arxiv-2510.18440».secondNearestBSDist`
- `Papers.«arxiv-2510.18440».toReal_sphericalContact_planar_ppp`
- `Papers.«arxiv-2510.18440».nearestDistPDF`,
  `Papers.«arxiv-2510.18440».jointNearestDistRawPDF`,
  `Papers.«arxiv-2510.18440».jointNearestDistPDF`,
  `Papers.«arxiv-2510.18440».jointNearestDistMeasure`
- `Papers.«arxiv-2510.18440».integral_jointNearestDistRawPDF_Ioi`,
  `Papers.«arxiv-2510.18440».integral_nearestDistPDF_Ioi`,
  `Papers.«arxiv-2510.18440».iteratedIntegral_jointNearestDistRawPDF`,
  `Papers.«arxiv-2510.18440».isProbabilityMeasure_jointNearestDistMeasure`,
  `Papers.«arxiv-2510.18440».ae_lt_jointNearestDistMeasure`
- `Papers.«arxiv-2510.18440».hasLaw_nearestBSDist_secondNearestBSDist`,
  `Papers.«arxiv-2510.18440».ae_pos_lt_secondNearestBSDist_lt_top`

## Source correspondence

- `manuscript.tex`, Section 2, Equation (1) (`\label{f}`,
  lines 63–69). Note: line 67 prints `\exp(-\pi\lambda r^2)` with unbound symbol `r` in place of
  `r_2`; the proof of Proposition 2 (line 130) clarifies the ordered domain `0 < r_1 < r_2`, and
  the exact planar PPP joint density has exponent `-\pi \lambda r_2^2`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_18440

/-- The 2D Euclidean plane `\mathbb{R}^2` hosting the base-station Poisson Point Process. -/
abbrev Plane2D : Type := EuclideanSpace ℝ (Fin 2)

/-- Distance `r_1` from the typical user at the origin to its nearest base station in a point
process realization `μ` on `Plane2D`, defined as the first occurrence time (`n = 0`) of the radial
pushforward `μ.map (fun x ↦ ‖x‖₊)`. -/
def nearestBSDist (μ : Measure Plane2D) : ℝ≥0∞ :=
  (μ.map (fun x : Plane2D ↦ ‖x‖₊)).occurrenceTime 0

/-- Defining equation for `nearestBSDist`. -/
theorem nearestBSDist_def (μ : Measure Plane2D) :
    nearestBSDist μ = (μ.map (fun x : Plane2D ↦ ‖x‖₊)).occurrenceTime 0 := by
  rfl

/-- Distance `r_2` from the typical user at the origin to its second nearest base station in a
point process realization `μ` on `Plane2D`, defined as the second occurrence time (`n = 1`) of the
radial pushforward `μ.map (fun x ↦ ‖x‖₊)`. -/
def secondNearestBSDist (μ : Measure Plane2D) : ℝ≥0∞ :=
  (μ.map (fun x : Plane2D ↦ ‖x‖₊)).occurrenceTime 1

/-- Defining equation for `secondNearestBSDist`. -/
theorem secondNearestBSDist_def (μ : Measure Plane2D) :
    secondNearestBSDist μ = (μ.map (fun x : Plane2D ↦ ‖x‖₊)).occurrenceTime 1 := by
  rfl

/-- The nearest base-station distance never exceeds the second nearest base-station distance. -/
theorem nearestBSDist_le_secondNearestBSDist (μ : Measure Plane2D) :
    nearestBSDist μ ≤ secondNearestBSDist μ :=
  (μ.map (fun x : Plane2D ↦ ‖x‖₊)).monotone_occurrenceTime (Nat.zero_le 1)

private lemma volume_closedBall_plane2D (x : Plane2D) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have h1 : ((2 : ℕ) : ℝ) / 2 + 1 = (1 : ℕ) + 1 := by norm_num
  rw [h1, Real.Gamma_nat_eq_factorial 1, Nat.factorial_one, Nat.cast_one, div_one,
    Real.sq_sqrt Real.pi_nonneg, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]

private lemma volumeReal_closedBall_plane2D_unit :
    volume.real (Metric.closedBall (0 : Plane2D) 1) = Real.pi := by
  rw [measureReal_def, volume_closedBall_plane2D 0 zero_le_one, one_pow, mul_one,
    ENNReal.toReal_ofReal Real.pi_nonneg]

/-- **Planar Poisson Point Process nearest-base-station distance distribution.** For a homogeneous
Poisson random measure `N` of intensity `rate • volume` on `Plane2D` and any `0 ≤ r`, the spherical
contact probability `P {ω | N ω (closedBall 0 r) ≠ 0}` (the CDF of the distance `r_1` from the
typical user at the origin to its nearest base station) equals `1 - exp (-\pi * rate * r^2)`. -/
theorem toReal_sphericalContact_planar_ppp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    {r : ℝ} (hr : 0 ≤ r) :
    (P.sphericalContact N 0 r).toReal = 1 - Real.exp (-Real.pi * (rate : ℝ) * r ^ 2) := by
  rw [h.toReal_sphericalContact_smul_volume 0 hr, volumeReal_closedBall_plane2D_unit,
    finrank_euclideanSpace_fin]
  ring_nf

/-- Marginal probability density function `2 \pi \lambda r \exp(-\pi \lambda r^2)` of the distance
`r_1` from the typical user at the origin to the nearest base station in a 2D Poisson Point Process
of density `\lambda`. -/
def nearestDistPDF (lam r : ℝ) : ℝ :=
  2 * Real.pi * lam * r * Real.exp (-Real.pi * lam * r ^ 2)

/-- Defining equation for `nearestDistPDF`. -/
theorem nearestDistPDF_def (lam r : ℝ) :
    nearestDistPDF lam r = 2 * Real.pi * lam * r * Real.exp (-Real.pi * lam * r ^ 2) := by
  rfl

/-- Raw joint probability density expression `(2 \pi \lambda)^2 r_1 r_2 \exp(-\pi \lambda r_2^2)`
from Equation (1) (`\label{f}`) of `arXiv:2510.18440v1`. -/
def jointNearestDistRawPDF (lam r₁ r₂ : ℝ) : ℝ :=
  (2 * Real.pi * lam) ^ 2 * r₁ * r₂ * Real.exp (-Real.pi * lam * r₂ ^ 2)

/-- Defining equation for `jointNearestDistRawPDF`. -/
theorem jointNearestDistRawPDF_def (lam r₁ r₂ : ℝ) :
    jointNearestDistRawPDF lam r₁ r₂ =
      (2 * Real.pi * lam) ^ 2 * r₁ * r₂ * Real.exp (-Real.pi * lam * r₂ ^ 2) := by
  rfl

/-- Joint probability density function of the distances `(r_1, r_2)` from the typical user to its
nearest and second nearest base stations (Equation 1, `\label{f}`, together with the ordering
domain `0 < r_1 < r_2` noted in Proposition 2). -/
def jointNearestDistPDF (lam r₁ r₂ : ℝ) : ℝ :=
  if 0 < r₁ ∧ r₁ < r₂ then jointNearestDistRawPDF lam r₁ r₂ else 0

/-- Defining equation for `jointNearestDistPDF`. -/
theorem jointNearestDistPDF_def (lam r₁ r₂ : ℝ) :
    jointNearestDistPDF lam r₁ r₂ =
      if 0 < r₁ ∧ r₁ < r₂ then jointNearestDistRawPDF lam r₁ r₂ else 0 := by
  rfl

/-- On the ordered domain `0 < r₁ < r₂`, `jointNearestDistPDF` agrees with
`jointNearestDistRawPDF`. -/
@[simp]
theorem jointNearestDistPDF_of_lt {lam r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    jointNearestDistPDF lam r₁ r₂ = jointNearestDistRawPDF lam r₁ r₂ := by
  rw [jointNearestDistPDF_def, ite_eq_left ⟨hr₁, hr₁₂⟩]

/-- Outside the ordered domain `0 < r₁ < r₂`, `jointNearestDistPDF` vanishes. -/
theorem jointNearestDistPDF_of_not_lt {lam r₁ r₂ : ℝ} (h : ¬(0 < r₁ ∧ r₁ < r₂)) :
    jointNearestDistPDF lam r₁ r₂ = 0 := by
  rw [jointNearestDistPDF_def, ite_eq_right h]

/-- `jointNearestDistPDF` is everywhere nonnegative for any density `lam` and radii `r₁, r₂`. -/
theorem jointNearestDistPDF_nonneg (lam r₁ r₂ : ℝ) :
    0 ≤ jointNearestDistPDF lam r₁ r₂ := by
  rw [jointNearestDistPDF_def]
  split_ifs with h
  · rw [jointNearestDistRawPDF_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h.1.le) (h.1.trans h.2).le)
      (Real.exp_pos _).le
  · exact le_rfl

/-- For `0 < lam` and `0 < r₁ < r₂`, `jointNearestDistPDF lam r₁ r₂` is strictly positive. -/
theorem jointNearestDistPDF_pos {lam r₁ r₂ : ℝ} (hlam : 0 < lam) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    0 < jointNearestDistPDF lam r₁ r₂ := by
  rw [jointNearestDistPDF_of_lt hr₁ hr₁₂, jointNearestDistRawPDF_def]
  have h2pi : 0 < 2 * Real.pi * lam := by positivity
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos h2pi) hr₁) (hr₁.trans hr₁₂)) (Real.exp_pos _)

private lemma integrableOn_two_mul_exp_neg_sq_Ioi {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun r : ℝ ↦ 2 * c * r * Real.exp (-c * r ^ 2)) (Ioi a) := by
  have hdom : IntegrableOn (fun r : ℝ ↦ 4 * Real.exp c * Real.exp (-(c / 2) * r)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) a).const_mul (4 * Real.exp c)
  refine hdom.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
  have hr_pos : 0 ≤ r := ha.trans (mem_Ioi.mp hr).le
  have h1 : 2 * c * r ≤ 4 * Real.exp ((c / 2) * r) := by
    have hexp := Real.add_one_le_exp ((c / 2) * r)
    linarith
  have h2 : -c * r ^ 2 ≤ -c * r + c := by
    have hsq : 0 ≤ (r - 1) ^ 2 := sq_nonneg (r - 1)
    have hr2 : r - 1 ≤ r ^ 2 := by nlinarith
    nlinarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc 2 * c * r * Real.exp (-c * r ^ 2)
      ≤ (4 * Real.exp ((c / 2) * r)) * Real.exp (-c * r + c) :=
        mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
    _ = 4 * Real.exp c * Real.exp (-(c / 2) * r) := by
        rw [mul_assoc, ← Real.exp_add, mul_comm (4 : ℝ), mul_assoc, ← Real.exp_add]
        ring_nf

private lemma integral_two_mul_exp_neg_sq_Ioi {c : ℝ} (hc : 0 < c) {a : ℝ} (ha : 0 ≤ a) :
    ∫ r : ℝ in Ioi a, 2 * c * r * Real.exp (-c * r ^ 2) = Real.exp (-c * a ^ 2) := by
  let F : ℝ → ℝ := fun r ↦ -Real.exp (-c * r ^ 2)
  have hderiv : ∀ r ∈ Ici a, HasDerivAt F (2 * c * r * Real.exp (-c * r ^ 2)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -c * s ^ 2) (-c * (2 * r)) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul (-c))
    convert h1.exp.neg using 1
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ c * r ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop hc ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).mono_left le_rfl)
    have hexp : Tendsto (fun r : ℝ ↦ Real.exp (-c * r ^ 2)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)
      exact h1.congr fun r ↦ by simp [Function.comp, neg_mul]
    simpa [F] using hexp.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_two_mul_exp_neg_sq_Ioi hc ha)
    htend, zero_sub]
  simp [F]

private lemma integral_two_mul_exp_neg_sq_Ioc {c a b : ℝ} (hab : a ≤ b) :
    ∫ r : ℝ in Ioc a b, 2 * c * r * Real.exp (-c * r ^ 2) =
      Real.exp (-c * a ^ 2) - Real.exp (-c * b ^ 2) := by
  rw [← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun r ↦ -Real.exp (-c * r ^ 2)
  have hderiv : ∀ r ∈ uIcc a b, HasDerivAt F (2 * c * r * Real.exp (-c * r ^ 2)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -c * s ^ 2) (-c * (2 * r)) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul (-c))
    convert h1.exp.neg using 1
    ring
  have hint : IntervalIntegrable (fun r : ℝ ↦ 2 * c * r * Real.exp (-c * r ^ 2)) volume a b :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * c * r * Real.exp (-c * r ^ 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]
  ring

/-- For `0 < lam` and `0 ≤ r₁`, the inner slice `r₂ ↦ jointNearestDistRawPDF lam r₁ r₂` is
integrable on `(r₁, \infty)`. -/
theorem integrableOn_jointNearestDistRawPDF_Ioi {lam r₁ : ℝ} (hlam : 0 < lam) (hr₁ : 0 ≤ r₁) :
    IntegrableOn (fun r₂ ↦ jointNearestDistRawPDF lam r₁ r₂) (Ioi r₁) := by
  have hc : 0 < Real.pi * lam := mul_pos Real.pi_pos hlam
  have hrew : (fun r₂ ↦ jointNearestDistRawPDF lam r₁ r₂) =
      fun r₂ ↦ (2 * Real.pi * lam * r₁) * (2 * (Real.pi * lam) * r₂ *
        Real.exp (-(Real.pi * lam) * r₂ ^ 2)) := by
    ext r₂; simp only [jointNearestDistRawPDF_def]; ring_nf
  rw [hrew]
  exact (integrableOn_two_mul_exp_neg_sq_Ioi hc hr₁).const_mul (2 * Real.pi * lam * r₁)

/-- Integrating the joint nearest-distance density `jointNearestDistRawPDF lam r₁ r₂` over
`r₂ \in (r₁, \infty)` recovers the Rayleigh marginal density `nearestDistPDF lam r₁`. -/
theorem integral_jointNearestDistRawPDF_Ioi {lam r₁ : ℝ} (hlam : 0 < lam) (hr₁ : 0 ≤ r₁) :
    ∫ r₂ in Ioi r₁, jointNearestDistRawPDF lam r₁ r₂ = nearestDistPDF lam r₁ := by
  have hc : 0 < Real.pi * lam := mul_pos Real.pi_pos hlam
  have hrew : (fun r₂ ↦ jointNearestDistRawPDF lam r₁ r₂) =
      fun r₂ ↦ (2 * Real.pi * lam * r₁) * (2 * (Real.pi * lam) * r₂ *
        Real.exp (-(Real.pi * lam) * r₂ ^ 2)) := by
    ext r₂; simp only [jointNearestDistRawPDF_def]; ring_nf
  rw [hrew, integral_const_mul, integral_two_mul_exp_neg_sq_Ioi hc hr₁, nearestDistPDF_def]
  ring_nf

/-- For `0 < lam`, the Rayleigh marginal density `nearestDistPDF lam` is integrable on
`(0, \infty)`. -/
theorem integrableOn_nearestDistPDF_Ioi {lam : ℝ} (hlam : 0 < lam) :
    IntegrableOn (nearestDistPDF lam) (Ioi 0) := by
  have hc : 0 < Real.pi * lam := mul_pos Real.pi_pos hlam
  have hrew : nearestDistPDF lam =
      fun r ↦ 2 * (Real.pi * lam) * r * Real.exp (-(Real.pi * lam) * r ^ 2) := by
    ext r; simp only [nearestDistPDF_def]; ring_nf
  rw [hrew]
  exact integrableOn_two_mul_exp_neg_sq_Ioi hc le_rfl

/-- The Rayleigh marginal density `nearestDistPDF lam` integrates to `1` over `(0, \infty)`. -/
theorem integral_nearestDistPDF_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫ r₁ in Ioi (0 : ℝ), nearestDistPDF lam r₁ = 1 := by
  have hc : 0 < Real.pi * lam := mul_pos Real.pi_pos hlam
  have hrew : nearestDistPDF lam =
      fun r ↦ 2 * (Real.pi * lam) * r * Real.exp (-(Real.pi * lam) * r ^ 2) := by
    ext r; simp only [nearestDistPDF_def]; ring_nf
  rw [hrew, integral_two_mul_exp_neg_sq_Ioi hc le_rfl]
  simp

/-- **Normalization of the joint nearest-distance PDF (Equation 1, `\label{f}`).** For `0 < lam`,
the iterated integral of `jointNearestDistRawPDF lam r₁ r₂` over `0 < r₁ < r₂ < \infty` equals `1`.
-/
theorem iteratedIntegral_jointNearestDistRawPDF {lam : ℝ} (hlam : 0 < lam) :
    ∫ r₁ in Ioi (0 : ℝ), ∫ r₂ in Ioi r₁, jointNearestDistRawPDF lam r₁ r₂ = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun r₁ hr₁ ↦
    integral_jointNearestDistRawPDF_Ioi hlam (mem_Ioi.mp hr₁).le]
  exact integral_nearestDistPDF_Ioi hlam

/-- The joint nearest-neighbor distance PDF is measurable on `ℝ × ℝ`. -/
theorem measurable_jointNearestDistPDF (lam : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ jointNearestDistPDF lam p.1 p.2) := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hraw : Measurable (fun p : ℝ × ℝ ↦ jointNearestDistRawPDF lam p.1 p.2) := by
    simp_rw [jointNearestDistRawPDF_def]
    fun_prop
  exact Measurable.ite hset hraw measurable_const

private lemma lintegral_jointNearestDistPDF_snd {lam r₁ : ℝ} (hlam : 0 < lam) :
    ∫⁻ r₂ : ℝ, ENNReal.ofReal (jointNearestDistPDF lam r₁ r₂) =
      ENNReal.ofReal (if 0 < r₁ then nearestDistPDF lam r₁ else 0) := by
  by_cases hr₁ : 0 < r₁
  · have hrew : (fun r₂ : ℝ ↦ ENNReal.ofReal (jointNearestDistPDF lam r₁ r₂)) =
        (Ioi r₁).indicator (fun r₂ ↦ ENNReal.ofReal (jointNearestDistRawPDF lam r₁ r₂)) := by
      ext r₂
      by_cases hr₁₂ : r₁ < r₂
      · simp [jointNearestDistPDF_of_lt hr₁ hr₁₂, hr₁₂]
      · simp [jointNearestDistPDF_of_not_lt (not_and_of_not_right _ hr₁₂), hr₁₂]
    rw [hrew, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_jointNearestDistRawPDF_Ioi hlam hr₁.le)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r₂ hr₂ ↦ by
          simp only [Pi.zero_apply, jointNearestDistRawPDF_def]
          have : 0 < r₂ := hr₁.trans (mem_Ioi.mp hr₂)
          positivity),
      integral_jointNearestDistRawPDF_Ioi hlam hr₁.le, ite_eq_left hr₁]
  · have hzero : (fun r₂ : ℝ ↦ ENNReal.ofReal (jointNearestDistPDF lam r₁ r₂)) = fun _ ↦ 0 := by
      ext r₂
      simp [jointNearestDistPDF_of_not_lt (not_and_of_not_left _ hr₁)]
    simp [hzero, hr₁]

/-- The Lebesgue integral of `ENNReal.ofReal ∘ jointNearestDistPDF lam` over `ℝ × ℝ` equals `1`
for `0 < lam`. -/
theorem lintegral_jointNearestDistPDF_eq_one {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (jointNearestDistPDF lam p.1 p.2) = 1 := by
  rw [Measure.volume_eq_prod,
    MeasureTheory.lintegral_prod _ (measurable_jointNearestDistPDF lam).ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_jointNearestDistPDF_snd hlam]
  have hrew : (fun r₁ : ℝ ↦ ENNReal.ofReal (if 0 < r₁ then nearestDistPDF lam r₁ else 0)) =
      (Ioi (0 : ℝ)).indicator (fun r₁ ↦ ENNReal.ofReal (nearestDistPDF lam r₁)) := by
    ext r₁
    by_cases hr₁ : 0 < r₁ <;> simp [hr₁]
  rw [hrew, lintegral_indicator measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_nearestDistPDF_Ioi hlam)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r₁ hr₁ ↦ by
        simp only [Pi.zero_apply, nearestDistPDF_def]
        have : 0 < r₁ := mem_Ioi.mp hr₁
        positivity),
    integral_nearestDistPDF_Ioi hlam, ENNReal.ofReal_one]

/-- The joint probability measure on `\mathbb{R} \times \mathbb{R}` of the nearest and second
nearest base-station distances `(r_1, r_2)` with Lebesgue density `jointNearestDistPDF lam`. -/
def jointNearestDistMeasure (lam : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointNearestDistPDF lam p.1 p.2))

/-- Defining equation for `jointNearestDistMeasure`. -/
theorem jointNearestDistMeasure_def (lam : ℝ) :
    jointNearestDistMeasure lam =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointNearestDistPDF lam p.1 p.2)) := by
  rfl

/-- For `0 < lam`, `jointNearestDistMeasure lam` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_jointNearestDistMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (jointNearestDistMeasure lam) := by
  constructor
  rw [jointNearestDistMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_jointNearestDistPDF_eq_one hlam]

/-- Under `jointNearestDistMeasure lam`, the distances `(r_1, r_2)` almost surely satisfy
`0 < r_1 < r_2`. -/
theorem ae_lt_jointNearestDistMeasure (lam : ℝ) :
    ∀ᵐ p ∂jointNearestDistMeasure lam, 0 < p.1 ∧ p.1 < p.2 := by
  have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  rw [ae_iff, jointNearestDistMeasure_def]
  change (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (jointNearestDistPDF lam p.1 p.2)))
    {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}ᶜ = 0
  rw [withDensity_apply _ hset.compl]
  refine (lintegral_eq_zero_iff (measurable_jointNearestDistPDF lam).ennreal_ofReal).mpr ?_
  filter_upwards [ae_restrict_mem hset.compl] with p hp
  simp [jointNearestDistPDF_of_not_lt hp]

/-! ### Derivation of Equation (1) from a Planar Homogeneous Poisson Point Process -/

private lemma integral_Ioc_jointNearestDist_strip {lam a b : ℝ} (ha : 0 < a) :
    ∫ r₁ in Ioc (0 : ℝ) a, 2 * (Real.pi * lam) * r₁ *
      (Real.exp (-(Real.pi * lam) * r₁ ^ 2) - Real.exp (-(Real.pi * lam) * b ^ 2)) =
      1 - Real.exp (-Real.pi * lam * a ^ 2) -
        Real.pi * lam * a ^ 2 * Real.exp (-Real.pi * lam * b ^ 2) := by
  have hsplit : (fun r₁ : ℝ ↦ 2 * (Real.pi * lam) * r₁ *
        (Real.exp (-(Real.pi * lam) * r₁ ^ 2) - Real.exp (-(Real.pi * lam) * b ^ 2))) =
      fun r₁ ↦ 2 * (Real.pi * lam) * r₁ * Real.exp (-(Real.pi * lam) * r₁ ^ 2) -
        (Real.pi * lam * Real.exp (-(Real.pi * lam) * b ^ 2)) * (2 * r₁) := by
    ext r₁; ring
  rw [hsplit, integral_sub
    ((by fun_prop : Continuous fun r₁ : ℝ ↦
      2 * (Real.pi * lam) * r₁ * Real.exp (-(Real.pi * lam) * r₁ ^ 2)).integrableOn_Ioc)
    ((by fun_prop : Continuous fun r₁ : ℝ ↦
      (Real.pi * lam * Real.exp (-(Real.pi * lam) * b ^ 2)) * (2 * r₁)).integrableOn_Ioc),
    integral_two_mul_exp_neg_sq_Ioc ha.le, integral_const_mul]
  have hlin : ∫ r₁ in Ioc (0 : ℝ) a, 2 * r₁ = a ^ 2 := by
    rw [← intervalIntegral.integral_of_le ha.le]
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) a, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := fun r _ ↦ by
      simpa using hasDerivAt_pow 2 r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun r : ℝ ↦ 2 * r).intervalIntegrable 0 a)]
    ring
  rw [hlin]
  simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, Real.exp_zero]
  ring_nf

private lemma jointNearestDistMeasure_Iic_prod_Iic {lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    (jointNearestDistMeasure lam).real (Iic a ×ˢ Iic b) =
      if a ≤ 0 ∨ b ≤ 0 then 0
      else if a ≤ b then
        1 - Real.exp (-Real.pi * lam * a ^ 2) -
          Real.pi * lam * a ^ 2 * Real.exp (-Real.pi * lam * b ^ 2)
      else
        1 - Real.exp (-Real.pi * lam * b ^ 2) -
          Real.pi * lam * b ^ 2 * Real.exp (-Real.pi * lam * b ^ 2) := by
  let _ : IsProbabilityMeasure (jointNearestDistMeasure lam) :=
    isProbabilityMeasure_jointNearestDistMeasure hlam
  have hpdf_int : Integrable (fun p : ℝ × ℝ ↦ jointNearestDistPDF lam p.1 p.2) volume := by
    refine ⟨(measurable_jointNearestDistPDF lam).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (ae_of_all _ fun p : ℝ × ℝ ↦ jointNearestDistPDF_nonneg lam p.1 p.2)).mpr ?_⟩
    rw [lintegral_jointNearestDistPDF_eq_one hlam]
    exact ENNReal.one_lt_top
  have hreal_eq : (jointNearestDistMeasure lam).real (Iic a ×ˢ Iic b) =
      ∫ r₁ in Iic a, ∫ r₂ in Iic b, jointNearestDistPDF lam r₁ r₂ := by
    rw [measureReal_def, jointNearestDistMeasure_def,
      withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic),
      ← ofReal_integral_eq_lintegral_ofReal hpdf_int.integrableOn
        (ae_of_all _ fun p ↦ jointNearestDistPDF_nonneg lam p.1 p.2),
      ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_Iic.prod measurableSet_Iic)
        fun p _ ↦ jointNearestDistPDF_nonneg lam p.1 p.2),
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod _ (by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hpdf_int.integrableOn)]
  rw [hreal_eq]
  split_ifs with hneg hab
  · refine setIntegral_eq_zero_of_forall_eq_zero fun r₁ hr₁ ↦
      setIntegral_eq_zero_of_forall_eq_zero fun r₂ hr₂ ↦
        jointNearestDistPDF_of_not_lt fun ⟨h1, h12⟩ ↦ ?_
    rcases hneg with ha | hb
    · linarith [mem_Iic.mp hr₁]
    · linarith [mem_Iic.mp hr₂]
  · push Not at hneg
    rcases hneg with ⟨ha, hb⟩
    have hinner : ∀ r₁ ∈ Iic a,
        (∫ r₂ in Iic b, jointNearestDistPDF lam r₁ r₂) =
          (Ioc (0 : ℝ) a).indicator
            (fun r₁ ↦ 2 * (Real.pi * lam) * r₁ *
              (Real.exp (-(Real.pi * lam) * r₁ ^ 2) - Real.exp (-(Real.pi * lam) * b ^ 2)))
            r₁ := by
      intro r₁ hr₁
      have hr₁_le_a : r₁ ≤ a := mem_Iic.mp hr₁
      by_cases hr₁_pos : 0 < r₁
      · have hr₁_le_b : r₁ ≤ b := hr₁_le_a.trans hab
        have hrew : ∀ r₂ ∈ Iic b,
            jointNearestDistPDF lam r₁ r₂ =
              (Ioc r₁ b).indicator (fun r₂ ↦ jointNearestDistRawPDF lam r₁ r₂) r₂ := by
          intro r₂ hr₂
          have hr₂_le_b : r₂ ≤ b := mem_Iic.mp hr₂
          by_cases hr₁₂ : r₁ < r₂
          · rw [jointNearestDistPDF_of_lt hr₁_pos hr₁₂,
              indicator_of_mem (mem_Ioc.mpr ⟨hr₁₂, hr₂_le_b⟩)]
          · rw [jointNearestDistPDF_of_not_lt (not_and_of_not_right _ hr₁₂),
              indicator_of_notMem (fun h ↦ hr₁₂ (mem_Ioc.mp h).1)]
        have hinter : Iic b ∩ Ioc r₁ b = Ioc r₁ b := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
        rw [setIntegral_congr_fun measurableSet_Iic hrew,
          setIntegral_indicator measurableSet_Ioc, hinter,
          indicator_of_mem (mem_Ioc.mpr ⟨hr₁_pos, hr₁_le_a⟩)]
        have hfac : (fun r₂ ↦ jointNearestDistRawPDF lam r₁ r₂) =
            fun r₂ ↦ (2 * (Real.pi * lam) * r₁) * (2 * (Real.pi * lam) * r₂ *
              Real.exp (-(Real.pi * lam) * r₂ ^ 2)) := by
          ext r₂; simp only [jointNearestDistRawPDF_def]; ring_nf
        rw [hfac, integral_const_mul, integral_two_mul_exp_neg_sq_Ioc hr₁_le_b]
      · rw [indicator_of_notMem (fun h ↦ hr₁_pos (mem_Ioc.mp h).1)]
        exact setIntegral_eq_zero_of_forall_eq_zero fun r₂ _ ↦
          jointNearestDistPDF_of_not_lt (not_and_of_not_left _ hr₁_pos)
    have hinter_a : Iic a ∩ Ioc (0 : ℝ) a = Ioc (0 : ℝ) a := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
    rw [setIntegral_congr_fun measurableSet_Iic hinner,
      setIntegral_indicator measurableSet_Ioc, hinter_a]
    exact integral_Ioc_jointNearestDist_strip ha
  · push Not at hneg hab
    rcases hneg with ⟨ha, hb⟩
    have hinner : ∀ r₁ ∈ Iic a,
        (∫ r₂ in Iic b, jointNearestDistPDF lam r₁ r₂) =
          (Ioc (0 : ℝ) b).indicator
            (fun r₁ ↦ 2 * (Real.pi * lam) * r₁ *
              (Real.exp (-(Real.pi * lam) * r₁ ^ 2) - Real.exp (-(Real.pi * lam) * b ^ 2)))
            r₁ := by
      intro r₁ _
      by_cases hr₁_mem : 0 < r₁ ∧ r₁ < b
      · have hrew : ∀ r₂ ∈ Iic b,
            jointNearestDistPDF lam r₁ r₂ =
              (Ioc r₁ b).indicator (fun r₂ ↦ jointNearestDistRawPDF lam r₁ r₂) r₂ := by
          intro r₂ hr₂
          have hr₂_le_b : r₂ ≤ b := mem_Iic.mp hr₂
          by_cases hr₁₂ : r₁ < r₂
          · rw [jointNearestDistPDF_of_lt hr₁_mem.1 hr₁₂,
              indicator_of_mem (mem_Ioc.mpr ⟨hr₁₂, hr₂_le_b⟩)]
          · rw [jointNearestDistPDF_of_not_lt (not_and_of_not_right _ hr₁₂),
              indicator_of_notMem (fun h ↦ hr₁₂ (mem_Ioc.mp h).1)]
        have hinter : Iic b ∩ Ioc r₁ b = Ioc r₁ b := by
          ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
        rw [setIntegral_congr_fun measurableSet_Iic hrew,
          setIntegral_indicator measurableSet_Ioc, hinter,
          indicator_of_mem (mem_Ioc.mpr ⟨hr₁_mem.1, hr₁_mem.2.le⟩)]
        have hfac : (fun r₂ ↦ jointNearestDistRawPDF lam r₁ r₂) =
            fun r₂ ↦ (2 * (Real.pi * lam) * r₁) * (2 * (Real.pi * lam) * r₂ *
              Real.exp (-(Real.pi * lam) * r₂ ^ 2)) := by
          ext r₂; simp only [jointNearestDistRawPDF_def]; ring_nf
        rw [hfac, integral_const_mul, integral_two_mul_exp_neg_sq_Ioc hr₁_mem.2.le]
      · by_cases hrb : r₁ = b
        · subst hrb
          rw [indicator_of_mem (mem_Ioc.mpr ⟨hb, le_rfl⟩), sub_self, mul_zero]
          exact setIntegral_eq_zero_of_forall_eq_zero fun r₂ hr₂ ↦
            jointNearestDistPDF_of_not_lt fun h ↦ by linarith [mem_Iic.mp hr₂, h.2]
        · have hnot : r₁ ∉ Ioc (0 : ℝ) b := fun h ↦
            hr₁_mem ⟨(mem_Ioc.mp h).1, lt_of_le_of_ne (mem_Ioc.mp h).2 hrb⟩
          rw [indicator_of_notMem hnot]
          exact setIntegral_eq_zero_of_forall_eq_zero fun r₂ hr₂ ↦
            jointNearestDistPDF_of_not_lt fun ⟨h1, h12⟩ ↦
              hnot (mem_Ioc.mpr ⟨h1, h12.le.trans (mem_Iic.mp hr₂)⟩)
    have hinter_b : Iic a ∩ Ioc (0 : ℝ) b = Ioc (0 : ℝ) b := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans hab.le, h⟩⟩
    rw [setIntegral_congr_fun measurableSet_Iic hinner,
      setIntegral_indicator measurableSet_Ioc, hinter_b]
    exact integral_Ioc_jointNearestDist_strip hb

private lemma measure_ext_of_Iic_prod {μ ν : Measure (ℝ × ℝ)}
    [IsFiniteMeasure μ]
    (h : ∀ a b : ℝ, μ (Iic a ×ˢ Iic b) = ν (Iic a ×ˢ Iic b)) : μ = ν := by
  let C : Set (Set (ℝ × ℝ)) := Set.image2 (· ×ˢ ·) (Set.range Iic) (Set.range Iic)
  have hpi : IsPiSystem C := by
    rintro _ ⟨_, ⟨a₁, rfl⟩, _, ⟨b₁, rfl⟩, rfl⟩ _ ⟨_, ⟨a₂, rfl⟩, _, ⟨b₂, rfl⟩, rfl⟩ _
    refine ⟨Iic (min a₁ a₂), ⟨min a₁ a₂, rfl⟩, Iic (min b₁ b₂), ⟨min b₁ b₂, rfl⟩, ?_⟩
    ext ⟨x, y⟩
    simp [le_min_iff, and_assoc]
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) = MeasurableSpace.generateFrom C := by
    have hR : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (Set.range Iic) :=
      (BorelSpace.measurable_eq (α := ℝ)).trans (borel_eq_generateFrom_Iic ℝ)
    have hspan : IsCountablySpanning (Set.range (Iic : ℝ → Set ℝ)) :=
      ⟨fun n : ℕ ↦ Iic (n : ℝ), fun n ↦ ⟨n, rfl⟩, by
        ext x; simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
        exact exists_nat_ge x⟩
    change MeasurableSpace.prod inferInstance inferInstance = MeasurableSpace.generateFrom C
    rw [hR]
    exact generateFrom_prod_eq hspan hspan
  refine Measure.ext_of_generateFrom_of_iUnion C (fun n : ℕ ↦ Iic (n : ℝ) ×ˢ Iic (n : ℝ)) hgen hpi
    (by
      ext ⟨x, y⟩
      simp only [mem_iUnion, mem_prod, mem_Iic, mem_univ, iff_true]
      obtain ⟨m, hm⟩ := exists_nat_ge (max x y)
      exact ⟨m, (le_max_left x y).trans hm, (le_max_right x y).trans hm⟩)
    (fun n ↦ ⟨Iic (n : ℝ), ⟨n, rfl⟩, Iic (n : ℝ), ⟨n, rfl⟩, rfl⟩)
    (fun n ↦ measure_ne_top μ _)
    (fun s hs ↦ by
      rcases hs with ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact h a b)

private def areaProjPlane2D (x : Plane2D) : ℝ≥0 :=
  Real.toNNReal (Real.pi * ‖x‖ ^ 2)

private lemma measurable_areaProjPlane2D : Measurable areaProjPlane2D :=
  (continuous_real_toNNReal.comp (continuous_const.mul (continuous_norm.pow 2))).measurable

private lemma preimage_areaProjPlane2D_Iic (t : ℝ≥0) :
    areaProjPlane2D ⁻¹' Iic t =
      Metric.closedBall (0 : Plane2D) (Real.sqrt ((t : ℝ) / Real.pi)) := by
  ext x
  simp only [areaProjPlane2D, mem_preimage, mem_Iic, Metric.mem_closedBall, dist_zero_right,
    Real.toNNReal_le_iff_le_coe]
  rw [Real.le_sqrt (norm_nonneg x) (div_nonneg t.coe_nonneg Real.pi_pos.le),
    le_div_iff₀' Real.pi_pos]

private lemma map_areaProjPlane2D_volume :
    (volume : Measure Plane2D).map areaProjPlane2D = TauCeti.nnvolume := by
  refine Measure.ext_of_Iic' _ _ (fun t ↦ ?_) (fun t ↦ ?_)
  · rw [Measure.map_apply measurable_areaProjPlane2D measurableSet_Iic,
      preimage_areaProjPlane2D_Iic, volume_closedBall_plane2D 0 (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg t.coe_nonneg Real.pi_pos.le), mul_div_cancel₀ _ Real.pi_pos.ne',
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.coe_ne_top
  · rw [Measure.map_apply measurable_areaProjPlane2D measurableSet_Iic,
      preimage_areaProjPlane2D_Iic, volume_closedBall_plane2D 0 (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg t.coe_nonneg Real.pi_pos.le), mul_div_cancel₀ _ Real.pi_pos.ne',
      ENNReal.ofReal_coe_nnreal, TauCeti.nnvolume_Iic]

private lemma poissonMeasure_real_singleton_one (u : ℝ≥0) :
    (poissonMeasure u).real {1} = (u : ℝ) * Real.exp (-(u : ℝ)) := by
  rw [poissonMeasure_real_singleton]
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, div_one]
  ring

private lemma poissonMeasure_real_Ici_one (u : ℝ≥0) :
    (poissonMeasure u).real (Ici (1 : ℕ)) = 1 - Real.exp (-(u : ℝ)) := by
  have hcompl : (Ici (1 : ℕ) : Set ℕ) = ({0} : Set ℕ)ᶜ := by
    ext n; simp [Nat.one_le_iff_ne_zero]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0),
    TauCeti.Probability.poissonMeasure_real_singleton_zero]

private lemma poissonMeasure_real_Ici_two (u : ℝ≥0) :
    (poissonMeasure u).real (Ici (2 : ℕ)) =
      1 - Real.exp (-(u : ℝ)) - (u : ℝ) * Real.exp (-(u : ℝ)) := by
  have hcompl : (Ici (2 : ℕ) : Set ℕ) = ({0, 1} : Set ℕ)ᶜ := by
    ext n; simp only [mem_Ici, mem_compl_iff, mem_insert_iff, mem_singleton_iff]; omega
  rw [hcompl, probReal_compl_eq_one_sub (by measurability),
    show ({0, 1} : Set ℕ) = ({0} : Set ℕ) ∪ {1} by ext n; simp [or_comm],
    measureReal_union (disjoint_singleton.mpr (by norm_num)) (measurableSet_singleton 1),
    TauCeti.Probability.poissonMeasure_real_singleton_zero, poissonMeasure_real_singleton_one]
  ring

/-- **Derivation of Equation (1) (`\label{f}`) from a Planar Homogeneous Poisson Point Process.**
For any homogeneous 2D Poisson Point Process `N` of intensity `rate • volume` (`0 < rate`) on
`Plane2D`, the pair of distances
`((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal)` from the typical user at the
origin to its nearest and second nearest base stations has joint law
`jointNearestDistMeasure (rate : ℝ)` (density `(2 \pi \lambda)^2 r_1 r_2 \exp(-\pi \lambda r_2^2)`
on `0 < r_1 < r_2`). -/
theorem hasLaw_nearestBSDist_secondNearestBSDist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    (hrate : 0 < rate) :
    HasLaw (fun ω ↦ ((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal))
      (jointNearestDistMeasure (rate : ℝ)) P := by
  let _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let _ : IsProbabilityMeasure (jointNearestDistMeasure (rate : ℝ)) :=
    isProbabilityMeasure_jointNearestDistMeasure hrate
  let radial : Plane2D → ℝ≥0 := fun x ↦ ‖x‖₊
  have hrad_meas : Measurable radial := continuous_nnNorm.measurable
  have hmap_meas : Measurable (fun ω ↦ (N ω).map radial) :=
    (Measure.measurable_map radial hrad_meas).comp h.measurable
  have hmeas₁ : Measurable (fun ω ↦ (nearestBSDist (N ω)).toReal) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime 0).comp hmap_meas)
  have hmeas₂ : Measurable (fun ω ↦ (secondNearestBSDist (N ω)).toReal) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_occurrenceTime 1).comp hmap_meas)
  have hpair_meas : Measurable
      (fun ω ↦ ((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal)) :=
    hmeas₁.prodMk hmeas₂
  refine ⟨hpair_meas.aemeasurable, ?_⟩
  let _ : IsProbabilityMeasure
      (P.map fun ω ↦ ((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal)) :=
    ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hΛ_map : ((rate : ℝ≥0∞) • (volume : Measure Plane2D)).map areaProjPlane2D =
      (rate : ℝ≥0∞) • TauCeti.nnvolume := by
    rw [Measure.map_smul, map_areaProjPlane2D_volume]
    exact measurable_areaProjPlane2D.aemeasurable
  have hM : TauCeti.Probability.IsPoissonRandomMeasure P (fun ω ↦ (N ω).map areaProjPlane2D)
      ((rate : ℝ≥0∞) • TauCeti.nnvolume) := by
    simpa only [hΛ_map] using h.map measurable_areaProjPlane2D
  have hM_occ := hM.ae_forall_occurrenceTime_pos_lt_top hrate
  have hball_fin : ∀ n : ℕ, ∀ᵐ ω ∂P, N ω (Metric.closedBall (0 : Plane2D) (n : ℝ)) < ∞ := fun n ↦
    h.ae_lt_top measurableSet_closedBall (by
      rw [smul_apply, smul_eq_mul, volume_closedBall_plane2D 0 (Nat.cast_nonneg n)]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
  have hfin_all : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (Metric.closedBall (0 : Plane2D) (n : ℝ)) < ∞ :=
    ae_all_iff.mpr hball_fin
  have hrad_pre (r : ℝ≥0) : radial ⁻¹' Iic r = Metric.closedBall (0 : Plane2D) (r : ℝ) := by
    ext x
    simp only [radial, mem_preimage, mem_Iic, Metric.mem_closedBall, dist_zero_right,
      ← NNReal.coe_le_coe, coe_nnNorm]
  have hrad_Iic (ω : Ω) (r : ℝ≥0) :
      ((N ω).map radial) (Iic r) = N ω (Metric.closedBall (0 : Plane2D) (r : ℝ)) := by
    rw [Measure.map_apply hrad_meas measurableSet_Iic, hrad_pre]
  have hψ_Iic (ω : Ω) (r : ℝ≥0) :
      ((N ω).map areaProjPlane2D) (Iic (Real.toNNReal (Real.pi * (r : ℝ) ^ 2))) =
        N ω (Metric.closedBall (0 : Plane2D) (r : ℝ)) := by
    rw [Measure.map_apply measurable_areaProjPlane2D measurableSet_Iic,
      preimage_areaProjPlane2D_Iic]
    congr 1
    have hsqrt : Real.sqrt ((Real.toNNReal (Real.pi * (r : ℝ) ^ 2) : ℝ) / Real.pi) = (r : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity), mul_div_cancel_left₀ _ Real.pi_pos.ne',
        Real.sqrt_sq r.coe_nonneg]
    rw [hsqrt]
  have hae_fin_pos : ∀ᵐ ω ∂P,
      0 < nearestBSDist (N ω) ∧ secondNearestBSDist (N ω) < ∞ ∧
      ∀ (k : ℕ) (r : ℝ≥0), ((N ω).map radial).occurrenceTime k ≤ r ↔
        (k + 1 : ℝ≥0∞) ≤ N ω (Metric.closedBall (0 : Plane2D) (r : ℝ)) := by
    filter_upwards [hM_occ, hfin_all] with ω hocc hfin
    have hle_iff (k : ℕ) (r : ℝ≥0) :
        ((N ω).map radial).occurrenceTime k ≤ r ↔
          (k + 1 : ℝ≥0∞) ≤ N ω (Metric.closedBall (0 : Plane2D) (r : ℝ)) := by
      obtain ⟨n, hn⟩ := exists_nat_gt (r : ℝ)
      have hs : ∃ s > r, ((N ω).map radial) (Iic s) ≠ ∞ :=
        ⟨(n : ℝ≥0), by exact_mod_cast hn, by
          rw [hrad_Iic]; exact (hfin n).ne⟩
      rw [Measure.occurrenceTime_le_iff_of_measure_Iic_ne_top _ k r hs, hrad_Iic]
    have hpos₁ : 0 < nearestBSDist (N ω) := by
      rw [pos_iff_ne_zero]
      intro h0
      have hle0 : ((N ω).map radial).occurrenceTime 0 ≤ (0 : ℝ≥0) := by
        simpa [nearestBSDist_def] using h0.le
      have h1 : (1 : ℝ≥0∞) ≤ N ω (Metric.closedBall (0 : Plane2D) 0) := by
        simpa using (hle_iff 0 0).mp hle0
      have hM0 : ((N ω).map areaProjPlane2D).occurrenceTime 0 ≤ (0 : ℝ≥0) := by
        apply Measure.occurrenceTime_le_of_le
        have hEq : Real.toNNReal (Real.pi * ((0 : ℝ≥0) : ℝ) ^ 2) = 0 := by simp
        have hIic0 : ((N ω).map areaProjPlane2D) (Iic 0) =
            N ω (Metric.closedBall (0 : Plane2D) 0) := by
          simpa [hEq] using hψ_Iic ω 0
        rw [hIic0]
        simpa using h1
      exact (hocc 0).1.not_ge hM0
    have hfin₂ : secondNearestBSDist (N ω) < ∞ := by
      obtain ⟨t, _, ht⟩ := (Measure.occurrenceTime_lt_iff _ 1 ∞).mp (hocc 1).2
      let r : ℝ≥0 := Real.toNNReal (Real.sqrt ((t : ℝ) / Real.pi))
      have hr_coe : (r : ℝ) = Real.sqrt ((t : ℝ) / Real.pi) :=
        Real.coe_toNNReal _ (Real.sqrt_nonneg _)
      have hr_eq : Real.toNNReal (Real.pi * (r : ℝ) ^ 2) = t := by
        ext
        rw [Real.coe_toNNReal _ (by positivity), hr_coe,
          Real.sq_sqrt (div_nonneg t.coe_nonneg Real.pi_pos.le),
          mul_div_cancel₀ _ Real.pi_pos.ne']
      have h2 : ((1 : ℕ) + 1 : ℝ≥0∞) ≤ N ω (Metric.closedBall (0 : Plane2D) (r : ℝ)) := by
        rw [← hψ_Iic ω r, hr_eq]
        exact ht
      exact lt_of_le_of_lt (Measure.occurrenceTime_le_of_le _ (by rw [hrad_Iic]; exact h2))
        ENNReal.coe_lt_top
    exact ⟨hpos₁, hfin₂, hle_iff⟩
  refine measure_ext_of_Iic_prod fun a b ↦ ?_
  rw [Measure.map_apply hpair_meas (measurableSet_Iic.prod measurableSet_Iic)]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _),
    ← ENNReal.ofReal_toReal (measure_ne_top (jointNearestDistMeasure (rate : ℝ)) _),
    ← measureReal_def, ← measureReal_def]
  congr 1
  rw [jointNearestDistMeasure_Iic_prod_Iic (NNReal.coe_pos.mpr hrate) a b]
  split_ifs with hneg hab
  · have hzero : P {ω | (nearestBSDist (N ω)).toReal ≤ a ∧
        (secondNearestBSDist (N ω)).toReal ≤ b} = 0 := by
      refine measure_mono_null
        (t := {ω | 0 < nearestBSDist (N ω) ∧ secondNearestBSDist (N ω) < ∞}ᶜ) ?_ (by
          exact ae_iff.mp (hae_fin_pos.mono fun ω hω ↦ ⟨hω.1, hω.2.1⟩))
      rintro ω ⟨h1, h2⟩ ⟨hpos, hlt_top⟩
      have hpos1_r : 0 < (nearestBSDist (N ω)).toReal :=
        ENNReal.toReal_pos hpos.ne'
          (lt_of_le_of_lt (nearestBSDist_le_secondNearestBSDist (N ω)) hlt_top).ne
      have hpos2_r : 0 < (secondNearestBSDist (N ω)).toReal :=
        ENNReal.toReal_pos (lt_of_lt_of_le hpos (nearestBSDist_le_secondNearestBSDist (N ω))).ne'
          hlt_top.ne
      rcases hneg with ha | hb <;> linarith
    simpa [measureReal_def, Set.preimage, Set.mem_prod, Set.mem_Iic] using
      congrArg ENNReal.toReal hzero
  · push Not at hneg
    rcases hneg with ⟨ha, hb⟩
    let a_nn : ℝ≥0 := Real.toNNReal a
    let b_nn : ℝ≥0 := Real.toNNReal b
    have ha_nn : (a_nn : ℝ) = a := Real.coe_toNNReal a ha.le
    have hb_nn : (b_nn : ℝ) = b := Real.coe_toNNReal b hb.le
    let B₁ : Set Plane2D := Metric.closedBall (0 : Plane2D) a
    let B₂ : Set Plane2D := Metric.closedBall (0 : Plane2D) b \ B₁
    have hB₁_meas : MeasurableSet B₁ := measurableSet_closedBall
    have hB₂_meas : MeasurableSet B₂ := measurableSet_closedBall.diff hB₁_meas
    have hdisj : Disjoint B₁ B₂ := disjoint_sdiff_self_right
    have hΛB₁ : ((rate : ℝ≥0∞) • (volume : Measure Plane2D)) B₁ =
        ENNReal.ofReal (Real.pi * (rate : ℝ) * a ^ 2) := by
      rw [smul_apply, smul_eq_mul, volume_closedBall_plane2D 0 ha.le,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul rate.coe_nonneg]
      congr 1; ring
    have hΛB₁_fin : ((rate : ℝ≥0∞) • (volume : Measure Plane2D)) B₁ < ∞ := by
      rw [hΛB₁]; exact ENNReal.ofReal_lt_top
    have hΛBb : ((rate : ℝ≥0∞) • (volume : Measure Plane2D)) (Metric.closedBall (0 : Plane2D) b) =
        ENNReal.ofReal (Real.pi * (rate : ℝ) * b ^ 2) := by
      rw [smul_apply, smul_eq_mul, volume_closedBall_plane2D 0 hb.le,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul rate.coe_nonneg]
      congr 1; ring
    have hsub : B₁ ⊆ Metric.closedBall (0 : Plane2D) b := Metric.closedBall_subset_closedBall hab
    have hΛB₂ : ((rate : ℝ≥0∞) • (volume : Measure Plane2D)) B₂ =
        ENNReal.ofReal (Real.pi * (rate : ℝ) * (b ^ 2 - a ^ 2)) := by
      rw [measure_sdiff hsub hB₁_meas.nullMeasurableSet hΛB₁_fin.ne, hΛBb, hΛB₁,
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 1; ring
    have hΛB₂_fin : ((rate : ℝ≥0∞) • (volume : Measure Plane2D)) B₂ < ∞ := by
      rw [hΛB₂]; exact ENNReal.ofReal_lt_top
    let K₁ : Ω → ℕ := fun ω ↦ ⌊(N ω B₁).toNNReal⌋₊
    let K₂ : Ω → ℕ := fun ω ↦ ⌊(N ω B₂).toNNReal⌋₊
    let u₁ : ℝ≥0 := Real.toNNReal (Real.pi * (rate : ℝ) * a ^ 2)
    let u₂ : ℝ≥0 := Real.toNNReal (Real.pi * (rate : ℝ) * (b ^ 2 - a ^ 2))
    have hu₁_coe : (u₁ : ℝ) = Real.pi * (rate : ℝ) * a ^ 2 :=
      Real.coe_toNNReal _ (by positivity)
    have hu₂_nn : 0 ≤ Real.pi * (rate : ℝ) * (b ^ 2 - a ^ 2) := by
      have : a ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hab
      exact mul_nonneg (mul_nonneg Real.pi_pos.le rate.coe_nonneg) (sub_nonneg.mpr this)
    have hu₂_coe : (u₂ : ℝ) = Real.pi * (rate : ℝ) * (b ^ 2 - a ^ 2) :=
      Real.coe_toNNReal _ hu₂_nn
    have hK₁_law : HasLaw K₁ (poissonMeasure u₁) P := by
      have hto : (((rate : ℝ≥0∞) • (volume : Measure Plane2D)) B₁).toNNReal = u₁ := by
        rw [hΛB₁]; exact ENNReal.toNNReal_coe _
      simpa only [hto] using h.hasLaw_natFloor hB₁_meas hΛB₁_fin
    have hK₂_law : HasLaw K₂ (poissonMeasure u₂) P := by
      have hto : (((rate : ℝ≥0∞) • (volume : Measure Plane2D)) B₂).toNNReal = u₂ := by
        rw [hΛB₂]; exact ENNReal.toNNReal_coe _
      simpa only [hto] using h.hasLaw_natFloor hB₂_meas hΛB₂_fin
    have hK_indep : IndepFun K₁ K₂ P := by
      have hind := h.iIndepFun (n := 2) (A := ![B₁, B₂])
        (fun i ↦ by fin_cases i <;> assumption)
        (fun i ↦ by fin_cases i <;> assumption)
        (by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact (hij rfl).elim
          · exact hdisj
          · exact hdisj.symm
          · exact (hij rfl).elim)
      have hpair := hind.indepFun (show (0 : Fin 2) ≠ 1 by decide)
      exact hpair.comp ((Nat.floor_mono (R := ℝ≥0)).measurable.comp ENNReal.measurable_toNNReal)
        ((Nat.floor_mono (R := ℝ≥0)).measurable.comp ENNReal.measurable_toNNReal)
    have hfloor₁ := h.ae_natCast_natFloor_eq hB₁_meas hΛB₁_fin
    have hfloor₂ := h.ae_natCast_natFloor_eq hB₂_meas hΛB₂_fin
    have hae_set :
        ((fun ω ↦ ((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal)) ⁻¹'
          (Iic a ×ˢ Iic b)) =ᵐ[P]
        ({ω | 2 ≤ K₁ ω} ∪ {ω | K₁ ω = 1 ∧ 1 ≤ K₂ ω}) := by
      filter_upwards [hae_fin_pos, hfloor₁, hfloor₂] with ω ⟨_, hfin₂, hle_iff⟩ hf₁ hf₂
      have hfin₁ : nearestBSDist (N ω) < ∞ :=
        lt_of_le_of_lt (nearestBSDist_le_secondNearestBSDist (N ω)) hfin₂
      have hunion : N ω (Metric.closedBall (0 : Plane2D) b) = N ω B₁ + N ω B₂ := by
        rw [← measure_union hdisj hB₂_meas, union_sdiff_cancel hsub]
      simp only [mem_preimage, mem_prod, mem_Iic, mem_union, mem_ofPred_eq]
      have h1 : (nearestBSDist (N ω)).toReal ≤ a ↔ (1 : ℝ≥0∞) ≤ N ω B₁ := by
        have h1' : nearestBSDist (N ω) ≤ a_nn ↔ (1 : ℝ≥0∞) ≤ N ω B₁ := by
          simpa [nearestBSDist_def, B₁, ha_nn] using hle_iff 0 a_nn
        rw [← ENNReal.toReal_le_toReal hfin₁.ne ENNReal.coe_ne_top] at h1'
        simpa [ha_nn] using h1'
      have h2 : (secondNearestBSDist (N ω)).toReal ≤ b ↔ (2 : ℝ≥0∞) ≤ N ω B₁ + N ω B₂ := by
        have h2' : secondNearestBSDist (N ω) ≤ b_nn ↔ (2 : ℝ≥0∞) ≤ N ω B₁ + N ω B₂ := by
          simpa [secondNearestBSDist_def, hb_nn, hunion, one_add_one_eq_two] using hle_iff 1 b_nn
        rw [← ENNReal.toReal_le_toReal hfin₂.ne ENNReal.coe_ne_top] at h2'
        simpa [hb_nn] using h2'
      rw [h1, h2, ← hf₁, ← hf₂]
      change (1 : ℝ≥0∞) ≤ (K₁ ω : ℝ≥0∞) ∧ (2 : ℝ≥0∞) ≤ (K₁ ω : ℝ≥0∞) + (K₂ ω : ℝ≥0∞) ↔ _
      rw [← Nat.cast_add, show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) by simp,
        show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by simp, Nat.cast_le, Nat.cast_le]
      omega
    have hdisj_ev : Disjoint {ω | 2 ≤ K₁ ω} {ω | K₁ ω = 1 ∧ 1 ≤ K₂ ω} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [mem_ofPred_eq] at h1 h2
      omega
    have hK_pair : HasLaw (fun ω ↦ (K₁ ω, K₂ ω))
        ((poissonMeasure u₁).prod (poissonMeasure u₂)) P :=
      hK_indep.hasLaw_prod hK₁_law hK₂_law
    have hEv₂_nm : NullMeasurableSet {ω | K₁ ω = 1 ∧ 1 ≤ K₂ ω} P := by
      change NullMeasurableSet ((fun ω ↦ (K₁ ω, K₂ ω)) ⁻¹' {p : ℕ × ℕ | p.1 = 1 ∧ 1 ≤ p.2}) P
      exact hK_pair.aemeasurable.nullMeasurable MeasurableSet.of_discrete
    rw [measureReal_congr hae_set, measureReal_union₀ hEv₂_nm hdisj_ev.aedisjoint]
    have hP1 : P.real {ω | 2 ≤ K₁ ω} =
        1 - Real.exp (-(u₁ : ℝ)) - (u₁ : ℝ) * Real.exp (-(u₁ : ℝ)) := by
      have hpre : {ω | 2 ≤ K₁ ω} = K₁ ⁻¹' Ici (2 : ℕ) := rfl
      rw [hpre,
        ← map_measureReal_apply_of_aemeasurable hK₁_law.aemeasurable MeasurableSet.of_discrete,
        hK₁_law.map_eq, poissonMeasure_real_Ici_two]
    have hP2 : P.real {ω | K₁ ω = 1 ∧ 1 ≤ K₂ ω} =
        ((u₁ : ℝ) * Real.exp (-(u₁ : ℝ))) * (1 - Real.exp (-(u₂ : ℝ))) := by
      have hpre : {ω | K₁ ω = 1 ∧ 1 ≤ K₂ ω} =
          (fun ω ↦ (K₁ ω, K₂ ω)) ⁻¹' (({1} : Set ℕ) ×ˢ Ici (1 : ℕ)) := by
        ext ω; simp
      rw [hpre,
        ← map_measureReal_apply_of_aemeasurable hK_pair.aemeasurable MeasurableSet.of_discrete,
        hK_pair.map_eq, measureReal_prod_prod, poissonMeasure_real_singleton_one,
        poissonMeasure_real_Ici_one]
    rw [hP1, hP2]
    have hexp : Real.exp (-(u₁ : ℝ)) * Real.exp (-(u₂ : ℝ)) =
        Real.exp (-Real.pi * (rate : ℝ) * b ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      rw [hu₁_coe, hu₂_coe]
      ring
    calc 1 - Real.exp (-(u₁ : ℝ)) - (u₁ : ℝ) * Real.exp (-(u₁ : ℝ)) +
          (u₁ : ℝ) * Real.exp (-(u₁ : ℝ)) * (1 - Real.exp (-(u₂ : ℝ)))
        = 1 - Real.exp (-(u₁ : ℝ)) -
            (u₁ : ℝ) * (Real.exp (-(u₁ : ℝ)) * Real.exp (-(u₂ : ℝ))) := by ring
      _ = 1 - Real.exp (-Real.pi * (rate : ℝ) * a ^ 2) -
            Real.pi * (rate : ℝ) * a ^ 2 * Real.exp (-Real.pi * (rate : ℝ) * b ^ 2) := by
          rw [hexp, hu₁_coe]; ring_nf
  · push Not at hneg hab
    rcases hneg with ⟨ha, hb⟩
    let b_nn : ℝ≥0 := Real.toNNReal b
    have hb_nn : (b_nn : ℝ) = b := Real.coe_toNNReal b hb.le
    let Bb : Set Plane2D := Metric.closedBall (0 : Plane2D) b
    have hBb_meas : MeasurableSet Bb := measurableSet_closedBall
    have hΛBb : ((rate : ℝ≥0∞) • (volume : Measure Plane2D)) Bb =
        ENNReal.ofReal (Real.pi * (rate : ℝ) * b ^ 2) := by
      rw [smul_apply, smul_eq_mul, volume_closedBall_plane2D 0 hb.le,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul rate.coe_nonneg]
      congr 1; ring
    have hΛBb_fin : ((rate : ℝ≥0∞) • (volume : Measure Plane2D)) Bb < ∞ := by
      rw [hΛBb]; exact ENNReal.ofReal_lt_top
    let Kb : Ω → ℕ := fun ω ↦ ⌊(N ω Bb).toNNReal⌋₊
    let ub : ℝ≥0 := Real.toNNReal (Real.pi * (rate : ℝ) * b ^ 2)
    have hub_coe : (ub : ℝ) = Real.pi * (rate : ℝ) * b ^ 2 :=
      Real.coe_toNNReal _ (by positivity)
    have hKb_law : HasLaw Kb (poissonMeasure ub) P := by
      have hto : (((rate : ℝ≥0∞) • (volume : Measure Plane2D)) Bb).toNNReal = ub := by
        rw [hΛBb]; exact ENNReal.toNNReal_coe _
      simpa only [hto] using h.hasLaw_natFloor hBb_meas hΛBb_fin
    have hfloorb := h.ae_natCast_natFloor_eq hBb_meas hΛBb_fin
    have hae_set :
        ((fun ω ↦ ((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal)) ⁻¹'
          (Iic a ×ˢ Iic b)) =ᵐ[P]
        {ω | 2 ≤ Kb ω} := by
      filter_upwards [hae_fin_pos, hfloorb] with ω ⟨_, hfin₂, hle_iff⟩ hfb
      have hmono_r : (nearestBSDist (N ω)).toReal ≤ (secondNearestBSDist (N ω)).toReal :=
        ENNReal.toReal_mono hfin₂.ne (nearestBSDist_le_secondNearestBSDist (N ω))
      simp only [mem_preimage, mem_prod, mem_Iic]
      have h2 : (secondNearestBSDist (N ω)).toReal ≤ b ↔ (2 : ℝ≥0∞) ≤ N ω Bb := by
        have h2' : secondNearestBSDist (N ω) ≤ b_nn ↔ (2 : ℝ≥0∞) ≤ N ω Bb := by
          simpa [secondNearestBSDist_def, hb_nn, Bb, one_add_one_eq_two] using hle_iff 1 b_nn
        rw [← ENNReal.toReal_le_toReal hfin₂.ne ENNReal.coe_ne_top] at h2'
        simpa [hb_nn] using h2'
      rw [and_iff_right_of_imp (fun hle ↦ hmono_r.trans (hle.trans hab.le)), h2, ← hfb]
      change (2 : ℝ≥0∞) ≤ (Kb ω : ℝ≥0∞) ↔ 2 ≤ Kb ω
      rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by simp, Nat.cast_le]
    rw [measureReal_congr hae_set]
    have hpre : {ω | 2 ≤ Kb ω} = Kb ⁻¹' Ici (2 : ℕ) := rfl
    rw [hpre,
      ← map_measureReal_apply_of_aemeasurable hKb_law.aemeasurable MeasurableSet.of_discrete,
      hKb_law.map_eq, poissonMeasure_real_Ici_two, hub_coe]
    ring_nf

/-- For any homogeneous 2D Poisson Point Process `N` of strictly positive intensity `rate • volume`,
the nearest and second nearest base-station distances from the origin almost surely satisfy
`0 < nearestBSDist (N ω) < secondNearestBSDist (N ω) < ∞`. -/
theorem ae_pos_lt_secondNearestBSDist_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure Plane2D} {rate : ℝ≥0}
    (h : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((rate : ℝ≥0∞) • (volume : Measure Plane2D)))
    (hrate : 0 < rate) :
    ∀ᵐ ω ∂P, 0 < nearestBSDist (N ω) ∧ nearestBSDist (N ω) < secondNearestBSDist (N ω) ∧
      secondNearestBSDist (N ω) < ∞ := by
  have hlaw := hasLaw_nearestBSDist_secondNearestBSDist h hrate
  have hae_lt : ∀ᵐ ω ∂P,
      0 < (nearestBSDist (N ω)).toReal ∧
        (nearestBSDist (N ω)).toReal < (secondNearestBSDist (N ω)).toReal := by
    have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)
    rw [ae_iff]
    have hpre : {ω | ¬(0 < (nearestBSDist (N ω)).toReal ∧
        (nearestBSDist (N ω)).toReal < (secondNearestBSDist (N ω)).toReal)} =
        (fun ω ↦ ((nearestBSDist (N ω)).toReal, (secondNearestBSDist (N ω)).toReal)) ⁻¹'
          {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2}ᶜ := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hset.compl, hlaw.map_eq]
    exact ae_iff.mp (ae_lt_jointNearestDistMeasure (rate : ℝ))
  filter_upwards [hae_lt] with ω ⟨h1, h12⟩
  have hfin₂ : secondNearestBSDist (N ω) ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at h12
    linarith
  have hpos₁ : 0 < nearestBSDist (N ω) := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [h0, ENNReal.toReal_zero] at h1
    exact lt_irrefl 0 h1
  have hlt : nearestBSDist (N ω) < secondNearestBSDist (N ω) :=
    (ENNReal.toReal_lt_toReal (lt_of_le_of_lt (nearestBSDist_le_secondNearestBSDist (N ω))
      hfin₂.lt_top).ne hfin₂).mp h12
  exact ⟨hpos₁, hlt, hfin₂.lt_top⟩

end Papers.arxiv_2510_18440
