module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Songita Das and Gourab Ghatak, "Analysis of Age-Energy Trade-off in IoT Networks Using Stochastic
Geometry", arXiv:2501.10743 (v1), https://arxiv.org/abs/2501.10743. Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.StochasticGeometry.DiskPointDistance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Law
import TauCeti.Probability.PointProcess.Poisson.Sampling.Counts

/-!
# Planar Poisson Point Process and Lemma 1 Distance Order-Statistic Densities

This module formalizes the stochastic-geometric transmitter distribution on a planar disk
$\mathcal{B}(s_1, R) \subset \mathbb{R}^2$ around the typical IoT receiver and the conditional
marginal order-statistic densities of the nearest and farthest transmitter distances:

- `Papers.arxiv_2501_10743.planarIntensity`, `diskSet`, `annulusSet`,
  `uniformDiskMeasure_eq_smul_closedBall`: homogeneous planar intensity
  $\lambda \cdot \mathrm{vol}$, closed disk and annulus sets, and bridge identities for the
  canonical uniform spatial probability measure `ProbabilityTheory.uniformDiskMeasure` on
  $\mathcal{B}(s_1, R)$.
- `Papers.arxiv_2501_10743.diskCount`, `diskMeanNNReal`, `hasLaw_diskCount`,
  `probReal_diskCount_ge_two`: Poisson distribution of the transmitter count $K$ with mean
  $\lambda \pi R^2$ and probability of at least two transmitters.
- `Papers.arxiv_2501_10743.probReal_ge_two_and_allPointsInside`,
  `probReal_ge_two_and_noPointsInside`, `probReal_ge_two_and_joint_annulus`: exact marginal
  and joint distance distribution functions for $d_1$ and $d_K$ conditional on $K \ge 2$ derived
  directly from disjoint-annulus independence of the Poisson random measure.
- `Papers.arxiv_2501_10743.farthestDistCondCDF`, `farthestDistCondPDF`,
  `nearestDistCondCDF`, `nearestDistCondPDF`: repaired conditional CDFs and PDFs of $d_K$ and
  $d_1$ given $K \ge 2$ supported on $[0, R]$, together with their derivatives and unit
  normalization on $[0, R]$.
- `Papers.arxiv_2501_10743.paperFarthestDistPDF`, `paperNearestDistPDF`,
  `one_lt_integral_paperFarthestDistPDF`, `one_lt_integral_paperNearestDistPDF`,
  `not_integrableOn_paperFarthestDistPDF`: literal expressions printed in the source paper and
  exact integral evaluations demonstrating their normalization discrepancy.

## Main declarations

- `Papers.arxiv_2501_10743.planarIntensity`
- `Papers.arxiv_2501_10743.diskSet`
- `Papers.arxiv_2501_10743.annulusSet`
- `Papers.arxiv_2501_10743.uniformDiskMeasure_eq_smul_closedBall`
- `Papers.arxiv_2501_10743.diskCount`
- `Papers.arxiv_2501_10743.hasLaw_diskCount`
- `Papers.arxiv_2501_10743.probReal_diskCount_ge_two`
- `Papers.arxiv_2501_10743.probReal_ge_two_and_allPointsInside`
- `Papers.arxiv_2501_10743.probReal_ge_two_and_noPointsInside`
- `Papers.arxiv_2501_10743.probReal_ge_two_and_joint_annulus`
- `Papers.arxiv_2501_10743.farthestDistCondCDF`
- `Papers.arxiv_2501_10743.farthestDistCondPDF`
- `Papers.arxiv_2501_10743.nearestDistCondCDF`
- `Papers.arxiv_2501_10743.nearestDistCondPDF`
- `Papers.arxiv_2501_10743.paperFarthestDistPDF`
- `Papers.arxiv_2501_10743.paperNearestDistPDF`

## Source correspondence

All references below correspond to `Main_Document_Double_Column.tex`
(`arXiv:2501.10743v1`):

- Section II-A (`Network Geometry`): `planarIntensity`, `diskSet`, `annulusSet`,
  `ProbabilityTheory.uniformDiskMeasure`, `uniformDiskMeasure_eq_smul_closedBall`, `diskCount`,
  `diskMeanNNReal`, `hasLaw_diskCount`, `probReal_diskCount_ge_two`.
- Section III, Lemma 1 (`\eqref{e9}`–`\eqref{e10}`): `probReal_ge_two_and_allPointsInside`,
  `probReal_ge_two_and_noPointsInside`, `probReal_ge_two_and_joint_annulus`,
  `farthestDistCondCDF`, `farthestDistCondPDF`, `nearestDistCondCDF`, `nearestDistCondPDF`,
  `hasDerivAt_farthestDistCondCDF`, `hasDerivAt_nearestDistCondCDF`,
  `integral_farthestDistCondPDF`, `integral_nearestDistCondPDF`, `paperFarthestDistPDF`,
  `paperNearestDistPDF`, `integral_paperFarthestDistPDF_eq`,
  `one_lt_integral_paperFarthestDistPDF`, `integral_paperNearestDistPDF_eq`,
  `one_lt_integral_paperNearestDistPDF`, `not_integrableOn_paperFarthestDistPDF`.

## Source formalization notes

In Section III, Lemma 1 (`\eqref{e9}`–`\eqref{e10}`), the stated conditional PDFs of $d_K$ and
$d_1$ given $K \ge 2$ omit the upper support bound $r \le R$ (causing `\eqref{e9}` to diverge as
$r \to \infty$ and fail integrability on $(0, \infty)$, proven in
`not_integrableOn_paperFarthestDistPDF`) and omit the boundary subtraction
$-2\lambda\pi r e^{-\lambda\pi R^2}$ in the numerator (so each integrates over $[0, R]$ to
$(1 - e^{-\lambda\pi R^2}) / (1 - (1 + \lambda\pi R^2)e^{-\lambda\pi R^2}) > 1$, proven in
`integral_paperFarthestDistPDF_eq`, `one_lt_integral_paperFarthestDistPDF`,
`integral_paperNearestDistPDF_eq`, and `one_lt_integral_paperNearestDistPDF`). Both the
repaired densities and the literal source expressions are formalized here.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_10743

open Finset Function MeasureTheory MeasureTheory.Measure ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Nat

/-- Homogeneous planar intensity measure $\lambda \cdot \mathrm{vol}$ on $\mathbb{R}^2$. -/
def planarIntensity (lam : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ENNReal.ofReal lam • volume

/-- Definitional equation for `planarIntensity`. -/
lemma planarIntensity_def (lam : ℝ) :
    planarIntensity lam = ENNReal.ofReal lam • volume := rfl

/-- Closed deployment disk $\mathcal{B}(s_1, R) \subset \mathbb{R}^2$ centered at `s₁`. -/
def diskSet (s₁ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall s₁ R

/-- Definitional equation for `diskSet`. -/
lemma diskSet_def (s₁ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    diskSet s₁ R = Metric.closedBall s₁ R := rfl

/-- Planar annulus $\mathcal{B}(s_1, r_2) \setminus \mathcal{B}(s_1, r_1)$ centered at `s₁`. -/
def annulusSet (s₁ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall s₁ r₂ \ Metric.closedBall s₁ r₁

/-- Definitional equation for `annulusSet`. -/
lemma annulusSet_def (s₁ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    annulusSet s₁ r₁ r₂ = Metric.closedBall s₁ r₂ \ Metric.closedBall s₁ r₁ := rfl

/-- Every closed disk in $\mathbb{R}^2$ is Borel measurable. -/
lemma measurableSet_diskSet (s₁ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    MeasurableSet (diskSet s₁ R) :=
  Metric.isClosed_closedBall.measurableSet

/-- Every planar annulus is Borel measurable. -/
lemma measurableSet_annulusSet (s₁ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ) :
    MeasurableSet (annulusSet s₁ r₁ r₂) :=
  Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet

/-- Lebesgue area of `diskSet s₁ R` for `0 ≤ R`. -/
theorem volume_diskSet {R : ℝ} (hR : 0 ≤ R) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    volume (diskSet s₁ R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  rw [diskSet_def, EuclideanSpace.volume_closedBall_fin_two,
    ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (sq_nonneg R), mul_comm]

/-- Mean Poisson count $\Lambda(\mathcal{B}(s_1, R)) = \lambda \pi R^2$ for `0 ≤ lam`, `0 ≤ R`. -/
theorem planarIntensity_diskSet {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    planarIntensity lam (diskSet s₁ R) = ENNReal.ofReal (lam * Real.pi * R ^ 2) := by
  rw [planarIntensity_def, smul_apply, smul_eq_mul, volume_diskSet hR s₁,
    ← ENNReal.ofReal_mul hlam, mul_assoc]

/-- Mean Poisson count is finite on every disk. -/
theorem planarIntensity_diskSet_lt_top {lam R : ℝ} (hlam : 0 ≤ lam) (hR : 0 ≤ R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    planarIntensity lam (diskSet s₁ R) < ∞ := by
  rw [planarIntensity_diskSet hlam hR s₁]
  exact ENNReal.ofReal_lt_top

/-- Mean Poisson count $\lambda \pi (r_2^2 - r_1^2)$ on an annulus with `0 ≤ r₁ ≤ r₂`. -/
theorem planarIntensity_annulusSet {lam r₁ r₂ : ℝ} (hlam : 0 ≤ lam) (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    planarIntensity lam (annulusSet s₁ r₁ r₂) =
      ENNReal.ofReal (lam * Real.pi * (r₂ ^ 2 - r₁ ^ 2)) := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans h12
  have hsub : diskSet s₁ r₁ ⊆ diskSet s₁ r₂ := Metric.closedBall_subset_closedBall h12
  have hfin : planarIntensity lam (diskSet s₁ r₁) ≠ ∞ :=
    (planarIntensity_diskSet_lt_top hlam hr₁ s₁).ne
  rw [annulusSet_def, ← diskSet_def, ← diskSet_def,
    measure_sdiff hsub (measurableSet_diskSet s₁ r₁).nullMeasurableSet hfin,
    planarIntensity_diskSet hlam hr₂ s₁, planarIntensity_diskSet hlam hr₁ s₁,
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

/-- Mean Poisson count is finite on every annulus. -/
theorem planarIntensity_annulusSet_lt_top {lam r₁ r₂ : ℝ} (hlam : 0 ≤ lam) (hr₁ : 0 ≤ r₁)
    (h12 : r₁ ≤ r₂) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    planarIntensity lam (annulusSet s₁ r₁ r₂) < ∞ := by
  rw [planarIntensity_annulusSet hlam hr₁ h12 s₁]
  exact ENNReal.ofReal_lt_top

/-- For `0 < R`, the canonical `ProbabilityTheory.uniformDiskMeasure s₁ R` coincides with
normalized Lebesgue measure restricted to the closed disk `diskSet s₁ R`. -/
theorem uniformDiskMeasure_eq_smul_closedBall {R : ℝ} (hR : 0 < R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.uniformDiskMeasure s₁ R =
      (ENNReal.ofReal (Real.pi * R ^ 2))⁻¹ • volume.restrict (diskSet s₁ R) := by
  have hvol : volume (Metric.ball s₁ R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [← Measure.addHaar_closedBall_eq_addHaar_ball volume s₁ R, ← diskSet_def,
      volume_diskSet hR.le s₁]
  have hae : Metric.ball s₁ R =ᵐ[volume] diskSet s₁ R := by
    rw [diskSet_def, MeasureTheory.ae_eq_set]
    refine ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]
    · rw [measure_sdiff Metric.ball_subset_closedBall Metric.isOpen_ball.nullMeasurableSet
        (by rw [hvol]; exact ENNReal.ofReal_ne_top),
        Measure.addHaar_closedBall_eq_addHaar_ball volume s₁ R, tsub_self]
  rw [ProbabilityTheory.uniformDiskMeasure_def, ProbabilityTheory.cond, hvol,
    Measure.restrict_congr_set hae]

/-- Under `ProbabilityTheory.uniformDiskMeasure s₁ R`, the probability of landing inside
`diskSet s₁ r` ($0 \le r \le R$) is $(r / R)^2$. -/
theorem uniformDiskMeasure_diskSet {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    (uniformDiskMeasure s₁ R).real (diskSet s₁ r) = (r / R) ^ 2 := by
  have hsub : diskSet s₁ r ⊆ diskSet s₁ R := Metric.closedBall_subset_closedBall hrR
  rw [measureReal_def, uniformDiskMeasure_eq_smul_closedBall hR s₁, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_diskSet s₁ r), Set.inter_eq_left.mpr hsub,
    volume_diskSet hr0 s₁, ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hR0 : R ≠ 0 := hR.ne'
  field_simp

/-- Under `ProbabilityTheory.uniformDiskMeasure s₁ R`, the probability of landing in
`annulusSet s₁ r₁ r₂` ($0 \le r_1 \le r_2 \le R$) is $(r_2^2 - r_1^2) / R^2$. -/
theorem uniformDiskMeasure_annulusSet {R r₁ r₂ : ℝ} (hR : 0 < R) (hr₁ : 0 ≤ r₁)
    (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ R) (s₁ : EuclideanSpace ℝ (Fin 2)) :
    (uniformDiskMeasure s₁ R).real (annulusSet s₁ r₁ r₂) = (r₂ ^ 2 - r₁ ^ 2) / R ^ 2 := by
  let _ : IsProbabilityMeasure (uniformDiskMeasure s₁ R) :=
    ProbabilityTheory.isProbabilityMeasure_uniformDiskMeasure s₁ hR
  have hsub : diskSet s₁ r₁ ⊆ diskSet s₁ r₂ := Metric.closedBall_subset_closedBall h12
  rw [annulusSet_def, ← diskSet_def, ← diskSet_def, measureReal_def,
    measure_sdiff hsub (measurableSet_diskSet s₁ r₁).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def,
    uniformDiskMeasure_diskSet hR (hr₁.trans h12) hr₂ s₁,
    uniformDiskMeasure_diskSet hR hr₁ (h12.trans hr₂) s₁]
  have hR0 : R ≠ 0 := hR.ne'
  field_simp

/-- `ProbabilityTheory.uniformDiskMeasure s₁ R` gives zero mass to the center singleton `{s₁}`. -/
theorem uniformDiskMeasure_singleton_center (s₁ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    uniformDiskMeasure s₁ R {s₁} = 0 := by
  by_cases hR : 0 < R
  · rw [uniformDiskMeasure_eq_smul_closedBall hR s₁, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton s₁)]
    have h0 : volume ({s₁} ∩ diskSet s₁ R) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton s₁)
    rw [h0, mul_zero]
  · rw [ProbabilityTheory.uniformDiskMeasure_of_nonpos s₁ (not_lt.mp hR), FunLike.coe_zero,
      Pi.zero_apply]

/-- `ProbabilityTheory.uniformDiskMeasure s₁ R` is concentrated on
`0 < dist s₁ x ∧ dist s₁ x ≤ R`. -/
theorem ae_pos_and_le_uniformDiskMeasure {R : ℝ} (hR : 0 < R)
    (s₁ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᵐ x ∂uniformDiskMeasure s₁ R, 0 < dist s₁ x ∧ dist s₁ x ≤ R := by
  have hcenter : ∀ᵐ x ∂uniformDiskMeasure s₁ R, x ≠ s₁ := by
    rw [ae_iff]
    simpa using uniformDiskMeasure_singleton_center s₁ R
  filter_upwards [hcenter, ProbabilityTheory.ae_mem_ball_uniformDiskMeasure s₁ hR] with x hx1 hx2
  rw [Metric.mem_ball, dist_comm] at hx2
  exact ⟨dist_pos.mpr hx1.symm, hx2.le⟩

/-- Natural-valued transmitter count $K$ inside $\mathcal{B}(s_1, R)$ for a point process `Φ`. -/
def diskCount {Ω : Type*} (Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (s₁ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (ω : Ω) : ℕ :=
  ⌊(Φ ω (diskSet s₁ R)).toNNReal⌋₊

/-- Definitional equation for `diskCount`. -/
lemma diskCount_def {Ω : Type*} (Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
    (s₁ : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (ω : Ω) :
    diskCount Φ s₁ R ω = ⌊(Φ ω (diskSet s₁ R)).toNNReal⌋₊ := rfl

/-- Mean Poisson parameter $\lambda \pi R^2$ as a nonnegative real. -/
def diskMeanNNReal (lam R : ℝ) : ℝ≥0 :=
  ⟨max 0 (lam * Real.pi * R ^ 2), le_max_left 0 _⟩

/-- Definitional equation for `diskMeanNNReal`. -/
lemma diskMeanNNReal_def (lam R : ℝ) :
    diskMeanNNReal lam R = ⟨max 0 (lam * Real.pi * R ^ 2), le_max_left 0 _⟩ := rfl

/-- Coercion of `diskMeanNNReal` for nonnegative `lam`. -/
lemma coe_diskMeanNNReal {lam : ℝ} (hlam : 0 ≤ lam) (R : ℝ) :
    (diskMeanNNReal lam R : ℝ) = lam * Real.pi * R ^ 2 :=
  max_eq_right (by positivity)

private lemma measurable_ennreal_natFloor : Measurable (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) := by
  intro s _
  have hpre : (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) ⁻¹' s =
      ⋃ n ∈ s, (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) ⁻¹' {n} := by
    ext x; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable s) fun n _ ↦ ?_
  have hfib : (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) ⁻¹' {n} =
      if n = 0 then Set.Iio (1 : ℝ≥0∞) ∪ {∞} else Set.Ico (n : ℝ≥0∞) (n + 1 : ℕ) := by
    ext x
    by_cases hx : x = ∞
    · subst hx
      split_ifs with hn
      · simp [hn]
      · have hne : (0 : ℕ) ≠ n := Ne.symm hn
        simp [hne]
    · have hre : 0 ≤ x.toReal := ENNReal.toReal_nonneg
      have hfl : ⌊x.toNNReal⌋₊ = ⌊x.toReal⌋₊ := rfl
      have hx' : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal hx
      split_ifs with hn
      · subst hn
        simp only [Set.mem_preimage, Set.mem_singleton_iff, hfl, Nat.floor_eq_zero,
          Set.mem_union, Set.mem_Iio, hx, or_false]
        conv_rhs => rw [← hx']
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
      · simp only [Set.mem_preimage, Set.mem_singleton_iff, hfl, Nat.floor_eq_iff hre,
          Set.mem_Ico]
        have h1 : (n : ℝ≥0∞) ≤ x ↔ (n : ℝ) ≤ x.toReal := by
          conv_lhs => rw [← hx']
          rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_le_ofReal_iff hre]
        have h2 : x < ((n + 1 : ℕ) : ℝ≥0∞) ↔ x.toReal < (n : ℝ) + 1 := by
          conv_lhs => rw [← hx']
          rw [← ENNReal.ofReal_natCast (n + 1),
            ENNReal.ofReal_lt_ofReal_iff (by positivity), Nat.cast_add, Nat.cast_one]
        exact and_congr h1.symm h2.symm
  rw [hfib]
  split_ifs
  · exact measurableSet_Iio.union (measurableSet_singleton ∞)
  · exact measurableSet_Ico

private lemma hasLaw_measureReal_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} {X : Ω → α} (hXm : Measurable X) (hX : HasLaw X μ P)
    {s : Set α} (hs : MeasurableSet s) :
    P.real (X ⁻¹' s) = μ.real s := by
  rw [measureReal_def, ← Measure.map_apply hXm hs, hX.map_eq, ← measureReal_def]

private lemma probReal_eq_zero_of_intensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam m : ℝ} (hm0 : 0 ≤ m)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B)
    (hInt : planarIntensity lam B = ENNReal.ofReal m)
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    P.real {ω | Φ ω B = 0} = Real.exp (-m) := by
  let _ : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hfin : planarIntensity lam B < ∞ := by rw [hInt]; exact ENNReal.ofReal_lt_top
  have hlaw := hΦ.hasLaw hB hfin
  have hXm : Measurable (fun ω ↦ Φ ω B) := (Measure.measurable_coe hB).comp hΦ.measurable
  have hS : MeasurableSet ({0} : Set ℝ≥0∞) := measurableSet_singleton 0
  have heq : {ω | Φ ω B = 0} = (fun ω ↦ Φ ω B) ⁻¹' {0} := rfl
  rw [heq, hasLaw_measureReal_preimage hXm hlaw hS, measureReal_def,
    Measure.map_apply Measurable.of_discrete hS]
  have hpre : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext k; simp
  rw [hpre, ← measureReal_def, poissonMeasure_real_singleton_zero]
  congr 2
  change (planarIntensity lam B).toReal = m
  rw [hInt, ENNReal.toReal_ofReal hm0]

private lemma probReal_ge_two_of_intensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam m : ℝ} (hm0 : 0 ≤ m)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B)
    (hInt : planarIntensity lam B = ENNReal.ofReal m)
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    P.real {ω | 2 ≤ ⌊(Φ ω B).toNNReal⌋₊} = 1 - (1 + m) * Real.exp (-m) := by
  let _ : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hfin : planarIntensity lam B < ∞ := by rw [hInt]; exact ENNReal.ofReal_lt_top
  have hlaw := hΦ.hasLaw_natFloor hB hfin
  have hm_fl : Measurable (fun ω ↦ ⌊(Φ ω B).toNNReal⌋₊) :=
    measurable_ennreal_natFloor.comp ((Measure.measurable_coe hB).comp hΦ.measurable)
  let r₀ : ℝ≥0 := ⟨m, hm0⟩
  have hrate : (planarIntensity lam B).toNNReal = r₀ := by
    ext
    change (planarIntensity lam B).toReal = m
    rw [hInt, ENNReal.toReal_ofReal hm0]
  have hlt2_meas : MeasurableSet {ω | ⌊(Φ ω B).toNNReal⌋₊ < 2} :=
    hm_fl (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | k < 2})
  have hcompl : {ω | 2 ≤ ⌊(Φ ω B).toNNReal⌋₊} = {ω | ⌊(Φ ω B).toNNReal⌋₊ < 2}ᶜ := by
    ext ω
    change 2 ≤ ⌊(Φ ω B).toNNReal⌋₊ ↔ ¬ ⌊(Φ ω B).toNNReal⌋₊ < 2
    omega
  have hlt2 : {ω | ⌊(Φ ω B).toNNReal⌋₊ < 2} =
      ((fun ω ↦ ⌊(Φ ω B).toNNReal⌋₊) ⁻¹' {0}) ∪ ((fun ω ↦ ⌊(Φ ω B).toNNReal⌋₊) ⁻¹' {1}) := by
    ext ω
    change ⌊(Φ ω B).toNNReal⌋₊ < 2 ↔ ⌊(Φ ω B).toNNReal⌋₊ = 0 ∨ ⌊(Φ ω B).toNNReal⌋₊ = 1
    omega
  have hdisj : Disjoint ((fun ω ↦ ⌊(Φ ω B).toNNReal⌋₊) ⁻¹' {0})
      ((fun ω ↦ ⌊(Φ ω B).toNNReal⌋₊) ⁻¹' {1}) :=
    Set.disjoint_left.mpr fun ω h0 h1 ↦ by
      change ⌊(Φ ω B).toNNReal⌋₊ = 0 at h0
      change ⌊(Φ ω B).toNNReal⌋₊ = 1 at h1
      omega
  rw [hcompl, probReal_compl_eq_one_sub hlt2_meas,
    hlt2, measureReal_union hdisj (hm_fl (measurableSet_singleton 1)),
    hasLaw_measureReal_preimage hm_fl hlaw (measurableSet_singleton 0),
    hasLaw_measureReal_preimage hm_fl hlaw (measurableSet_singleton 1),
    hrate, poissonMeasure_real_singleton, poissonMeasure_real_singleton]
  have hr₀ : (r₀ : ℝ) = m := rfl
  simp only [hr₀, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one]
  ring

/-- For any homogeneous planar Poisson point process of intensity $\lambda$, the transmitter count
$K$ inside $\mathcal{B}(s_1, R)$ follows $\mathrm{Poisson}(\lambda \pi R^2)$. -/
theorem hasLaw_diskCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam R : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    HasLaw (diskCount Φ s₁ R) (poissonMeasure (diskMeanNNReal lam R)) P := by
  have hl := hΦ.hasLaw_natFloor (measurableSet_diskSet s₁ R)
    (planarIntensity_diskSet_lt_top hlam hR s₁)
  have hrate : (planarIntensity lam (diskSet s₁ R)).toNNReal = diskMeanNNReal lam R := by
    ext
    change (planarIntensity lam (diskSet s₁ R)).toReal = (diskMeanNNReal lam R : ℝ)
    rw [planarIntensity_diskSet hlam hR s₁, ENNReal.toReal_ofReal (by positivity),
      coe_diskMeanNNReal hlam R]
  rw [hrate] at hl
  exact hl

/-- Probability that at least two transmitters fall in $\mathcal{B}(s_1, R)$:
$\mathbb{P}[K \ge 2] = 1 - (1 + \lambda \pi R^2) e^{-\lambda \pi R^2}$. -/
theorem probReal_diskCount_ge_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam R : ℝ}
    (hlam : 0 ≤ lam) (hR : 0 ≤ R) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    P.real {ω | 2 ≤ diskCount Φ s₁ R ω} =
      1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) :=
  probReal_ge_two_of_intensity (by positivity) (measurableSet_diskSet s₁ R)
    (planarIntensity_diskSet hlam hR s₁) hΦ

private lemma one_add_mul_exp_neg_lt_one {x : ℝ} (hx : 0 < x) :
    (1 + x) * Real.exp (-x) < 1 := by
  have hlt : 1 + x < Real.exp x := by linarith [Real.add_one_lt_exp hx.ne']
  calc (1 + x) * Real.exp (-x)
      < Real.exp x * Real.exp (-x) := mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- For positive intensity $\lambda > 0$ and radius $R > 0$, $\mathbb{P}[K \ge 2] > 0$. -/
theorem probReal_diskCount_ge_two_pos {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    0 < 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) :=
  sub_pos.mpr (one_add_mul_exp_neg_lt_one (by positivity))

private lemma diskCount_eq_add_annulus {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {lam r R : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hrR : r ≤ R)
    (s₁ : EuclideanSpace ℝ (Fin 2))
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    ∀ᵐ ω ∂P, diskCount Φ s₁ R ω =
      ⌊(Φ ω (diskSet s₁ r)).toNNReal⌋₊ + ⌊(Φ ω (annulusSet s₁ r R)).toNNReal⌋₊ := by
  have h1 := hΦ.ae_exists_eq_natCast (measurableSet_diskSet s₁ r)
    (planarIntensity_diskSet_lt_top hlam hr s₁)
  have h2 := hΦ.ae_exists_eq_natCast (measurableSet_annulusSet s₁ r R)
    (planarIntensity_annulusSet_lt_top hlam hr hrR s₁)
  have hunion : diskSet s₁ r ∪ annulusSet s₁ r R = diskSet s₁ R := by
    rw [diskSet_def, annulusSet_def, diskSet_def]
    exact Set.union_sdiff_cancel (Metric.closedBall_subset_closedBall hrR)
  have hdisj : Disjoint (diskSet s₁ r) (annulusSet s₁ r R) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1
  filter_upwards [h1, h2] with ω ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
  rw [diskCount_def, ← hunion,
    measure_union hdisj (measurableSet_annulusSet s₁ r R), hn₁, hn₂,
    ENNReal.toNNReal_add (ENNReal.natCast_ne_top n₁) (ENNReal.natCast_ne_top n₂),
    ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast, ← Nat.cast_add]
  simp only [Nat.floor_natCast]

private lemma indepFun_disk_annulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam r R : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hrR : r ≤ R) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    IndepFun (fun ω ↦ Φ ω (diskSet s₁ r)) (fun ω ↦ Φ ω (annulusSet s₁ r R)) P := by
  let A : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![diskSet s₁ r, annulusSet s₁ r R]
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ by
    fin_cases i
    · exact measurableSet_diskSet s₁ r
    · exact measurableSet_annulusSet s₁ r R
  have hfin : ∀ i, planarIntensity lam (A i) < ∞ := fun i ↦ by
    fin_cases i
    · exact planarIntensity_diskSet_lt_top hlam hr s₁
    · exact planarIntensity_annulusSet_lt_top hlam hr hrR s₁
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1
    · exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2
    · exact absurd rfl hij
  exact (hΦ.iIndepFun hA hfin hdisj).indepFun (show (0 : Fin 2) ≠ 1 by decide)

private lemma measurableSet_ennreal_floor_ge_two :
    MeasurableSet ({x : ℝ≥0∞ | 2 ≤ ⌊x.toNNReal⌋₊}) :=
  measurable_ennreal_natFloor (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | 2 ≤ k})

/-- Joint probability $\mathbb{P}[K \ge 2 \wedge d_K \le r]$ ($0 \le r \le R$) under any
homogeneous planar Poisson point process of intensity $\lambda$:
$\mathbb{P}[K \ge 2,\, \Phi(\mathcal{B}(s_1, R) \setminus \mathcal{B}(s_1, r)) = 0]
= e^{-\lambda \pi (R^2 - r^2)} - (1 + \lambda \pi r^2) e^{-\lambda \pi R^2}$. -/
theorem probReal_ge_two_and_allPointsInside {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam r R : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hrR : r ≤ R) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    P.real {ω | 2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (annulusSet s₁ r R) = 0} =
      Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) -
        (1 + lam * Real.pi * r ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) := by
  have hpi := Real.pi_pos
  let _ : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hind := indepFun_disk_annulus hlam hr hrR s₁ hΦ
  let S0 : Set ℝ≥0∞ := {x | 2 ≤ ⌊x.toNNReal⌋₊}
  let S1 : Set ℝ≥0∞ := {0}
  have hS0 : MeasurableSet S0 := measurableSet_ennreal_floor_ge_two
  have hS1 : MeasurableSet S1 := measurableSet_singleton 0
  have hae : {ω | 2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (annulusSet s₁ r R) = 0} =ᵐ[P]
      ((fun ω ↦ Φ ω (diskSet s₁ r)) ⁻¹' S0) ∩ ((fun ω ↦ Φ ω (annulusSet s₁ r R)) ⁻¹' S1) := by
    filter_upwards [diskCount_eq_add_annulus hlam hr hrR s₁ hΦ] with ω hω
    change (2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (annulusSet s₁ r R) = 0) ↔
      (2 ≤ ⌊(Φ ω (diskSet s₁ r)).toNNReal⌋₊ ∧ Φ ω (annulusSet s₁ r R) = 0)
    constructor
    · rintro ⟨hk, h0⟩
      rw [hω, h0] at hk
      simp only [ENNReal.toNNReal_zero, Nat.floor_zero, add_zero] at hk
      exact ⟨hk, h0⟩
    · rintro ⟨hk, h0⟩
      rw [hω, h0]
      simpa using hk
  have hpre0 : (fun ω ↦ Φ ω (diskSet s₁ r)) ⁻¹' S0 =
      {ω | 2 ≤ ⌊(Φ ω (diskSet s₁ r)).toNNReal⌋₊} := rfl
  have hpre1 : (fun ω ↦ Φ ω (annulusSet s₁ r R)) ⁻¹' S1 =
      {ω | Φ ω (annulusSet s₁ r R) = 0} := rfl
  have hdiff0 : 0 ≤ lam * Real.pi * (R ^ 2 - r ^ 2) :=
    mul_nonneg (mul_nonneg hlam hpi.le) (by nlinarith)
  have hexp : Real.exp (-(lam * Real.pi * r ^ 2)) *
      Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) =
      Real.exp (-(lam * Real.pi * R ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [measureReal_congr hae, measureReal_def,
    indepFun_iff_measure_inter_preimage_eq_mul.mp hind S0 S1 hS0 hS1,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hpre0, hpre1,
    probReal_ge_two_of_intensity (by positivity) (measurableSet_diskSet s₁ r)
      (planarIntensity_diskSet hlam hr s₁) hΦ,
    probReal_eq_zero_of_intensity hdiff0 (measurableSet_annulusSet s₁ r R)
      (planarIntensity_annulusSet hlam hr hrR s₁) hΦ]
  linear_combination -(1 + lam * Real.pi * r ^ 2) * hexp

/-- Joint probability $\mathbb{P}[K \ge 2 \wedge d_1 > r]$ ($0 \le r \le R$) under any
homogeneous planar Poisson point process of intensity $\lambda$:
$\mathbb{P}[K \ge 2,\, \Phi(\mathcal{B}(s_1, r)) = 0]
= e^{-\lambda \pi r^2} - (1 + \lambda \pi (R^2 - r^2)) e^{-\lambda \pi R^2}$. -/
theorem probReal_ge_two_and_noPointsInside {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam r R : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hrR : r ≤ R) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    P.real {ω | 2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (diskSet s₁ r) = 0} =
      Real.exp (-(lam * Real.pi * r ^ 2)) -
        (1 + lam * Real.pi * (R ^ 2 - r ^ 2)) * Real.exp (-(lam * Real.pi * R ^ 2)) := by
  have hpi := Real.pi_pos
  let _ : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  have hind := indepFun_disk_annulus hlam hr hrR s₁ hΦ
  let S0 : Set ℝ≥0∞ := {0}
  let S1 : Set ℝ≥0∞ := {x | 2 ≤ ⌊x.toNNReal⌋₊}
  have hS0 : MeasurableSet S0 := measurableSet_singleton 0
  have hS1 : MeasurableSet S1 := measurableSet_ennreal_floor_ge_two
  have hae : {ω | 2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (diskSet s₁ r) = 0} =ᵐ[P]
      ((fun ω ↦ Φ ω (diskSet s₁ r)) ⁻¹' S0) ∩ ((fun ω ↦ Φ ω (annulusSet s₁ r R)) ⁻¹' S1) := by
    filter_upwards [diskCount_eq_add_annulus hlam hr hrR s₁ hΦ] with ω hω
    change (2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (diskSet s₁ r) = 0) ↔
      (Φ ω (diskSet s₁ r) = 0 ∧ 2 ≤ ⌊(Φ ω (annulusSet s₁ r R)).toNNReal⌋₊)
    constructor
    · rintro ⟨hk, h0⟩
      rw [hω, h0] at hk
      simp only [ENNReal.toNNReal_zero, Nat.floor_zero, zero_add] at hk
      exact ⟨h0, hk⟩
    · rintro ⟨h0, hk⟩
      rw [hω, h0]
      simpa using hk
  have hpre0 : (fun ω ↦ Φ ω (diskSet s₁ r)) ⁻¹' S0 = {ω | Φ ω (diskSet s₁ r) = 0} := rfl
  have hpre1 : (fun ω ↦ Φ ω (annulusSet s₁ r R)) ⁻¹' S1 =
      {ω | 2 ≤ ⌊(Φ ω (annulusSet s₁ r R)).toNNReal⌋₊} := rfl
  have hdiff0 : 0 ≤ lam * Real.pi * (R ^ 2 - r ^ 2) :=
    mul_nonneg (mul_nonneg hlam hpi.le) (by nlinarith)
  have hexp : Real.exp (-(lam * Real.pi * r ^ 2)) *
      Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) =
      Real.exp (-(lam * Real.pi * R ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [measureReal_congr hae, measureReal_def,
    indepFun_iff_measure_inter_preimage_eq_mul.mp hind S0 S1 hS0 hS1,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hpre0, hpre1,
    probReal_eq_zero_of_intensity (by positivity) (measurableSet_diskSet s₁ r)
      (planarIntensity_diskSet hlam hr s₁) hΦ,
    probReal_ge_two_of_intensity hdiff0 (measurableSet_annulusSet s₁ r R)
      (planarIntensity_annulusSet hlam hr hrR s₁) hΦ]
  linear_combination -(1 + lam * Real.pi * (R ^ 2 - r ^ 2)) * hexp

/-- Joint probability $\mathbb{P}[K \ge 2 \wedge d_1 > r_1 \wedge d_K \le r_K]$
($0 \le r_1 \le r_K \le R$) under any homogeneous planar Poisson point process of intensity
$\lambda$:
$e^{-\lambda \pi (R^2 - r_K^2 + r_1^2)}
- (1 + \lambda \pi (r_K^2 - r_1^2)) e^{-\lambda \pi R^2}$. -/
theorem probReal_ge_two_and_joint_annulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam r₁ rK R : ℝ}
    (hlam : 0 ≤ lam) (hr₁ : 0 ≤ r₁) (h1K : r₁ ≤ rK) (hKR : rK ≤ R)
    (s₁ : EuclideanSpace ℝ (Fin 2))
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    P.real {ω | 2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (diskSet s₁ r₁) = 0 ∧
      Φ ω (annulusSet s₁ rK R) = 0} =
      Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2 + r₁ ^ 2))) -
        (1 + lam * Real.pi * (rK ^ 2 - r₁ ^ 2)) * Real.exp (-(lam * Real.pi * R ^ 2)) := by
  have hpi := Real.pi_pos
  let _ : IsProbabilityMeasure P := hΦ.isProbabilityMeasure
  let A : Fin 3 → Set (EuclideanSpace ℝ (Fin 2)) :=
    ![diskSet s₁ r₁, annulusSet s₁ r₁ rK, annulusSet s₁ rK R]
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ by
    fin_cases i
    · exact measurableSet_diskSet s₁ r₁
    · exact measurableSet_annulusSet s₁ r₁ rK
    · exact measurableSet_annulusSet s₁ rK R
  have hfin : ∀ i, planarIntensity lam (A i) < ∞ := fun i ↦ by
    fin_cases i
    · exact planarIntensity_diskSet_lt_top hlam hr₁ s₁
    · exact planarIntensity_annulusSet_lt_top hlam hr₁ h1K s₁
    · exact planarIntensity_annulusSet_lt_top hlam (hr₁.trans h1K) hKR s₁
  have hdisj : Pairwise (Disjoint on A) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change Disjoint (Metric.closedBall s₁ r₁) (Metric.closedBall s₁ rK \ Metric.closedBall s₁ r₁)
      exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1
    · change Disjoint (Metric.closedBall s₁ r₁) (Metric.closedBall s₁ R \ Metric.closedBall s₁ rK)
      exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦
        hx2.2 (Metric.closedBall_subset_closedBall h1K hx1)
    · change Disjoint (Metric.closedBall s₁ rK \ Metric.closedBall s₁ r₁) (Metric.closedBall s₁ r₁)
      exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2
    · exact absurd rfl hij
    · change Disjoint (Metric.closedBall s₁ rK \ Metric.closedBall s₁ r₁)
        (Metric.closedBall s₁ R \ Metric.closedBall s₁ rK)
      exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.1
    · change Disjoint (Metric.closedBall s₁ R \ Metric.closedBall s₁ rK) (Metric.closedBall s₁ r₁)
      exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦
        hx1.2 (Metric.closedBall_subset_closedBall h1K hx2)
    · change Disjoint (Metric.closedBall s₁ R \ Metric.closedBall s₁ rK)
        (Metric.closedBall s₁ rK \ Metric.closedBall s₁ r₁)
      exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.1
    · exact absurd rfl hij
  have hind := hΦ.iIndepFun hA hfin hdisj
  let S : Fin 3 → Set ℝ≥0∞ := ![{0}, {x | 2 ≤ ⌊x.toNNReal⌋₊}, {0}]
  have hS : ∀ i, MeasurableSet (S i) := fun i ↦ by
    fin_cases i
    · exact measurableSet_singleton 0
    · exact measurableSet_ennreal_floor_ge_two
    · exact measurableSet_singleton 0
  have hpart1 : diskSet s₁ r₁ ∪ annulusSet s₁ r₁ rK = diskSet s₁ rK := by
    rw [diskSet_def, annulusSet_def, diskSet_def]
    exact Set.union_sdiff_cancel (Metric.closedBall_subset_closedBall h1K)
  have hpart : diskSet s₁ r₁ ∪ annulusSet s₁ r₁ rK ∪ annulusSet s₁ rK R = diskSet s₁ R := by
    rw [hpart1, diskSet_def, annulusSet_def, diskSet_def]
    exact Set.union_sdiff_cancel (Metric.closedBall_subset_closedBall hKR)
  have h1 := hΦ.ae_exists_eq_natCast (hA 0) (hfin 0)
  have h2 := hΦ.ae_exists_eq_natCast (hA 1) (hfin 1)
  have h3 := hΦ.ae_exists_eq_natCast (hA 2) (hfin 2)
  have hae : {ω | 2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (diskSet s₁ r₁) = 0 ∧
      Φ ω (annulusSet s₁ rK R) = 0} =ᵐ[P]
      ⋂ i : Fin 3, (fun ω ↦ Φ ω (A i)) ⁻¹' S i := by
    filter_upwards [h1, h2, h3] with ω ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ ⟨n₃, hn₃⟩
    have hn₁' : Φ ω (diskSet s₁ r₁) = n₁ := hn₁
    have hn₂' : Φ ω (annulusSet s₁ r₁ rK) = n₂ := hn₂
    have hn₃' : Φ ω (annulusSet s₁ rK R) = n₃ := hn₃
    have hsum : diskCount Φ s₁ R ω = n₁ + n₂ + n₃ := by
      have hd12 : Disjoint (diskSet s₁ r₁ ∪ annulusSet s₁ r₁ rK) (annulusSet s₁ rK R) := by
        rw [hpart1]
        exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1
      have hd01 : Disjoint (diskSet s₁ r₁) (annulusSet s₁ r₁ rK) :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1
      rw [diskCount_def, ← hpart, measure_union hd12 (hA 2), measure_union hd01 (hA 1),
        hn₁', hn₂', hn₃',
        ENNReal.toNNReal_add
          (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n₁, ENNReal.natCast_ne_top n₂⟩)
          (ENNReal.natCast_ne_top n₃),
        ENNReal.toNNReal_add (ENNReal.natCast_ne_top n₁) (ENNReal.natCast_ne_top n₂),
        ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast,
        ← Nat.cast_add, ← Nat.cast_add, Nat.floor_natCast]
    simp only [Set.mem_iInter, Set.mem_preimage]
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, IsEmpty.forall_iff]
    change (2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (diskSet s₁ r₁) = 0 ∧
        Φ ω (annulusSet s₁ rK R) = 0) ↔
      (Φ ω (diskSet s₁ r₁) = 0 ∧ 2 ≤ ⌊(Φ ω (annulusSet s₁ r₁ rK)).toNNReal⌋₊ ∧
        Φ ω (annulusSet s₁ rK R) = 0 ∧ True)
    rw [hsum, hn₁', hn₂', hn₃', ENNReal.toNNReal_natCast, Nat.floor_natCast]
    have hn1_zero : ((n₁ : ℝ≥0∞) = 0) ↔ n₁ = 0 := Nat.cast_eq_zero
    have hn3_zero : ((n₃ : ℝ≥0∞) = 0) ↔ n₃ = 0 := Nat.cast_eq_zero
    rw [hn1_zero, hn3_zero]
    constructor
    · rintro ⟨hk, rfl, rfl⟩
      exact ⟨rfl, by omega, rfl, trivial⟩
    · rintro ⟨rfl, hk, rfl, _⟩
      exact ⟨by omega, rfl, rfl⟩
  have hprod : P (⋂ i : Fin 3, (fun ω ↦ Φ ω (A i)) ⁻¹' S i) =
      ∏ i : Fin 3, P ((fun ω ↦ Φ ω (A i)) ⁻¹' S i) :=
    hind.meas_iInter fun i ↦ ⟨S i, hS i, rfl⟩
  have hpre0 : (fun ω ↦ Φ ω (A 0)) ⁻¹' S 0 = {ω | Φ ω (diskSet s₁ r₁) = 0} := rfl
  have hpre1 : (fun ω ↦ Φ ω (A 1)) ⁻¹' S 1 =
      {ω | 2 ≤ ⌊(Φ ω (annulusSet s₁ r₁ rK)).toNNReal⌋₊} := rfl
  have hpre2 : (fun ω ↦ Φ ω (A 2)) ⁻¹' S 2 = {ω | Φ ω (annulusSet s₁ rK R) = 0} := rfl
  have hdiff0 : 0 ≤ lam * Real.pi * (rK ^ 2 - r₁ ^ 2) :=
    mul_nonneg (mul_nonneg hlam hpi.le) (by nlinarith)
  have hdiff1 : 0 ≤ lam * Real.pi * (R ^ 2 - rK ^ 2) :=
    mul_nonneg (mul_nonneg hlam hpi.le) (by nlinarith)
  rw [measureReal_congr hae, measureReal_def, hprod, Fin.prod_univ_three,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, ← measureReal_def,
    hpre0, hpre1, hpre2,
    probReal_eq_zero_of_intensity (by positivity) (measurableSet_diskSet s₁ r₁)
      (planarIntensity_diskSet hlam hr₁ s₁) hΦ,
    probReal_ge_two_of_intensity hdiff0 (measurableSet_annulusSet s₁ r₁ rK)
      (planarIntensity_annulusSet hlam hr₁ h1K s₁) hΦ,
    probReal_eq_zero_of_intensity hdiff1 (measurableSet_annulusSet s₁ rK R)
      (planarIntensity_annulusSet hlam (hr₁.trans h1K) hKR s₁) hΦ]
  have hexp1 : Real.exp (-(lam * Real.pi * r₁ ^ 2)) *
      Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2))) =
      Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2 + r₁ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(lam * Real.pi * r₁ ^ 2)) *
      Real.exp (-(lam * Real.pi * (rK ^ 2 - r₁ ^ 2))) *
      Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2))) =
      Real.exp (-(lam * Real.pi * R ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (-(lam * Real.pi * r₁ ^ 2)) *
        (1 - (1 + lam * Real.pi * (rK ^ 2 - r₁ ^ 2)) *
          Real.exp (-(lam * Real.pi * (rK ^ 2 - r₁ ^ 2)))) *
        Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2)))
      = Real.exp (-(lam * Real.pi * r₁ ^ 2)) *
          Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2))) -
        (1 + lam * Real.pi * (rK ^ 2 - r₁ ^ 2)) *
          (Real.exp (-(lam * Real.pi * r₁ ^ 2)) *
            Real.exp (-(lam * Real.pi * (rK ^ 2 - r₁ ^ 2))) *
            Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2)))) := by ring
    _ = Real.exp (-(lam * Real.pi * (R ^ 2 - rK ^ 2 + r₁ ^ 2))) -
          (1 + lam * Real.pi * (rK ^ 2 - r₁ ^ 2)) * Real.exp (-(lam * Real.pi * R ^ 2)) := by
        rw [hexp1, hexp2]

/-- Repaired conditional CDF of the farthest transmitter distance $d_K$ given $K \ge 2$ on
$[0, R]$. -/
def farthestDistCondCDF (lam R r : ℝ) : ℝ :=
  (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) -
    (1 + lam * Real.pi * r ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))

/-- Definitional equation for `farthestDistCondCDF`. -/
lemma farthestDistCondCDF_def (lam R r : ℝ) :
    farthestDistCondCDF lam R r =
      (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) -
        (1 + lam * Real.pi * r ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) := rfl

/-- Repaired conditional PDF of the farthest transmitter distance $d_K$ given $K \ge 2$,
supported on $[0, R]$. -/
def farthestDistCondPDF (lam R r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ R then
    (2 * lam * Real.pi * r *
      (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) -
        Real.exp (-(lam * Real.pi * R ^ 2)))) /
      (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
  else 0

/-- Definitional equation for `farthestDistCondPDF`. -/
lemma farthestDistCondPDF_def (lam R r : ℝ) :
    farthestDistCondPDF lam R r =
      if 0 ≤ r ∧ r ≤ R then
        (2 * lam * Real.pi * r *
          (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) -
            Real.exp (-(lam * Real.pi * R ^ 2)))) /
          (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
      else 0 := rfl

/-- Repaired conditional CDF of the nearest transmitter distance $d_1$ given $K \ge 2$ on
$[0, R]$. -/
def nearestDistCondCDF (lam R r : ℝ) : ℝ :=
  1 - (Real.exp (-(lam * Real.pi * r ^ 2)) -
    (1 + lam * Real.pi * (R ^ 2 - r ^ 2)) * Real.exp (-(lam * Real.pi * R ^ 2))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))

/-- Definitional equation for `nearestDistCondCDF`. -/
lemma nearestDistCondCDF_def (lam R r : ℝ) :
    nearestDistCondCDF lam R r =
      1 - (Real.exp (-(lam * Real.pi * r ^ 2)) -
        (1 + lam * Real.pi * (R ^ 2 - r ^ 2)) * Real.exp (-(lam * Real.pi * R ^ 2))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) := rfl

/-- Repaired conditional PDF of the nearest transmitter distance $d_1$ given $K \ge 2$,
supported on $[0, R]$. -/
def nearestDistCondPDF (lam R r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ R then
    (2 * lam * Real.pi * r *
      (Real.exp (-(lam * Real.pi * r ^ 2)) - Real.exp (-(lam * Real.pi * R ^ 2)))) /
      (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
  else 0

/-- Definitional equation for `nearestDistCondPDF`. -/
lemma nearestDistCondPDF_def (lam R r : ℝ) :
    nearestDistCondPDF lam R r =
      if 0 ≤ r ∧ r ≤ R then
        (2 * lam * Real.pi * r *
          (Real.exp (-(lam * Real.pi * r ^ 2)) - Real.exp (-(lam * Real.pi * R ^ 2)))) /
          (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
      else 0 := rfl

/-- Literal expression for $f_{d_K}(r)$ printed in Section III (`\eqref{e9}`). -/
def paperFarthestDistPDF (lam R r : ℝ) : ℝ :=
  (2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2)))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))

/-- Definitional equation for `paperFarthestDistPDF`. -/
lemma paperFarthestDistPDF_def (lam R r : ℝ) :
    paperFarthestDistPDF lam R r =
      (2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2)))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) := rfl

/-- Literal expression for $f_{d_1}(r)$ printed in Section III (`\eqref{e10}`). -/
def paperNearestDistPDF (lam R r : ℝ) : ℝ :=
  (2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi * r ^ 2))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))

/-- Definitional equation for `paperNearestDistPDF`. -/
lemma paperNearestDistPDF_def (lam R r : ℝ) :
    paperNearestDistPDF lam R r =
      (2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi * r ^ 2))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) := rfl

/-- Identification of `farthestDistCondCDF lam R r` with $\mathbb{P}[K \ge 2 \wedge d_K \le r] /
\mathbb{P}[K \ge 2]$ for $0 \le r \le R$. -/
theorem farthestDistCondCDF_eq_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam r R : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hrR : r ≤ R) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    farthestDistCondCDF lam R r =
      P.real {ω | 2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (annulusSet s₁ r R) = 0} /
        P.real {ω | 2 ≤ diskCount Φ s₁ R ω} := by
  rw [farthestDistCondCDF_def, probReal_ge_two_and_allPointsInside hlam hr hrR s₁ hΦ,
    probReal_diskCount_ge_two hlam (hr.trans hrR) s₁ hΦ]

/-- Identification of `nearestDistCondCDF lam R r` with $1 - \mathbb{P}[K \ge 2 \wedge d_1 > r] /
\mathbb{P}[K \ge 2]$ for $0 \le r \le R$. -/
theorem nearestDistCondCDF_eq_one_sub_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Φ : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam r R : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hrR : r ≤ R) (s₁ : EuclideanSpace ℝ (Fin 2))
    (hΦ : IsPoissonRandomMeasure P Φ (planarIntensity lam)) :
    nearestDistCondCDF lam R r =
      1 - P.real {ω | 2 ≤ diskCount Φ s₁ R ω ∧ Φ ω (diskSet s₁ r) = 0} /
        P.real {ω | 2 ≤ diskCount Φ s₁ R ω} := by
  rw [nearestDistCondCDF_def, probReal_ge_two_and_noPointsInside hlam hr hrR s₁ hΦ,
    probReal_diskCount_ge_two hlam (hr.trans hrR) s₁ hΦ]

/-- Derivative of `farthestDistCondCDF lam R` at `r : ℝ`, matching `farthestDistCondPDF lam R r`
on `[0, R]`. -/
theorem hasDerivAt_farthestDistCondCDF (lam R r : ℝ) :
    HasDerivAt (farthestDistCondCDF lam R)
      ((2 * lam * Real.pi * r *
        (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) -
          Real.exp (-(lam * Real.pi * R ^ 2)))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))) r := by
  have hd_inner : HasDerivAt (fun x : ℝ ↦ -(lam * Real.pi * (R ^ 2 - x ^ 2)))
      (2 * lam * Real.pi * r) r := by
    convert (((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul (lam * Real.pi)).neg using 1
    ring
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam * Real.pi * (R ^ 2 - x ^ 2))))
      (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) * (2 * lam * Real.pi * r)) r :=
    hd_inner.exp
  have hd_lin : HasDerivAt (fun x : ℝ ↦ (1 + lam * Real.pi * x ^ 2) *
      Real.exp (-(lam * Real.pi * R ^ 2)))
      ((2 * lam * Real.pi * r) * Real.exp (-(lam * Real.pi * R ^ 2))) r := by
    convert (((hasDerivAt_pow 2 r).const_mul (lam * Real.pi)).const_add 1).mul_const
      (Real.exp (-(lam * Real.pi * R ^ 2))) using 1
    ring
  convert (hd_exp.sub hd_lin).div_const
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) using 1
  · ext x; dsimp [farthestDistCondCDF]
  · ring

/-- Derivative of `nearestDistCondCDF lam R` at `r : ℝ`, matching `nearestDistCondPDF lam R r`
on `[0, R]`. -/
theorem hasDerivAt_nearestDistCondCDF (lam R r : ℝ) :
    HasDerivAt (nearestDistCondCDF lam R)
      ((2 * lam * Real.pi * r *
        (Real.exp (-(lam * Real.pi * r ^ 2)) - Real.exp (-(lam * Real.pi * R ^ 2)))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))) r := by
  have hd_inner : HasDerivAt (fun x : ℝ ↦ -(lam * Real.pi * x ^ 2))
      (-(2 * lam * Real.pi * r)) r := by
    convert ((hasDerivAt_pow 2 r).const_mul (lam * Real.pi)).neg using 1
    ring
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam * Real.pi * x ^ 2)))
      (Real.exp (-(lam * Real.pi * r ^ 2)) * (-(2 * lam * Real.pi * r))) r :=
    hd_inner.exp
  have hd_lin : HasDerivAt (fun x : ℝ ↦ (1 + lam * Real.pi * (R ^ 2 - x ^ 2)) *
      Real.exp (-(lam * Real.pi * R ^ 2)))
      ((-(2 * lam * Real.pi * r)) * Real.exp (-(lam * Real.pi * R ^ 2))) r := by
    convert ((((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul (lam * Real.pi)).const_add
      1).mul_const (Real.exp (-(lam * Real.pi * R ^ 2))) using 1
    ring
  convert ((hd_exp.sub hd_lin).div_const
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))).const_sub 1 using 1
  · ext x; dsimp [nearestDistCondCDF]
  · ring

/-- The repaired conditional PDF of $d_K$ given $K \ge 2$ is nonnegative everywhere. -/
theorem farthestDistCondPDF_nonneg {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) (r : ℝ) :
    0 ≤ farthestDistCondPDF lam R r := by
  have hpi := Real.pi_pos
  rw [farthestDistCondPDF_def]
  split_ifs with hr
  · have hden : 0 < 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) :=
      probReal_diskCount_ge_two_pos hlam hR
    have hexp : Real.exp (-(lam * Real.pi * R ^ 2)) ≤
        Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ lam * Real.pi * r ^ 2 := by positivity
      linarith
    have hpre : 0 ≤ 2 * lam * Real.pi * r := by
      have := hr.1; positivity
    exact div_nonneg (mul_nonneg hpre (sub_nonneg.mpr hexp)) hden.le
  · exact le_rfl

/-- The repaired conditional PDF of $d_1$ given $K \ge 2$ is nonnegative everywhere. -/
theorem nearestDistCondPDF_nonneg {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) (r : ℝ) :
    0 ≤ nearestDistCondPDF lam R r := by
  have hpi := Real.pi_pos
  rw [nearestDistCondPDF_def]
  split_ifs with hr
  · have hden : 0 < 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) :=
      probReal_diskCount_ge_two_pos hlam hR
    have hexp : Real.exp (-(lam * Real.pi * R ^ 2)) ≤ Real.exp (-(lam * Real.pi * r ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have : lam * Real.pi * r ^ 2 ≤ lam * Real.pi * R ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sq_le_sq.mpr (by rw [abs_of_nonneg hr.1, abs_of_pos hR]; exact hr.2)) (by positivity)
      linarith
    have hpre : 0 ≤ 2 * lam * Real.pi * r := by
      have := hr.1; positivity
    exact div_nonneg (mul_nonneg hpre (sub_nonneg.mpr hexp)) hden.le
  · exact le_rfl

/-- The repaired conditional PDF of $d_K$ given $K \ge 2$ integrates to $1$ over $[0, R]$. -/
theorem integral_farthestDistCondPDF {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, farthestDistCondPDF lam R r = 1 := by
  let g : ℝ → ℝ := fun r ↦ (2 * lam * Real.pi * r *
    (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) - Real.exp (-(lam * Real.pi * R ^ 2)))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
  have hcongr : Set.EqOn (farthestDistCondPDF lam R) g (Set.uIcc 0 R) := by
    intro r hr
    rw [Set.uIcc_of_le hR.le] at hr
    simp [farthestDistCondPDF, g, hr.1, hr.2]
  have hcont : Continuous g := by fun_prop
  have hcdf_cont : Continuous (farthestDistCondCDF lam R) := by
    change Continuous (fun r : ℝ ↦
      (Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) -
        (1 + lam * Real.pi * r ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))))
    fun_prop
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcdf_cont.continuousOn
      (fun r _ ↦ hasDerivAt_farthestDistCondCDF lam R r) (hcont.intervalIntegrable 0 R)]
  have hden : 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) ≠ 0 :=
    (probReal_diskCount_ge_two_pos hlam hR).ne'
  simp only [farthestDistCondCDF, sub_self, mul_zero, neg_zero, Real.exp_zero,
    zero_pow two_ne_zero, sub_zero, add_zero, one_mul, zero_div]
  exact div_self hden

/-- The repaired conditional PDF of $d_1$ given $K \ge 2$ integrates to $1$ over $[0, R]$. -/
theorem integral_nearestDistCondPDF {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, nearestDistCondPDF lam R r = 1 := by
  let g : ℝ → ℝ := fun r ↦ (2 * lam * Real.pi * r *
    (Real.exp (-(lam * Real.pi * r ^ 2)) - Real.exp (-(lam * Real.pi * R ^ 2)))) /
    (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)))
  have hcongr : Set.EqOn (nearestDistCondPDF lam R) g (Set.uIcc 0 R) := by
    intro r hr
    rw [Set.uIcc_of_le hR.le] at hr
    simp [nearestDistCondPDF, g, hr.1, hr.2]
  have hcont : Continuous g := by fun_prop
  have hcdf_cont : Continuous (nearestDistCondCDF lam R) := by
    change Continuous (fun r : ℝ ↦
      1 - (Real.exp (-(lam * Real.pi * r ^ 2)) -
        (1 + lam * Real.pi * (R ^ 2 - r ^ 2)) * Real.exp (-(lam * Real.pi * R ^ 2))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))))
    fun_prop
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcdf_cont.continuousOn
      (fun r _ ↦ hasDerivAt_nearestDistCondCDF lam R r) (hcont.intervalIntegrable 0 R)]
  have hden : 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) ≠ 0 :=
    (probReal_diskCount_ge_two_pos hlam hR).ne'
  simp only [nearestDistCondCDF, sub_self, mul_zero, neg_zero, Real.exp_zero,
    zero_pow two_ne_zero, sub_zero, add_zero, one_mul, zero_div, div_self hden]

/-- Exact integral of the literal printed density `paperFarthestDistPDF` (`\eqref{e9}`) over
$[0, R]$. -/
theorem integral_paperFarthestDistPDF_eq {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, paperFarthestDistPDF lam R r =
      (1 - Real.exp (-(lam * Real.pi * R ^ 2))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) := by
  let denom : ℝ := 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam * Real.pi * (R ^ 2 - x ^ 2))) / denom)
        (paperFarthestDistPDF lam R r) r := by
    intro r _
    have hd_inner : HasDerivAt (fun x : ℝ ↦ -(lam * Real.pi * (R ^ 2 - x ^ 2)))
        (2 * lam * Real.pi * r) r := by
      convert (((hasDerivAt_pow 2 r).const_sub (R ^ 2)).const_mul (lam * Real.pi)).neg using 1
      ring
    convert hd_inner.exp.div_const denom using 1
    dsimp [paperFarthestDistPDF, denom]
    ring
  have hcont : Continuous (paperFarthestDistPDF lam R) := by
    change Continuous (fun r : ℝ ↦
      (2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2)))) / denom)
    fun_prop
  have hprim_cont : Continuous (fun x : ℝ ↦
      Real.exp (-(lam * Real.pi * (R ^ 2 - x ^ 2))) / denom) := by
    fun_prop
  have hden : denom ≠ 0 := (probReal_diskCount_ge_two_pos hlam hR).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hprim_cont.continuousOn
    hderiv (hcont.intervalIntegrable 0 R)]
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, zero_pow two_ne_zero, sub_zero]
  dsimp [denom] at hden ⊢
  field_simp [hden]

/-- For all $\lambda > 0$ and $R > 0$, the literal printed density `paperFarthestDistPDF`
(`\eqref{e9}`) integrates over $[0, R]$ to a value strictly greater than $1$. -/
theorem one_lt_integral_paperFarthestDistPDF {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    1 < ∫ r in (0 : ℝ)..R, paperFarthestDistPDF lam R r := by
  rw [integral_paperFarthestDistPDF_eq hlam hR]
  have hpi := Real.pi_pos
  have hden : 0 < 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) :=
    probReal_diskCount_ge_two_pos hlam hR
  have hlt : 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) <
      1 - Real.exp (-(lam * Real.pi * R ^ 2)) := by
    have hexp_pos : 0 < lam * Real.pi * R ^ 2 * Real.exp (-(lam * Real.pi * R ^ 2)) := by
      positivity
    have hmul : (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) =
        Real.exp (-(lam * Real.pi * R ^ 2)) +
          lam * Real.pi * R ^ 2 * Real.exp (-(lam * Real.pi * R ^ 2)) := by ring
    linarith
  exact (one_lt_div hden).mpr hlt

/-- Exact integral of the literal printed density `paperNearestDistPDF` (`\eqref{e10}`) over
$[0, R]$. -/
theorem integral_paperNearestDistPDF_eq {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, paperNearestDistPDF lam R r =
      (1 - Real.exp (-(lam * Real.pi * R ^ 2))) /
        (1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))) := by
  let denom : ℝ := 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-(lam * Real.pi * x ^ 2)) / denom)
        (paperNearestDistPDF lam R r) r := by
    intro r _
    have hd_inner : HasDerivAt (fun x : ℝ ↦ -(lam * Real.pi * x ^ 2))
        (-(2 * lam * Real.pi * r)) r := by
      convert ((hasDerivAt_pow 2 r).const_mul (lam * Real.pi)).neg using 1
      ring
    convert hd_inner.exp.neg.div_const denom using 1
    dsimp [paperNearestDistPDF, denom]
    ring
  have hcont : Continuous (paperNearestDistPDF lam R) := by
    change Continuous (fun r : ℝ ↦
      (2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi * r ^ 2))) / denom)
    fun_prop
  have hprim_cont : Continuous (fun x : ℝ ↦ -Real.exp (-(lam * Real.pi * x ^ 2)) / denom) := by
    fun_prop
  have hden : denom ≠ 0 := (probReal_diskCount_ge_two_pos hlam hR).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hprim_cont.continuousOn
    hderiv (hcont.intervalIntegrable 0 R)]
  simp only [zero_pow two_ne_zero, mul_zero, neg_zero, Real.exp_zero]
  dsimp [denom] at hden ⊢
  field_simp [hden]
  ring

/-- For all $\lambda > 0$ and $R > 0$, the literal printed density `paperNearestDistPDF`
(`\eqref{e10}`) integrates over $[0, R]$ to a value strictly greater than $1$. -/
theorem one_lt_integral_paperNearestDistPDF {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    1 < ∫ r in (0 : ℝ)..R, paperNearestDistPDF lam R r := by
  rw [integral_paperNearestDistPDF_eq hlam hR]
  have hpi := Real.pi_pos
  have hden : 0 < 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) :=
    probReal_diskCount_ge_two_pos hlam hR
  have hlt : 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) <
      1 - Real.exp (-(lam * Real.pi * R ^ 2)) := by
    have hexp_pos : 0 < lam * Real.pi * R ^ 2 * Real.exp (-(lam * Real.pi * R ^ 2)) := by
      positivity
    have hmul : (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2)) =
        Real.exp (-(lam * Real.pi * R ^ 2)) +
          lam * Real.pi * R ^ 2 * Real.exp (-(lam * Real.pi * R ^ 2)) := by ring
    linarith
  exact (one_lt_div hden).mpr hlt

/-- For all $\lambda > 0$ and $R > 0$, omitting the support cutoff $r \le R$ in
`paperFarthestDistPDF` (`\eqref{e9}`) makes it non-integrable on $(0, \infty)$ (in fact bounded
below by a positive constant on $(R, \infty)$). -/
theorem not_integrableOn_paperFarthestDistPDF {lam R : ℝ} (hlam : 0 < lam) (hR : 0 < R) :
    ¬ IntegrableOn (paperFarthestDistPDF lam R) (Set.Ioi 0) := by
  intro hint
  have hpi := Real.pi_pos
  let denom : ℝ := 1 - (1 + lam * Real.pi * R ^ 2) * Real.exp (-(lam * Real.pi * R ^ 2))
  have hden : 0 < denom := probReal_diskCount_ge_two_pos hlam hR
  let c : ℝ := (2 * lam * Real.pi * R) / denom
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hint_R : IntegrableOn (paperFarthestDistPDF lam R) (Set.Ioi R) :=
    hint.mono_set (Set.Ioi_subset_Ioi hR.le)
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioi R) := by
    refine hint_R.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Set.mem_Ioi] at hr
    have hr0 : 0 < r := hR.trans hr
    have hexp_ge : 1 ≤ Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) := by
      apply Real.one_le_exp
      have hsq : R ^ 2 ≤ r ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hR, abs_of_pos hr0]; exact hr.le)
      have hpos : 0 ≤ lam * Real.pi * (r ^ 2 - R ^ 2) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
      linarith
    have hnum_ge : 2 * lam * Real.pi * R ≤
        2 * lam * Real.pi * r * Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) := by
      calc 2 * lam * Real.pi * R
          ≤ 2 * lam * Real.pi * r := mul_le_mul_of_nonneg_left hr.le (by positivity)
        _ = (2 * lam * Real.pi * r) * 1 := (mul_one _).symm
        _ ≤ (2 * lam * Real.pi * r) * Real.exp (-(lam * Real.pi * (R ^ 2 - r ^ 2))) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
    have hpdf_ge : c ≤ paperFarthestDistPDF lam R r :=
      div_le_div_of_nonneg_right hnum_ge hden.le
    rw [Real.norm_of_nonneg hc_pos.le]
    exact hpdf_ge
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with hc0 | hvol
  · exact hc_pos.ne' (eNorm_eq_zero.mp hc0)
  · simp [Real.volume_Ioi] at hvol

end Papers.arxiv_2501_10743
