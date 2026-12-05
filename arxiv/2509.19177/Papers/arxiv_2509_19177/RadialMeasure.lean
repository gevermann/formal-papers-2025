module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4 under Apache-2.0 (see formalization.yaml); no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.CapVolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Radial and Negatively Skewed Cone Integration on Euclidean Space

This module develops exact polar-coordinate pushforward identities, radial integration formulas, and
negatively skewed cone volume and integration identities on `EuclideanSpace ℝ (Fin d)` for `0 < d`,
reusing canonical `Metric.unitBallVolume` and `Metric.unitSphereArea` from
`PaperLib.Geometry.Sphere.CapVolume` and `Submodule.reflection` from Mathlib.

## Main declarations

- `radialWeight`, `map_norm_volume_eq`: radial density `r ↦ Metric.unitSphereArea d * r ^ (d - 1)`
  on `(0, ∞)` and the pushforward identity
  `Measure.map norm volume = volume.withDensity (radialWeight d)`.
- `integrable_comp_norm_iff`, `integrableOn_comp_norm_iff`, `integral_comp_norm_eq`,
  `setIntegral_comp_norm`: radial integrability equivalences and polar-coordinate Bochner integral
  formulas on `EuclideanSpace ℝ (Fin d)`.
- `setIntegral_annulus_comp_norm`, `setIntegral_ball_comp_norm`,
  `setIntegral_complBall_comp_norm`: radial integration formulas on annuli, balls, and ball
  complements.
- `negCone`, `negConeVolRatio`, `negConeVolRatio_pos`, `negConeVolRatio_le_one`: negatively skewed
  cone `{u | ⟪x, u⟫ ≤ -ζ * ‖x‖ * ‖u‖}` and its unit-ball volume fraction.
- `exists_linearIsometryEquiv_unitVec`, `volume_negCone_inter_ball`: orthogonal reflections mapping
  unit vectors to unit vectors and rotational invariance of cone-ball intersections.
- `map_norm_restrict_negCone_eq`, `integrableOn_negCone_comp_norm_iff`,
  `setIntegral_negCone_comp_norm`, `setIntegral_negCone_eq_radial`: normalized pushforward measure
  identity for `negCone x ζ` and radial integration over cone intersections.

## Source correspondence

- `GeneralArxiv.tex` (`arXiv:2509.19177v1`), Section 4 (Example 2):
  polar-coordinate integration over balls, annuli, and ball complements with spherical surface
  measure `S(d)` (`Metric.unitSphereArea d`) and negatively skewed cone restrictions.
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure ENNReal Real Metric Set
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2509_19177

/-! ### Unit-Ball Volume Formula and Radial Pushforward -/

private lemma volume_ball_eq_unitBallVolume {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Metric.unitBallVolume d * r ^ d) := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hpi : Real.sqrt Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) d,
      ← Real.rpow_mul Real.pi_pos.le, show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring]
  rw [EuclideanSpace.volume_ball (Fin d) x r, Fintype.card_fin, hpi, ← Metric.unitBallVolume_def,
    ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr d), mul_comm]

/-- Radial weight `r ↦ Metric.unitSphereArea d * r ^ (d - 1)` on `(0, ∞)`, extended by `0` on
`(-∞, 0]`. -/
def radialWeight (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  if 0 < r then ENNReal.ofReal (Metric.unitSphereArea d * r ^ (d - 1)) else 0

/-- Definitional unfolding of `radialWeight`. -/
theorem radialWeight_def (d : ℕ) (r : ℝ) :
    radialWeight d r =
      if 0 < r then ENNReal.ofReal (Metric.unitSphereArea d * r ^ (d - 1)) else 0 :=
  rfl

/-- Evaluation of `radialWeight` at a strictly positive radius `r > 0`. -/
@[simp]
theorem radialWeight_of_pos {d : ℕ} {r : ℝ} (hr : 0 < r) :
    radialWeight d r = ENNReal.ofReal (Metric.unitSphereArea d * r ^ (d - 1)) := by
  rw [radialWeight_def, ite_eq_left_iff]
  exact fun h ↦ (h hr).elim

/-- Evaluation of `radialWeight` on `(-∞, 0]`. -/
@[simp]
theorem radialWeight_of_nonpos {d : ℕ} {r : ℝ} (hr : r ≤ 0) :
    radialWeight d r = 0 := by
  rw [radialWeight_def, ite_eq_right_iff]
  exact fun h ↦ (not_lt.mpr hr h).elim

/-- Measurability of `radialWeight d`. -/
@[fun_prop]
theorem measurable_radialWeight (d : ℕ) : Measurable (radialWeight d) := by
  have hfun : radialWeight d =
      Set.piecewise (Set.Ioi 0)
        (fun r ↦ ENNReal.ofReal (Metric.unitSphereArea d * r ^ (d - 1))) (fun _ ↦ 0) := by
    ext r
    rfl
  rw [hfun]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma measure_eq_of_Iio {μ ν : Measure ℝ}
    (hfin : ∀ n : ℕ, μ (Set.Iio (n : ℝ)) ≠ ⊤)
    (h : ∀ r : ℝ, μ (Set.Iio r) = ν (Set.Iio r)) : μ = ν := by
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iio)
    (fun n : ℕ ↦ Set.Iio (n : ℝ))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ))
    isPiSystem_Iio
    (Set.iUnion_eq_univ_iff.mpr fun x ↦ exists_nat_gt x)
    (fun n ↦ ⟨n, rfl⟩)
    hfin
    (by rintro _ ⟨r, rfl⟩; exact h r)

private lemma withDensity_radialWeight_Iio {d : ℕ} (hd : 0 < d) (r : ℝ) :
    (volume.withDensity (radialWeight d)) (Set.Iio r) =
      if 0 < r then ENNReal.ofReal (Metric.unitBallVolume d * r ^ d) else 0 := by
  rw [withDensity_apply (radialWeight d) measurableSet_Iio]
  split_ifs with hr
  · have hind : radialWeight d =
        (Set.Ioi (0 : ℝ)).indicator
          (fun t ↦ ENNReal.ofReal (Metric.unitSphereArea d * t ^ (d - 1))) := by
      ext t
      by_cases ht : 0 < t
      · simp [ht]
      · simp [ht, not_lt.mp ht]
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      Set.Ioi_inter_Iio, restrict_congr_set Ioo_ae_eq_Ioc]
    have hint :
        IntervalIntegrable (fun t : ℝ ↦ Metric.unitSphereArea d * t ^ (d - 1)) volume 0 r :=
      Continuous.intervalIntegrable (by fun_prop) 0 r
    have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 r),
        0 ≤ Metric.unitSphereArea d * t ^ (d - 1) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (Metric.unitSphereArea_nonneg d) (pow_nonneg ht.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 hnn,
      ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul, integral_pow]
    have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel hd
    have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
    have hcast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
      rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
    rw [hd1, zero_pow hd.ne', sub_zero, hcast, Metric.unitSphereArea_def]
    congr 1
    field_simp
  · have hzero : ∀ t ∈ Set.Iio r, radialWeight d t = 0 := by
      intro t ht
      exact radialWeight_of_nonpos ((lt_of_lt_of_le ht (not_lt.mp hr)).le)
    rw [setLIntegral_congr_fun measurableSet_Iio hzero, lintegral_zero]

private lemma preimage_norm_Iio {d : ℕ} (r : ℝ) :
    (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' Set.Iio r = Metric.ball 0 r := by
  ext u
  simp [Metric.mem_ball, dist_zero_right]

/-- The pushforward of Lebesgue measure on `EuclideanSpace ℝ (Fin d)` (`0 < d`) under the Euclidean
norm equals `volume.withDensity (radialWeight d)`. -/
theorem map_norm_volume_eq {d : ℕ} (hd : 0 < d) :
    Measure.map (norm : EuclideanSpace ℝ (Fin d) → ℝ) volume =
      volume.withDensity (radialWeight d) := by
  refine measure_eq_of_Iio (fun n ↦ ?_) (fun r ↦ ?_)
  · rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio, preimage_norm_Iio]
    exact measure_ball_lt_top.ne
  · rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio, preimage_norm_Iio,
      withDensity_radialWeight_Iio hd r]
    split_ifs with hr
    · exact volume_ball_eq_unitBallVolume hd 0 hr.le
    · rw [Metric.ball_eq_empty.mpr (not_lt.mp hr), measure_empty]

/-! ### Radial Integrability and Polar-Coordinate Integral Formulas -/

/-- Polar-coordinate integrability equivalence on `EuclideanSpace ℝ (Fin d)` (`0 < d`):
`u ↦ g ‖u‖` is integrable iff `r ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • g r` is integrable on
`(0, ∞)`. -/
theorem integrable_comp_norm_iff {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖) volume ↔
      IntegrableOn (fun r : ℝ ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • g r)
        (Set.Ioi 0) volume := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hbase := integrable_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (f := g)
  simp only [finrank_euclideanSpace_fin] at hbase
  rw [hbase]
  have hc : Metric.unitSphereArea d ≠ 0 := (Metric.unitSphereArea_pos hd).ne'
  simp_rw [← smul_smul]
  refine ⟨fun h ↦ h.smul (Metric.unitSphereArea d), fun h ↦ ?_⟩
  exact IntegrableOn.congr_fun (h.smul (Metric.unitSphereArea d)⁻¹)
    (fun r _ ↦ by simp [smul_smul, hc]) measurableSet_Ioi

/-- Polar-coordinate integrability equivalence on radial preimages `norm ⁻¹' I`. -/
theorem integrableOn_comp_norm_iff {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F)
    {I : Set ℝ} (hI : MeasurableSet I) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖)
        ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I) volume ↔
      IntegrableOn (fun r : ℝ ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • g r)
        (I ∩ Set.Ioi 0) volume := by
  have hpre : MeasurableSet ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I) :=
    continuous_norm.measurable hI
  rw [← integrable_indicator_iff hpre]
  have hind1 : ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I).indicator
      (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖) =
      fun u ↦ (I.indicator g) ‖u‖ := rfl
  rw [hind1, integrable_comp_norm_iff hd (I.indicator g)]
  have hind2 : (fun r : ℝ ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • I.indicator g r) =
      I.indicator (fun r ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • g r) := by
    ext r
    simp [Set.indicator_smul_apply]
  rw [hind2, ← integrable_indicator_iff measurableSet_Ioi, Set.indicator_indicator,
    integrable_indicator_iff (measurableSet_Ioi.inter hI), Set.inter_comm I (Set.Ioi 0)]

/-- Polar-coordinate Bochner integral formula on `EuclideanSpace ℝ (Fin d)` (`0 < d`). -/
theorem integral_comp_norm_eq {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    ∫ u : EuclideanSpace ℝ (Fin d), g ‖u‖ ∂volume =
      ∫ r in Set.Ioi (0 : ℝ), (Metric.unitSphereArea d * r ^ (d - 1)) • g r ∂volume := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hbase := integral_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin d))) g
  simp only [finrank_euclideanSpace_fin] at hbase
  rw [hbase, Metric.volume_real_unitBall_euclideanSpace d, ← Nat.cast_smul_eq_nsmul ℝ d, smul_smul,
    ← Metric.unitSphereArea_def, ← integral_smul]
  simp_rw [smul_smul]

/-- Polar-coordinate Bochner set-integral formula on radial preimages `norm ⁻¹' I`. -/
theorem setIntegral_comp_norm {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F)
    {I : Set ℝ} (hI : MeasurableSet I) :
    ∫ u in (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I, g ‖u‖ ∂volume =
      ∫ r in I ∩ Set.Ioi 0, (Metric.unitSphereArea d * r ^ (d - 1)) • g r ∂volume := by
  have hpre : MeasurableSet ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I) :=
    continuous_norm.measurable hI
  rw [← integral_indicator hpre]
  have hind1 : ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I).indicator
      (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖) =
      fun u ↦ (I.indicator g) ‖u‖ := rfl
  rw [hind1, integral_comp_norm_eq hd (I.indicator g)]
  have hind2 : (fun r : ℝ ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • I.indicator g r) =
      I.indicator (fun r ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • g r) := by
    ext r
    simp [Set.indicator_smul_apply]
  rw [hind2, ← integral_indicator measurableSet_Ioi, Set.indicator_indicator,
    integral_indicator (measurableSet_Ioi.inter hI), Set.inter_comm I (Set.Ioi 0)]

private lemma Ico_inter_Ioi_ae_eq_Ioc {a b : ℝ} (ha : 0 ≤ a) :
    (Set.Ico a b ∩ Set.Ioi 0 : Set ℝ) =ᵐ[volume] Set.Ioc a b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hinter : (Set.Ico (0 : ℝ) b ∩ Set.Ioi 0 : Set ℝ) = Set.Ioo 0 b := by
      ext r
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioi, Set.mem_Ioo]
      exact ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩⟩
    rw [hinter]
    exact Ioo_ae_eq_Ioc
  · have hinter : (Set.Ico a b ∩ Set.Ioi 0 : Set ℝ) = Set.Ico a b :=
      Set.inter_eq_left.mpr fun _ hr ↦ ha_pos.trans_le hr.1
    rw [hinter]
    exact Ico_ae_eq_Ioc

/-- Polar-coordinate integral of a radial function over the half-open annulus
`{u | a ≤ ‖u‖ ∧ ‖u‖ < b}` (`0 ≤ a ≤ b`). -/
theorem setIntegral_annulus_comp_norm {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ u in {u : EuclideanSpace ℝ (Fin d) | a ≤ ‖u‖ ∧ ‖u‖ < b}, g ‖u‖ ∂volume =
      ∫ r in a..b, (Metric.unitSphereArea d * r ^ (d - 1)) • g r := by
  have hset : {u : EuclideanSpace ℝ (Fin d) | a ≤ ‖u‖ ∧ ‖u‖ < b} =
      (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' Set.Ico a b := by
    ext u
    simp [Set.mem_Ico]
  rw [hset, setIntegral_comp_norm hd g measurableSet_Ico,
    setIntegral_congr_set (Ico_inter_Ioi_ae_eq_Ioc ha),
    ← intervalIntegral.integral_of_le hab]

/-- Radial integrability equivalence on the half-open annulus `{u | a ≤ ‖u‖ ∧ ‖u‖ < b}`
(`0 ≤ a ≤ b`). -/
theorem integrableOn_annulus_comp_norm_iff {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖)
        {u : EuclideanSpace ℝ (Fin d) | a ≤ ‖u‖ ∧ ‖u‖ < b} volume ↔
      IntervalIntegrable (fun r : ℝ ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • g r)
        volume a b := by
  have hset : {u : EuclideanSpace ℝ (Fin d) | a ≤ ‖u‖ ∧ ‖u‖ < b} =
      (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' Set.Ico a b := by
    ext u
    simp [Set.mem_Ico]
  rw [hset, integrableOn_comp_norm_iff hd g measurableSet_Ico,
    integrableOn_congr_set_ae (Ico_inter_Ioi_ae_eq_Ioc ha),
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]

/-- Polar-coordinate integral of a radial function over the open ball `Metric.ball 0 b`
(`0 ≤ b`). -/
theorem setIntegral_ball_comp_norm {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F)
    {b : ℝ} (hb : 0 ≤ b) :
    ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) b, g ‖u‖ ∂volume =
      ∫ r in (0 : ℝ)..b, (Metric.unitSphereArea d * r ^ (d - 1)) • g r := by
  rw [← preimage_norm_Iio b, setIntegral_comp_norm hd g measurableSet_Iio]
  have hinter : Set.Iio b ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 b := by
    ext r
    simp [and_comm]
  rw [hinter, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hb]

/-- Radial integrability equivalence on the open ball `Metric.ball 0 b` (`0 ≤ b`). -/
theorem integrableOn_ball_comp_norm_iff {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F)
    {b : ℝ} (hb : 0 ≤ b) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) b) volume ↔
      IntervalIntegrable (fun r : ℝ ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • g r)
        volume 0 b := by
  rw [← preimage_norm_Iio b, integrableOn_comp_norm_iff hd g measurableSet_Iio]
  have hinter : Set.Iio b ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 b := by
    ext r
    simp [and_comm]
  rw [hinter, integrableOn_congr_set_ae Ioo_ae_eq_Ioc,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le hb]

/-- Polar-coordinate integral of a radial function over the ball complement `(Metric.ball 0 a)ᶜ`
(`0 < a`). -/
theorem setIntegral_complBall_comp_norm {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F)
    {a : ℝ} (ha : 0 < a) :
    ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a)ᶜ, g ‖u‖ ∂volume =
      ∫ r in Set.Ioi a, (Metric.unitSphereArea d * r ^ (d - 1)) • g r ∂volume := by
  have hset : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a)ᶜ =
      (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' Set.Ici a := by
    ext u
    simp [Metric.mem_ball, dist_zero_right]
  rw [hset, setIntegral_comp_norm hd g measurableSet_Ici,
    Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr ha), integral_Ici_eq_integral_Ioi]

/-- Radial integrability equivalence on the ball complement `(Metric.ball 0 a)ᶜ` (`0 < a`). -/
theorem integrableOn_complBall_comp_norm_iff {d : ℕ} (hd : 0 < d) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ g ‖u‖)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a)ᶜ volume ↔
      IntegrableOn (fun r : ℝ ↦ (Metric.unitSphereArea d * r ^ (d - 1)) • g r)
        (Set.Ioi a) volume := by
  have hset : (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a)ᶜ =
      (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' Set.Ici a := by
    ext u
    simp [Metric.mem_ball, dist_zero_right]
  rw [hset, integrableOn_comp_norm_iff hd g measurableSet_Ici,
    Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr ha), integrableOn_Ici_iff_integrableOn_Ioi]

/-! ### Negatively Skewed Cones and Orthogonal Reflections -/

/-- Negatively skewed cone around direction `x` with cosine threshold `-ζ`. -/
def negCone {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ζ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ⟪x, u⟫ ≤ -ζ * ‖x‖ * ‖u‖}

/-- Definitional unfolding of `negCone`. -/
theorem negCone_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ζ : ℝ) :
    negCone x ζ = {u | ⟪x, u⟫ ≤ -ζ * ‖x‖ * ‖u‖} :=
  rfl

/-- Membership characterization for `negCone x ζ`. -/
@[simp]
theorem mem_negCone_iff {d : ℕ} {x u : EuclideanSpace ℝ (Fin d)} {ζ : ℝ} :
    u ∈ negCone x ζ ↔ ⟪x, u⟫ ≤ -ζ * ‖x‖ * ‖u‖ :=
  Iff.rfl

/-- `negCone x ζ` is a closed (hence measurable) subset of `EuclideanSpace ℝ (Fin d)`. -/
@[measurability]
theorem measurableSet_negCone {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (ζ : ℝ) :
    MeasurableSet (negCone x ζ) := by
  have hclosed : IsClosed (negCone x ζ) :=
    isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)
  exact hclosed.measurableSet

/-- Positive scalar dilation invariance of `negCone x ζ`. -/
theorem negCone_smul_mem {d : ℕ} {x u : EuclideanSpace ℝ (Fin d)} {ζ r : ℝ} (hr : 0 < r) :
    r • u ∈ negCone x ζ ↔ u ∈ negCone x ζ := by
  simp only [mem_negCone_iff, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hmul : -ζ * ‖x‖ * (r * ‖u‖) = r * (-ζ * ‖x‖ * ‖u‖) := by ring
  rw [hmul, mul_le_mul_iff_right₀ hr]

/-- Volume ratio of the negatively skewed cone `negCone e₀ ζ` inside the unit ball. -/
def negConeVolRatio (d : ℕ) (ζ : ℝ) : ℝ :=
  if hd : 0 < d then
    volume.real (negCone (EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d)) ζ ∩
      Metric.ball 0 1) / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  else 0

/-- Definitional evaluation of `negConeVolRatio d ζ` in positive dimension `0 < d`. -/
theorem negConeVolRatio_eq {d : ℕ} (hd : 0 < d) (ζ : ℝ) :
    negConeVolRatio d ζ =
      volume.real (negCone (EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d)) ζ ∩
        Metric.ball 0 1) / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [negConeVolRatio]
  split_ifs
  rfl

/-- Evaluation of `negConeVolRatio` in successor dimension `d + 1`. -/
theorem negConeVolRatio_eq_succ (d : ℕ) (ζ : ℝ) :
    negConeVolRatio (d + 1) ζ =
      volume.real (negCone (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (d + 1))) ζ ∩
        Metric.ball 0 1) / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  negConeVolRatio_eq (Nat.succ_pos d) ζ

/-- Nonnegativity of `negConeVolRatio d ζ`. -/
theorem negConeVolRatio_nonneg (d : ℕ) (ζ : ℝ) : 0 ≤ negConeVolRatio d ζ := by
  rw [negConeVolRatio]
  split_ifs
  · exact div_nonneg measureReal_nonneg measureReal_nonneg
  · exact le_rfl

/-- Upper bound `negConeVolRatio d ζ ≤ 1` in positive dimension `0 < d`. -/
theorem negConeVolRatio_le_one {d : ℕ} (hd : 0 < d) (ζ : ℝ) :
    negConeVolRatio d ζ ≤ 1 := by
  rw [negConeVolRatio_eq hd ζ]
  have hle : volume.real
      (negCone (EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d)) ζ ∩
        Metric.ball 0 1) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_mono inter_subset_right measure_ball_lt_top.ne
  exact div_le_one_of_le₀ hle measureReal_nonneg

/-- Strict positivity of `negConeVolRatio d ζ` when `0 < d` and `0 ≤ ζ < 1`. -/
theorem negConeVolRatio_pos {d : ℕ} (hd : 0 < d) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    0 < negConeVolRatio d ζ := by
  rw [negConeVolRatio_eq hd ζ]
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀]
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  set c : EuclideanSpace ℝ (Fin d) := (-(1 / 2 : ℝ)) • e₀
  set r : ℝ := (1 - ζ) / 4
  have hr_pos : 0 < r := by
    dsimp only [r]
    linarith
  have hr_le : r ≤ 1 / 4 := by
    dsimp only [r]
    linarith
  have hc_norm : ‖c‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, abs_of_nonpos (by norm_num)]
    norm_num
  have hc_inner : ⟪e₀, c⟫ = -(1 / 2 : ℝ) := by
    rw [inner_smul_right, he₀_inner, mul_one]
  have hsub : Metric.ball c r ⊆ negCone e₀ ζ ∩ Metric.ball 0 1 := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have hu_norm : ‖u‖ < r + 1 / 2 := by
      calc
        ‖u‖ = ‖(u - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖u - c‖ + ‖c‖ := norm_add_le _ _
        _ < r + 1 / 2 := by linarith [hc_norm]
    refine ⟨?_, ?_⟩
    · rw [mem_negCone_iff, he₀_norm, mul_one]
      have hinner : ⟪e₀, u⟫ ≤ -(1 / 2 : ℝ) + r := by
        calc
          ⟪e₀, u⟫ = ⟪e₀, c + (u - c)⟫ := by rw [add_sub_cancel]
          _ = ⟪e₀, c⟫ + ⟪e₀, u - c⟫ := inner_add_right _ _ _
          _ ≤ -(1 / 2 : ℝ) + ‖e₀‖ * ‖u - c‖ := by
            linarith [hc_inner, real_inner_le_norm e₀ (u - c)]
          _ ≤ -(1 / 2 : ℝ) + r := by rw [he₀_norm, one_mul]; linarith
      have hbound : -(1 / 2 : ℝ) + r ≤ -ζ * ‖u‖ := by
        have h1 : -ζ * (r + 1 / 2) ≤ -ζ * ‖u‖ := by nlinarith
        have h2 : -(1 / 2 : ℝ) + r ≤ -ζ * (r + 1 / 2) := by
          have : (1 + ζ) * r ≤ (1 - ζ) / 2 := by
            calc
              (1 + ζ) * r = (1 + ζ) * ((1 - ζ) / 4) := rfl
              _ ≤ 2 * ((1 - ζ) / 4) := by nlinarith
              _ = (1 - ζ) / 2 := by ring
          linarith
        linarith
      linarith
    · rw [Metric.mem_ball, dist_zero_right]
      linarith
  have hball_pos : 0 < volume (Metric.ball c r) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr_pos)
  have hinter_pos : 0 < volume (negCone e₀ ζ ∩ Metric.ball 0 1) :=
    lt_of_lt_of_le hball_pos (measure_mono hsub)
  have hinter_ne_top : volume (negCone e₀ ζ ∩ Metric.ball 0 1) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
  have hreal_pos : 0 < volume.real (negCone e₀ ζ ∩ Metric.ball 0 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hinter_pos.ne' hinter_ne_top
  have hunit_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Metric.volume_real_unitBall_euclideanSpace d]
    exact Metric.unitBallVolume_pos d
  exact div_pos hreal_pos hunit_pos

/-- Any two unit vectors in `EuclideanSpace ℝ (Fin d)` are related by an orthogonal linear isometry
equivalence (constructed via `Submodule.reflection`). -/
theorem exists_linearIsometryEquiv_unitVec {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), T u = v :=
  ⟨Submodule.reflection (ℝ ∙ (u - v))ᗮ, Submodule.reflection_sub (hu.trans hv.symm)⟩

/-- Rotational invariance and scaling identity for the Lebesgue measure of `negCone x ζ ∩ ball 0 r`
when `x ≠ 0` and `0 ≤ r`. -/
theorem volume_negCone_inter_ball {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0)
    (ζ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (negCone x ζ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      ENNReal.ofReal (negConeVolRatio d ζ) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hx (by subst h0; exact Subsingleton.elim x 0)
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set ux : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
  have hux : ‖ux‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_unitVec he₀ hux
  have hpre_cone : T ⁻¹' negCone x ζ = negCone e₀ ζ := by
    ext w
    have hx_eq : x = ‖x‖ • T e₀ := by
      dsimp only [ux] at hT
      rw [hT, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
    simp only [Set.mem_preimage, mem_negCone_iff]
    rw [hx_eq, inner_smul_left, RCLike.conj_to_real, T.inner_map_map, T.norm_map, he₀]
    have hmul : -ζ * ‖‖x‖ • T e₀‖ * ‖w‖ = ‖x‖ * (-ζ * 1 * ‖w‖) := by
      rw [norm_smul, T.norm_map, he₀, Real.norm_eq_abs, abs_of_pos hx_pos]
      ring
    rw [hmul, mul_le_mul_iff_right₀ hx_pos]
  have hpre_ball : T ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r = Metric.ball 0 r := by
    ext w
    simp [Metric.mem_ball, dist_zero_right]
  have hrot : volume (negCone x ζ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
      volume (negCone e₀ ζ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) := by
    rw [← T.measurePreserving.measure_preimage
      ((measurableSet_negCone x ζ).inter measurableSet_ball).nullMeasurableSet,
      Set.preimage_inter, hpre_cone, hpre_ball]
  rw [hrot]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hscale : r • (negCone e₀ ζ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
        negCone e₀ ζ ∩ Metric.ball 0 r := by
      ext w
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne']
      simp only [Set.mem_inter_iff, negCone_smul_mem (inv_pos.mpr hr_pos),
        Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos), inv_mul_lt_iff₀ hr_pos, mul_one]
    rw [← hscale, Measure.addHaar_smul_of_nonneg volume hr, finrank_euclideanSpace_fin]
    have hratio : ENNReal.ofReal (negConeVolRatio d ζ) =
        volume (negCone e₀ ζ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [negConeVolRatio_eq hd ζ, measureReal_def, measureReal_def]
      have hunit_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
        rw [volume_ball_eq_unitBallVolume hd 0 zero_le_one, one_pow, mul_one]
        exact ENNReal.ofReal_pos.mpr (Metric.unitBallVolume_pos d)
      have hunit_ne_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
        measure_ball_lt_top.ne
      have hinter_ne_top :
          volume (negCone e₀ ζ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono inter_subset_right) measure_ball_lt_top).ne
      have hunit_real_pos :
          0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
        ENNReal.toReal_pos hunit_pos.ne' hunit_ne_top
      rw [ENNReal.ofReal_div_of_pos hunit_real_pos, ENNReal.ofReal_toReal hinter_ne_top,
        ENNReal.ofReal_toReal hunit_ne_top]
    have hball_r : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) =
        ENNReal.ofReal (r ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [volume_ball_eq_unitBallVolume hd 0 hr, volume_ball_eq_unitBallVolume hd 0 zero_le_one,
        one_pow, mul_one, ← ENNReal.ofReal_mul (pow_nonneg hr d), mul_comm]
    have hunit_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      rw [volume_ball_eq_unitBallVolume hd 0 zero_le_one, one_pow, mul_one]
      exact ENNReal.ofReal_pos.mpr (Metric.unitBallVolume_pos d)
    rw [hratio, hball_r, mul_left_comm,
      ENNReal.div_mul_cancel hunit_pos.ne' measure_ball_lt_top.ne, mul_comm]

/-- Pushforward of the normalized cone-restricted Lebesgue measure under `norm` equals
`volume.withDensity (radialWeight d)` when `0 < d`, `x ≠ 0`, and `0 ≤ ζ < 1`. -/
theorem map_norm_restrict_negCone_eq {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    Measure.map (norm : EuclideanSpace ℝ (Fin d) → ℝ)
      (ENNReal.ofReal (negConeVolRatio d ζ)⁻¹ • volume.restrict (negCone x ζ)) =
      volume.withDensity (radialWeight d) := by
  rw [← map_norm_volume_eq hd]
  set c : ℝ := negConeVolRatio d ζ
  have hc_pos : 0 < c := negConeVolRatio_pos hd hζ0 hζ1
  set μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal c⁻¹ • volume.restrict (negCone x ζ)
  refine measure_eq_of_Iio (fun n ↦ ?_) (fun r ↦ ?_)
  · rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio, preimage_norm_Iio]
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top).ne
  · rw [Measure.map_apply continuous_norm.measurable measurableSet_Iio,
      Measure.map_apply continuous_norm.measurable measurableSet_Iio, preimage_norm_Iio]
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_ball]
    rcases le_or_gt r 0 with hr | hr
    · rw [Metric.ball_eq_empty.mpr hr, Set.empty_inter, measure_empty, mul_zero]
    · rw [Set.inter_comm (Metric.ball 0 r) (negCone x ζ),
        volume_negCone_inter_ball hx ζ hr.le, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one, one_mul]

/-- Radial integrability equivalence on `norm ⁻¹' I ∩ negCone x ζ` (`0 < d`, `x ≠ 0`,
`0 ≤ ζ < 1`). -/
theorem integrableOn_negCone_comp_norm_iff {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {I : Set ℝ} (hI : MeasurableSet I) {g : ℝ → ℝ} (hg : Measurable g) :
    IntegrableOn (fun u ↦ g ‖u‖)
        ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I ∩ negCone x ζ) volume ↔
      IntegrableOn (fun u ↦ g ‖u‖)
        ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I) volume := by
  have hc_pos : 0 < negConeVolRatio d ζ := negConeVolRatio_pos hd hζ0 hζ1
  have hcinv_pos : 0 < (negConeVolRatio d ζ)⁻¹ := inv_pos.mpr hc_pos
  have hpre : MeasurableSet ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I) :=
    continuous_norm.measurable hI
  set μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal (negConeVolRatio d ζ)⁻¹ • volume.restrict (negCone x ζ)
  calc
    IntegrableOn (fun u ↦ g ‖u‖) ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I ∩ negCone x ζ) volume
      ↔ Integrable (fun u ↦ g ‖u‖) ((volume.restrict (negCone x ζ)).restrict (norm ⁻¹' I)) := by
        rw [IntegrableOn, ← Measure.restrict_restrict hpre]
    _ ↔ Integrable (fun u ↦ g ‖u‖) (μ.restrict (norm ⁻¹' I)) := by
        dsimp only [μ]
        rw [Measure.restrict_smul]
        exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hcinv_pos).ne'
          ENNReal.ofReal_ne_top).symm
    _ ↔ Integrable g (Measure.map norm (μ.restrict (norm ⁻¹' I))) :=
        (integrable_map_measure hg.aestronglyMeasurable continuous_norm.aemeasurable).symm
    _ ↔ Integrable g ((Measure.map norm μ).restrict I) := by
        rw [← Measure.restrict_map continuous_norm.measurable hI]
    _ ↔ Integrable g ((Measure.map norm volume).restrict I) := by
        rw [map_norm_restrict_negCone_eq hd hx hζ0 hζ1, map_norm_volume_eq hd]
    _ ↔ Integrable g (Measure.map norm (volume.restrict (norm ⁻¹' I))) := by
        rw [Measure.restrict_map continuous_norm.measurable hI]
    _ ↔ IntegrableOn (fun u ↦ g ‖u‖) ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I) volume :=
        integrable_map_measure hg.aestronglyMeasurable continuous_norm.aemeasurable

/-- Normalized cone set-integral identity relating `norm ⁻¹' I ∩ negCone x ζ` to `norm ⁻¹' I`. -/
theorem setIntegral_negCone_comp_norm {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {I : Set ℝ} (hI : MeasurableSet I) {g : ℝ → ℝ} (hg : Measurable g) :
    (negConeVolRatio d ζ)⁻¹ *
        ∫ u in (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I ∩ negCone x ζ, g ‖u‖ ∂volume =
      ∫ u in (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I, g ‖u‖ ∂volume := by
  have hc_pos : 0 < negConeVolRatio d ζ := negConeVolRatio_pos hd hζ0 hζ1
  have hpre : MeasurableSet ((norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I) :=
    continuous_norm.measurable hI
  set μ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal (negConeVolRatio d ζ)⁻¹ • volume.restrict (negCone x ζ)
  calc
    (negConeVolRatio d ζ)⁻¹ *
        ∫ u in (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I ∩ negCone x ζ, g ‖u‖ ∂volume
      = ∫ u, g ‖u‖ ∂(μ.restrict (norm ⁻¹' I)) := by
        dsimp only [μ]
        rw [Measure.restrict_smul, integral_smul_measure,
          ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), smul_eq_mul,
          Measure.restrict_restrict hpre]
    _ = ∫ r, g r ∂(Measure.map norm (μ.restrict (norm ⁻¹' I))) :=
        (integral_map continuous_norm.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ r, g r ∂((Measure.map norm μ).restrict I) := by
        rw [← Measure.restrict_map continuous_norm.measurable hI]
    _ = ∫ r, g r ∂((Measure.map norm volume).restrict I) := by
        rw [map_norm_restrict_negCone_eq hd hx hζ0 hζ1, map_norm_volume_eq hd]
    _ = ∫ r, g r ∂(Measure.map norm (volume.restrict (norm ⁻¹' I))) := by
        rw [Measure.restrict_map continuous_norm.measurable hI]
    _ = ∫ u in (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I, g ‖u‖ ∂volume :=
        integral_map continuous_norm.aemeasurable hg.aestronglyMeasurable

/-- One-dimensional polar-coordinate evaluation of the cone-restricted radial integral over
`norm ⁻¹' I ∩ negCone x ζ`. -/
theorem setIntegral_negCone_eq_radial {d : ℕ} (hd : 0 < d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    {I : Set ℝ} (hI : MeasurableSet I) {g : ℝ → ℝ} (hg : Measurable g) :
    (negConeVolRatio d ζ)⁻¹ *
        ∫ u in (norm : EuclideanSpace ℝ (Fin d) → ℝ) ⁻¹' I ∩ negCone x ζ, g ‖u‖ ∂volume =
      ∫ r in I ∩ Set.Ioi 0, (Metric.unitSphereArea d * r ^ (d - 1)) * g r ∂volume := by
  rw [setIntegral_negCone_comp_norm hd hx hζ0 hζ1 hI hg]
  simpa [smul_eq_mul] using setIntegral_comp_norm hd g hI

end Papers.arxiv_2509_19177
