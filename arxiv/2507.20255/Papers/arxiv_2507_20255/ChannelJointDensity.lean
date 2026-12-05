module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendon McBain, Yi Hong, Emanuele Viterbo,
   "Stochastic Channel Models for Satellite Mega-Constellations", arXiv:2507.20255 (v1),
   https://arxiv.org/abs/2507.20255, DOI: https://doi.org/10.1109/TCOMM.2025.3591171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20255.SignalDistributions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Density
import Mathlib.Topology.Bases
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Unconditional 2D Delay-Doppler Joint Density

This module proves that the conditional delay-Doppler random vector
`(\overline{V}, \overline{T}) | A = a` has an unconditional 2D Lebesgue density (`HasPDF`) on
`ℝ × ℝ` via smooth coordinate transformation, Weierstrass slice finiteness of the Jacobian
critical locus, and Besicovitch covering lower Jacobian bounds, and establishes compact
delay-Doppler box support of `jointDelayDopplerCondPDF` for `arXiv:2507.20255v1` under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.20255».hasPDF_visibleDelayDopplerCond`: unconditional 2D `HasPDF`.
* `Papers.«arxiv-2507.20255».jointDelayDopplerCondPDF`: 2D Lebesgue density of
  `(\overline{V}, \overline{T}) | A = a`.
* `Papers.«arxiv-2507.20255».jointDelayDopplerCondPDF_ae_zero_of_notMem`: a.e. vanishing of
  `jointDelayDopplerCondPDF` outside `[-v, v] × [T(σmin), T(σ₁)]`.

## Source correspondence

* `main.tex` (`arXiv:2507.20255v1`):
  - Conditional joint delay-Doppler PDF `f_{\overline{V},\overline{T}|A}(\nu,\tau|a)`:
    lines 518 and 779.
-/

public section

namespace Papers.arxiv_2507_20255

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Shared helpers -/

private lemma measurableSet_visibleCap_jd (b ϕu σ : ℝ) : MeasurableSet (visibleCap b ϕu σ) := by
  rw [visibleCap_def]
  have hc : Measurable fun p : ℝ × ℝ ↦ centralAngle ϕu p.1 p.2 := by
    simp only [centralAngle_def]; fun_prop
  exact (measurableSet_le measurable_const measurable_fst).inter <|
    (measurableSet_le measurable_fst measurable_const).inter <|
      (measurableSet_le measurable_const measurable_snd).inter <|
        (measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_le hc measurable_const)

private lemma measurable_visibleDelayRV_jd (r R c ϕu : ℝ) :
    Measurable (visibleDelayRV r R c ϕu) := by
  simp only [visibleDelayRV_def, propDelay_def, centralAngle_def]; fun_prop

private lemma measurable_visibleDopplerRV_jd (r R v b ϕu : ℝ) :
    Measurable (visibleDopplerRV r R v b ϕu) := by
  simp only [visibleDopplerRV_def, dopplerShift_def, norm_lineOfSight_eq, centralAngle_def,
    directionAngle_def]; fun_prop

private lemma norm_satelliteVelocity_jd {v : ℝ} (hv : 0 ≤ v) (θ ϕ β : ℝ) :
    ‖satelliteVelocity v θ ϕ β‖ = v := by
  have hsq : ‖satelliteVelocity v θ ϕ β‖ ^ 2 = v ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [satelliteVelocity_eq_coords, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; simp only [Real.cos_sq']; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hv]

private lemma abs_dopplerShift_le_jd {r R v : ℝ} (hr : 0 < r) (hrR : r < R) (hv : 0 ≤ v)
    (b ϕu a θ ϕ : ℝ) : |dopplerShift r R v b ϕu a θ ϕ| ≤ v := by
  rw [← dopplerShift_eq_inner_satelliteVelocity_unitLineOfSight hr hrR v b ϕu a θ ϕ]
  have hd_pos : 0 < ‖lineOfSight r R ϕu θ ϕ‖ := norm_lineOfSight_pos hr hrR ϕu θ ϕ
  have hunit : ‖‖lineOfSight r R ϕu θ ϕ‖⁻¹ • lineOfSight r R ϕu θ ϕ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), inv_mul_cancel₀ hd_pos.ne']
  calc |inner ℝ (satelliteVelocity v θ ϕ (directionAngle b a ϕ))
        (‖lineOfSight r R ϕu θ ϕ‖⁻¹ • lineOfSight r R ϕu θ ϕ)|
      ≤ ‖satelliteVelocity v θ ϕ (directionAngle b a ϕ)‖ *
          ‖‖lineOfSight r R ϕu θ ϕ‖⁻¹ • lineOfSight r R ϕu θ ϕ‖ := abs_real_inner_le_norm _ _
    _ = v := by rw [norm_satelliteVelocity_jd hv, hunit, mul_one]

private lemma sin_sq_sub_cos_sq_pos_jd {b ϕ : ℝ} (hb₀ : 0 < b) (hb₁ : b ≤ π / 2)
    (hϕ : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b)) :
    0 < Real.sin ϕ ^ 2 - Real.cos b ^ 2 := by
  rw [polarInclination_apply] at hϕ
  have hlt : |π / 2 - ϕ| < b := abs_lt.mpr ⟨by linarith [hϕ.2], by linarith [hϕ.1]⟩
  have hcos_lt : Real.cos b < Real.sin ϕ := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (π / 2 - ϕ)]
    exact Real.strictAntiOn_cos ⟨abs_nonneg _, (hlt.le.trans hb₁).trans (by linarith [pi_pos])⟩
      ⟨hb₀.le, hb₁.trans (by linarith [pi_pos])⟩ hlt
  have hcos_nn : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hb₁⟩
  nlinarith

/-! ### Smooth coordinate transformation and critical-locus nullness -/

private lemma satPos_absolutelyContinuous_volume {b : ℝ} (hb : b ∈ Ioc 0 (π / 2)) :
    satellitePosMeasure b ≪ volume := by
  have := isProbabilityMeasure_polarAngleMeasure hb.1 hb.2
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [satellitePosMeasure_def, Measure.prod_apply hs]
  have hvol_prod : (volume.prod volume) s = 0 := by rwa [Measure.volume_eq_prod] at hvol
  have hae : (fun θ ↦ volume (Prod.mk θ ⁻¹' s)) =ᵐ[volume] 0 :=
    (Measure.measure_prod_null hs).mp hvol_prod
  have haz_ac : azimuthMeasure ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun t _ ht ↦ ?_
    rw [azimuthMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc]
    have hsub : volume (Icc 0 (2 * π) ∩ t) = 0 := measure_mono_null inter_subset_right ht
    rw [hsub, mul_zero]
  have hae_az : (fun θ ↦ polarAngleMeasure b (Prod.mk θ ⁻¹' s)) =ᵐ[azimuthMeasure] 0 := by
    filter_upwards [haz_ac.ae_eq hae] with θ hθ
    rw [Pi.zero_apply] at hθ ⊢
    rw [polarAngleMeasure_def, withDensity_apply _ (hs.preimage measurable_prodMk_left)]
    exact setLIntegral_measure_zero (Prod.mk θ ⁻¹' s) _ hθ
  exact lintegral_eq_zero_of_ae_eq_zero hae_az

private noncomputable def smoothA (b ϕu a : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(Real.cos b / Real.sin p.2) * Real.cos p.1 * Real.sin ϕu -
    a * (√(Real.sin p.2 ^ 2 - Real.cos b ^ 2) / Real.sin p.2) *
      (Real.sin p.2 * Real.cos ϕu - Real.cos p.2 * Real.sin p.1 * Real.sin ϕu)

private noncomputable def smoothUca (ϕu : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.cos ϕu * Real.cos p.2 + Real.sin ϕu * Real.sin p.2 * Real.sin p.1

private noncomputable def smoothDD (r R c v b ϕu a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let u := smoothUca ϕu p
  let d := √(r ^ 2 + R ^ 2 - 2 * r * R * u)
  ((v * r / d) * smoothA b ϕu a p, c⁻¹ * d)

private noncomputable def psiMap (r R c v : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((c * q.2 / (v * r)) * q.1, (r ^ 2 + R ^ 2 - c ^ 2 * q.2 ^ 2) / (2 * r * R))

private lemma smoothUca_abs_le_one (ϕu : ℝ) (p : ℝ × ℝ) : |smoothUca ϕu p| ≤ 1 := by
  have heq : 1 - smoothUca ϕu p ^ 2 =
      (Real.sin p.2 * Real.cos p.1) ^ 2 +
        (Real.cos ϕu * Real.sin p.2 * Real.sin p.1 - Real.sin ϕu * Real.cos p.2) ^ 2 := by
    dsimp [smoothUca]; ring_nf; simp only [Real.cos_sq']; ring
  have hle : smoothUca ϕu p ^ 2 ≤ 1 ^ 2 := by
    nlinarith [heq, sq_nonneg (Real.sin p.2 * Real.cos p.1),
      sq_nonneg (Real.cos ϕu * Real.sin p.2 * Real.sin p.1 - Real.sin ϕu * Real.cos p.2)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hle zero_le_one)

private lemma radicand_smoothUca_pos {r R : ℝ} (hr : 0 < r) (hrR : r < R) (ϕu : ℝ) (p : ℝ × ℝ) :
    0 < r ^ 2 + R ^ 2 - 2 * r * R * smoothUca ϕu p := by
  have hm := mul_pos hr (hr.trans hrR)
  nlinarith [(abs_le.mp (smoothUca_abs_le_one ϕu p)).2, sq_pos_of_pos (sub_pos.mpr hrR)]

private lemma smoothDD_eq_doppler_delay {r R c v b ϕu a : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (ha : a = 1 ∨ a = -1) {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioo (polarInclination b) (π - polarInclination b)) :
    smoothDD r R c v b ϕu a p =
      (dopplerShift r R v b ϕu a p.1 p.2, propDelay r R c (centralAngle ϕu p.1 p.2)) := by
  have hpos := sin_sq_sub_cos_sq_pos_jd hb.1 hb.2 hp
  have hϕ_0pi : p.2 ∈ Ioo 0 π := by
    rw [polarInclination_apply] at hp
    exact ⟨by linarith [hp.1, hb.2], by linarith [hp.2, hb.2]⟩
  have hsin_pos : 0 < Real.sin p.2 := Real.sin_pos_of_pos_of_lt_pi hϕ_0pi.1 hϕ_0pi.2
  have hcb_nn : 0 ≤ Real.cos b := Real.cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos, hb.1], hb.2⟩
  have hcb_le : Real.cos b / Real.sin p.2 ≤ 1 := by
    rw [div_le_one hsin_pos]; nlinarith [sq_pos_iff.mpr hsin_pos.ne', hpos]
  have hcb_nn' : -1 ≤ Real.cos b / Real.sin p.2 := by linarith [div_nonneg hcb_nn hsin_pos.le]
  have hcos_da : Real.cos (directionAngle b a p.2) = Real.cos b / Real.sin p.2 := by
    rw [directionAngle_apply]
    rcases ha with rfl | rfl
    · rw [one_mul, Real.cos_arccos hcb_nn' hcb_le]
    · rw [neg_one_mul, Real.cos_neg, Real.cos_arccos hcb_nn' hcb_le]
  have hsin_da : Real.sin (directionAngle b a p.2) =
      a * (√(Real.sin p.2 ^ 2 - Real.cos b ^ 2) / Real.sin p.2) := by
    rw [directionAngle_apply]
    have hsq : 1 - (Real.cos b / Real.sin p.2) ^ 2 =
        (Real.sin p.2 ^ 2 - Real.cos b ^ 2) / Real.sin p.2 ^ 2 := by
      field_simp [hsin_pos.ne']
    have hrt : √(1 - (Real.cos b / Real.sin p.2) ^ 2) =
        √(Real.sin p.2 ^ 2 - Real.cos b ^ 2) / Real.sin p.2 := by
      rw [hsq, Real.sqrt_div hpos.le, Real.sqrt_sq hsin_pos.le]
    rcases ha with rfl | rfl
    · rw [one_mul, Real.sin_arccos, hrt, one_mul]
    · rw [neg_one_mul, Real.sin_neg, Real.sin_arccos, hrt]; ring
  have huca : smoothUca ϕu p = Real.cos (centralAngle ϕu p.1 p.2) := by
    rw [cos_centralAngle, smoothUca]
  have hnorm : √(r ^ 2 + R ^ 2 - 2 * r * R * smoothUca ϕu p) =
      ‖lineOfSight r R ϕu p.1 p.2‖ := by
    rw [norm_lineOfSight_eq, huca]
  ext
  · simp only [smoothDD, dopplerShift_apply, smoothA, hcos_da, hsin_da, hnorm]
  · simp only [smoothDD, propDelay_apply, huca]

private lemma psiMap_comp_smoothDD {r R c v b ϕu a : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hv : 0 < v) (p : ℝ × ℝ) :
    psiMap r R c v (smoothDD r R c v b ϕu a p) = (smoothA b ϕu a p, smoothUca ϕu p) := by
  have hrad := radicand_smoothUca_pos hr hrR ϕu p
  set d := √(r ^ 2 + R ^ 2 - 2 * r * R * smoothUca ϕu p)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hrad
  have hcne : c ≠ 0 := hc.ne'; have hvne : v ≠ 0 := hv.ne'; have hrne : r ≠ 0 := hr.ne'
  have hRne : R ≠ 0 := (hr.trans hrR).ne'; have hdne : d ≠ 0 := hd_pos.ne'
  ext
  · change (c * (c⁻¹ * d) / (v * r)) * ((v * r / d) * smoothA b ϕu a p) = smoothA b ϕu a p
    field_simp
  · change (r ^ 2 + R ^ 2 - c ^ 2 * (c⁻¹ * d) ^ 2) / (2 * r * R) = smoothUca ϕu p
    have hdsq : d ^ 2 = r ^ 2 + R ^ 2 - 2 * r * R * smoothUca ϕu p := Real.sq_sqrt hrad.le
    field_simp; rw [hdsq]; ring

private lemma contDiffAt_smoothDD {r R c v b ϕu a : ℝ} (hr : 0 < r) (hrR : r < R)
    (hb : b ∈ Ioc 0 (π / 2)) {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioo (polarInclination b) (π - polarInclination b)) :
    ContDiffAt ℝ 1 (smoothDD r R c v b ϕu a) p := by
  have hpos := sin_sq_sub_cos_sq_pos_jd hb.1 hb.2 hp
  have hϕ_0pi : p.2 ∈ Ioo 0 π := by
    rw [polarInclination_apply] at hp
    exact ⟨by linarith [hp.1, hb.2], by linarith [hp.2, hb.2]⟩
  have hsin_ne : Real.sin p.2 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hϕ_0pi.1 hϕ_0pi.2).ne'
  have hrad := radicand_smoothUca_pos hr hrR ϕu p
  have hd_ne : √(r ^ 2 + R ^ 2 - 2 * r * R * smoothUca ϕu p) ≠ 0 :=
    (Real.sqrt_pos.mpr hrad).ne'
  have hsin2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Real.sin q.2) :=
    Real.contDiff_sin.comp contDiff_snd
  have hcos2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Real.cos q.2) :=
    Real.contDiff_cos.comp contDiff_snd
  have hsin1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Real.sin q.1) :=
    Real.contDiff_sin.comp contDiff_fst
  have hcos1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Real.cos q.1) :=
    Real.contDiff_cos.comp contDiff_fst
  have hu_cd : ContDiff ℝ 1 (smoothUca ϕu) :=
    (contDiff_const.mul hcos2).add ((contDiff_const.mul hsin2).mul hsin1)
  have hrad_cd : ContDiffAt ℝ 1 (fun q ↦ r ^ 2 + R ^ 2 - 2 * r * R * smoothUca ϕu q) p :=
    (contDiff_const.sub (contDiff_const.mul hu_cd)).contDiffAt
  have hd_cd : ContDiffAt ℝ 1 (fun q ↦ √(r ^ 2 + R ^ 2 - 2 * r * R * smoothUca ϕu q)) p :=
    hrad_cd.sqrt hrad.ne'
  have hs_rad_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ Real.sin q.2 ^ 2 - Real.cos b ^ 2) p :=
    ((hsin2.pow 2).sub contDiff_const).contDiffAt
  have hs_cd : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ √(Real.sin q.2 ^ 2 - Real.cos b ^ 2)) p :=
    hs_rad_cd.sqrt hpos.ne'
  have hcb : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ ↦ Real.cos b) p := contDiffAt_const
  have hA_cd : ContDiffAt ℝ 1 (smoothA b ϕu a) p := by
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ -(Real.cos b / Real.sin q.2)) p :=
      (hcb.div hsin2.contDiffAt hsin_ne).neg
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦
        Real.sin q.2 * Real.cos ϕu - Real.cos q.2 * Real.sin q.1 * Real.sin ϕu) p :=
      ((hsin2.mul contDiff_const).sub ((hcos2.mul hsin1).mul contDiff_const)).contDiffAt
    exact ((h1.mul hcos1.contDiffAt).mul contDiffAt_const).sub
      ((contDiffAt_const.mul (hs_cd.div hsin2.contDiffAt hsin_ne)).mul h2)
  have hvr : ContDiffAt ℝ 1 (fun _ : ℝ × ℝ ↦ v * r) p := contDiffAt_const
  exact ((hvr.div hd_cd hd_ne).mul hA_cd).prodMk (contDiffAt_const.mul hd_cd)

private lemma sin_cos_half_angle_tan (θ : ℝ) (hc : Real.cos (θ / 2) ≠ 0) :
    let t := Real.tan (θ / 2)
    Real.sin θ = 2 * t / (1 + t ^ 2) ∧ Real.cos θ = (1 - t ^ 2) / (1 + t ^ 2) := by
  intro t
  have ht_eq : t = Real.sin (θ / 2) / Real.cos (θ / 2) := Real.tan_eq_sin_div_cos (θ / 2)
  have h1t : 1 + t ^ 2 = (Real.cos (θ / 2) ^ 2)⁻¹ := by
    rw [ht_eq]; field_simp; rw [Real.cos_sq_add_sin_sq]
  constructor
  · rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, h1t, ht_eq]; field_simp
  · rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul, h1t, ht_eq]; field_simp
    have hsc := Real.sin_sq_add_cos_sq (θ / 2); linarith

private lemma fderiv_gMap_det_nonzero_slices {b ϕu a : ℝ} (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (ha : a = 1 ∨ a = -1)
    {ϕ : ℝ} (hϕ : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b) \ {ϕu}) :
    {θ ∈ Ioo 0 (2 * π) \ {π / 2, π, 3 * π / 2} |
      (fderiv ℝ (fun p ↦ (smoothA b ϕu a p, smoothUca ϕu p)) (θ, ϕ)).det = 0}.Finite := by
  have hpos := sin_sq_sub_cos_sq_pos_jd hb.1 hb.2 hϕ.1
  have hϕ_0pi : ϕ ∈ Ioo 0 π := by
    rw [polarInclination_apply] at hϕ
    exact ⟨by linarith [hϕ.1.1, hb.2], by linarith [hϕ.1.2, hb.2]⟩
  have hsinϕ : 0 < Real.sin ϕ := Real.sin_pos_of_pos_of_lt_pi hϕ_0pi.1 hϕ_0pi.2
  have hsinu : 0 < Real.sin ϕu :=
    Real.sin_pos_of_pos_of_lt_pi hϕu.1 (hϕu.2.trans_lt (by linarith [pi_pos]))
  set s := √(Real.sin ϕ ^ 2 - Real.cos b ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  let f1 : ℝ → ℝ := fun φ ↦ Real.cos b / Real.sin φ
  let f2 : ℝ → ℝ := fun φ ↦ √(Real.sin φ ^ 2 - Real.cos b ^ 2)
  let f3 : ℝ → ℝ := fun φ ↦ (f2 φ / Real.sin φ) * Real.cos φ
  let d1 : ℝ := -(Real.cos b * Real.cos ϕ / Real.sin ϕ ^ 2)
  let d2 : ℝ := Real.sin ϕ * Real.cos ϕ / s
  let d3 : ℝ := ((d2 * Real.sin ϕ - f2 ϕ * Real.cos ϕ) / Real.sin ϕ ^ 2) * Real.cos ϕ +
    (f2 ϕ / Real.sin ϕ) * (-Real.sin ϕ)
  have hf1 : HasDerivAt f1 d1 ϕ := by
    have hd := (hasDerivAt_const ϕ (Real.cos b)).div (Real.hasDerivAt_sin ϕ) hsinϕ.ne'
    exact hd.congr_deriv (by dsimp [d1]; ring)
  have hf2 : HasDerivAt f2 d2 ϕ := by
    have hd := (((Real.hasDerivAt_sin ϕ).pow 2).sub_const (Real.cos b ^ 2)).sqrt hpos.ne'
    refine hd.congr_deriv ?_; dsimp [d2, s]; field_simp
  have hf3 : HasDerivAt f3 d3 ϕ :=
    (hf2.div (Real.hasDerivAt_sin ϕ) hsinϕ.ne').mul (Real.hasDerivAt_cos ϕ)
  let A' : ℝ × ℝ → ℝ := fun p ↦
    -Real.sin ϕu * (f1 p.2 * Real.cos p.1) - a * Real.cos ϕu * f2 p.2 +
      a * Real.sin ϕu * (f3 p.2 * Real.sin p.1)
  have h_ev : ∀ θ : ℝ, smoothA b ϕu a =ᶠ[𝓝 (θ, ϕ)] A' := fun θ ↦ by
    have hmem : (univ ×ˢ Ioo (polarInclination b) (π - polarInclination b) : Set (ℝ × ℝ)) ∈
        𝓝 (θ, ϕ) :=
      (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hϕ.1⟩
    filter_upwards [hmem] with p hp
    have hp_0pi : p.2 ∈ Ioo 0 π := by
      rw [polarInclination_apply] at hp
      exact ⟨by linarith [hp.2.1, hb.2], by linarith [hp.2.2, hb.2]⟩
    have hsp : Real.sin p.2 ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hp_0pi.1 hp_0pi.2).ne'
    dsimp [smoothA, A', f1, f2, f3]
    field_simp; ring
  let p1 := ContinuousLinearMap.fst ℝ ℝ ℝ
  let p2 := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hdet : ∀ θ : ℝ,
      (fderiv ℝ (fun p ↦ (smoothA b ϕu a p, smoothUca ϕu p)) (θ, ϕ)).det =
        ((Real.cos b / Real.sin ϕ) * Real.sin ϕu * Real.sin θ +
            a * f3 ϕ * Real.sin ϕu * Real.cos θ) *
          (-Real.cos ϕu * Real.sin ϕ + Real.sin ϕu * Real.cos ϕ * Real.sin θ) -
        (-Real.sin ϕu * d1 * Real.cos θ - a * Real.cos ϕu * d2 +
            a * Real.sin ϕu * d3 * Real.sin θ) *
          (Real.sin ϕu * Real.sin ϕ * Real.cos θ) := fun θ ↦ by
    have hf1' : HasFDerivAt (fun p : ℝ × ℝ ↦ f1 p.2) (d1 • p2) (θ, ϕ) :=
      hf1.comp_hasFDerivAt (h₂ := f1) (f := Prod.snd) (θ, ϕ) (hasFDerivAt_snd (𝕜 := ℝ))
    have hf2' : HasFDerivAt (fun p : ℝ × ℝ ↦ f2 p.2) (d2 • p2) (θ, ϕ) :=
      hf2.comp_hasFDerivAt (h₂ := f2) (f := Prod.snd) (θ, ϕ) (hasFDerivAt_snd (𝕜 := ℝ))
    have hf3' : HasFDerivAt (fun p : ℝ × ℝ ↦ f3 p.2) (d3 • p2) (θ, ϕ) :=
      hf3.comp_hasFDerivAt (h₂ := f3) (f := Prod.snd) (θ, ϕ) (hasFDerivAt_snd (𝕜 := ℝ))
    have hc1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.1) (-Real.sin θ • p1) (θ, ϕ) :=
      (Real.hasDerivAt_cos θ).comp_hasFDerivAt (h₂ := Real.cos) (f := Prod.fst) (θ, ϕ)
        (hasFDerivAt_fst (𝕜 := ℝ))
    have hs1 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.1) (Real.cos θ • p1) (θ, ϕ) :=
      (Real.hasDerivAt_sin θ).comp_hasFDerivAt (h₂ := Real.sin) (f := Prod.fst) (θ, ϕ)
        (hasFDerivAt_fst (𝕜 := ℝ))
    have hc2 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.2) (-Real.sin ϕ • p2) (θ, ϕ) :=
      (Real.hasDerivAt_cos ϕ).comp_hasFDerivAt (h₂ := Real.cos) (f := Prod.snd) (θ, ϕ)
        (hasFDerivAt_snd (𝕜 := ℝ))
    have hs2 : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.2) (Real.cos ϕ • p2) (θ, ϕ) :=
      (Real.hasDerivAt_sin ϕ).comp_hasFDerivAt (h₂ := Real.sin) (f := Prod.snd) (θ, ϕ)
        (hasFDerivAt_snd (𝕜 := ℝ))
    have hA' : HasFDerivAt A'
        ((-Real.sin ϕu • (f1 ϕ • (-Real.sin θ • p1) + Real.cos θ • (d1 • p2)) -
          (a * Real.cos ϕu) • (d2 • p2)) +
          (a * Real.sin ϕu) • (f3 ϕ • (Real.cos θ • p1) + Real.sin θ • (d3 • p2)))
        (θ, ϕ) :=
      (((hf1'.mul hc1).const_mul _).sub (hf2'.const_mul _)).add
        ((hf3'.mul hs1).const_mul _)
    have hA : HasFDerivAt (smoothA b ϕu a) _ (θ, ϕ) := hA'.congr_of_eventuallyEq (h_ev θ)
    have hU : HasFDerivAt (smoothUca ϕu)
        ((Real.cos ϕu • (-Real.sin ϕ • p2)) +
          (Real.sin ϕu • (Real.sin ϕ • (Real.cos θ • p1) + Real.sin θ • (Real.cos ϕ • p2))))
        (θ, ϕ) := by
      have h_eq : smoothUca ϕu = fun p : ℝ × ℝ ↦
          Real.cos ϕu * Real.cos p.2 + Real.sin ϕu * (Real.sin p.2 * Real.sin p.1) := by
        ext p; dsimp [smoothUca]; ring
      rw [h_eq]
      exact (hc2.const_mul (Real.cos ϕu)).add ((hs2.mul hs1).const_mul (Real.sin ϕu))
    have hG := hA.prodMk hU
    rw [hG.fderiv]
    rw [show ∀ T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ, T.det = LinearMap.det (T : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) from
      fun _ ↦ rfl, LinearMap.det_finTwoProd]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
      smul_apply, p1, p2, smul_eq_mul, f1]
    simp only [show ∀ x : ℝ × ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ x = x.1 from fun _ ↦ rfl,
      show ∀ x : ℝ × ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ x = x.2 from fun _ ↦ rfl]
    ring
  rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
  · have hcos_pi2 : Real.cos (π / 2) = 0 := Real.cos_pi_div_two
    have hs_eq : s = Real.sin ϕ := by
      dsimp [s]; rw [hcos_pi2, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq hsinϕ.le]
    have hd1_eq : d1 = 0 := by dsimp [d1]; rw [hcos_pi2]; ring
    have hf2_eq : f2 ϕ = Real.sin ϕ := hs_eq
    have hf3_eq : f3 ϕ = Real.cos ϕ := by dsimp [f3]; rw [hf2_eq, div_self hsinϕ.ne', one_mul]
    have hd2_eq : d2 = Real.cos ϕ := by dsimp [d2]; rw [hs_eq]; field_simp [hsinϕ.ne']
    have hd3_eq : d3 = -Real.sin ϕ := by
      dsimp [d3]; rw [hd2_eq, hf2_eq, div_self hsinϕ.ne']; ring_nf
    have hsub : {θ ∈ Ioo 0 (2 * π) \ {π / 2, π, 3 * π / 2} |
        (fderiv ℝ (fun p ↦ (smoothA (π / 2) ϕu a p, smoothUca ϕu p)) (θ, ϕ)).det = 0} = ∅ := by
      ext θ; simp only [mem_empty_iff_false, iff_false, mem_ofPred_eq, not_and]
      rintro ⟨h02π, hnot⟩
      rw [hdet θ, hcos_pi2, zero_div, zero_mul, zero_mul, zero_add, hd1_eq, hf3_eq, hd2_eq, hd3_eq]
      have hsimp : (a * Real.cos ϕ * Real.sin ϕu * Real.cos θ) *
          (-Real.cos ϕu * Real.sin ϕ + Real.sin ϕu * Real.cos ϕ * Real.sin θ) -
          (-Real.sin ϕu * 0 * Real.cos θ - a * Real.cos ϕu * Real.cos ϕ +
            a * Real.sin ϕu * -Real.sin ϕ * Real.sin θ) *
          (Real.sin ϕu * Real.sin ϕ * Real.cos θ) =
          a * Real.sin ϕu ^ 2 * Real.sin θ * Real.cos θ := by
        ring_nf; simp only [Real.cos_sq']; ring
      rw [hsimp]
      have ha_ne : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
      have hsinθ : Real.sin θ ≠ 0 := by
        intro hz
        rcases Real.sin_eq_zero_iff.mp hz with ⟨k, hk⟩
        have hk_lt : (k : ℝ) < 2 := by nlinarith [pi_pos, h02π.2]
        have hk_gt : (0 : ℝ) < k := by nlinarith [pi_pos, h02π.1]
        have hk1 : k = 1 := by norm_cast at hk_lt hk_gt; omega
        subst hk1; rw [Int.cast_one, one_mul] at hk
        exact hnot (by simp [hk])
      have hcosθ : Real.cos θ ≠ 0 := by
        intro hz
        rw [← Real.sin_pi_div_two_sub] at hz
        rcases Real.sin_eq_zero_iff.mp hz with ⟨k, hk⟩
        have hk_lt : (k : ℝ) < 1 := by nlinarith [pi_pos, h02π.1]
        have hk_gt : (-2 : ℝ) < k := by nlinarith [pi_pos, h02π.2]
        have hk_cases : k = 0 ∨ k = -1 := by norm_cast at hk_lt hk_gt; omega
        rcases hk_cases with rfl | rfl
        · exact hnot (by simp [show θ = π / 2 by linarith])
        · exact hnot (by simp [show θ = 3 * π / 2 by linarith])
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne (pow_ne_zero 2 hsinu.ne')) hsinθ) hcosθ
    rw [hsub]; exact finite_empty
  · let k₁ := (Real.cos b / Real.sin ϕ) * Real.sin ϕu
    let k₂ := a * f3 ϕ * Real.sin ϕu
    let k₃ := -Real.cos ϕu * Real.sin ϕ
    let k₄ := Real.sin ϕu * Real.cos ϕ
    let k₅ := -a * Real.cos ϕu * d2
    let k₆ := a * Real.sin ϕu * d3
    let k₇ := -Real.sin ϕu * d1
    let k₈ := Real.sin ϕu * Real.sin ϕ
    let P : Polynomial ℝ :=
      (Polynomial.C k₁ * (2 * Polynomial.X) + Polynomial.C k₂ * (1 - Polynomial.X ^ 2)) *
        (Polynomial.C k₃ * (1 + Polynomial.X ^ 2) + Polynomial.C k₄ * (2 * Polynomial.X)) -
      (Polynomial.C k₅ * (1 + Polynomial.X ^ 2) + Polynomial.C k₆ * (2 * Polynomial.X) +
          Polynomial.C k₇ * (1 - Polynomial.X ^ 2)) *
        (Polynomial.C k₈ * (1 - Polynomial.X ^ 2))
    have hP1 : P.eval 1 = 4 * k₁ * (k₃ + k₄) := by
      simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_pow]
      ring
    have hk1_ne : k₁ ≠ 0 := by
      have hcb_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, pi_pos], hb_lt⟩
      exact mul_ne_zero (div_ne_zero hcb_pos.ne' hsinϕ.ne') hsinu.ne'
    have hk34_ne : k₃ + k₄ ≠ 0 := by
      have hsub_sin : k₃ + k₄ = Real.sin (ϕu - ϕ) := by
        dsimp [k₃, k₄]; rw [Real.sin_sub]; ring
      rw [hsub_sin]
      have hdiff_ne : ϕu - ϕ ≠ 0 := sub_ne_zero.mpr (Ne.symm hϕ.2)
      intro hz
      rcases Real.sin_eq_zero_iff.mp hz with ⟨k, hk⟩
      have hk_lt : (k : ℝ) < 1 := by nlinarith [hϕu.2, hϕ_0pi.1, pi_pos]
      have hk_gt : -1 < (k : ℝ) := by nlinarith [hϕu.1, hϕ_0pi.2, pi_pos]
      have hk0 : k = 0 := by norm_cast at hk_lt hk_gt; omega
      subst hk0; rw [Int.cast_zero, zero_mul] at hk; exact hdiff_ne (by linarith)
    have hP_ne : P ≠ 0 := fun h0 ↦ by
      have h4 : P.eval 1 = 0 := by simp [h0]
      rw [hP1] at h4
      exact mul_ne_zero (mul_ne_zero (by norm_num) hk1_ne) hk34_ne h4
    let Zθ : Set ℝ := (fun θ ↦ Real.tan (θ / 2)) ⁻¹' {t | P.eval t = 0}
    have hZ_sub : {θ ∈ Ioo 0 (2 * π) \ {π / 2, π, 3 * π / 2} |
        (fderiv ℝ (fun p ↦ (smoothA b ϕu a p, smoothUca ϕu p)) (θ, ϕ)).det = 0} ⊆
        (Ioo 0 π ∩ Zθ) ∪ (Ioo π (2 * π) ∩ Zθ) := fun θ ⟨⟨h02π, hnot⟩, h0⟩ ↦ by
      have hneπ : θ ≠ π := fun h ↦ hnot (by simp [h])
      have hcos_half : Real.cos (θ / 2) ≠ 0 := by
        intro hc
        rw [← Real.sin_pi_div_two_sub] at hc
        rcases Real.sin_eq_zero_iff.mp hc with ⟨k, hk⟩
        have hk_lt : (k : ℝ) < 1 := by nlinarith [h02π.1, pi_pos]
        have hk_gt : (-1 : ℝ) < k := by nlinarith [h02π.2, pi_pos]
        have hk0 : k = 0 := by norm_cast at hk_lt hk_gt; omega
        subst hk0; rw [Int.cast_zero, zero_mul] at hk; exact hneπ (by linarith)
      obtain ⟨hsin_t, hcos_t⟩ := sin_cos_half_angle_tan θ hcos_half
      set t := Real.tan (θ / 2)
      have h1t : 1 + t ^ 2 ≠ 0 := by positivity
      have hPeval : P.eval t = (1 + t ^ 2) ^ 2 *
          (fderiv ℝ (fun p ↦ (smoothA b ϕu a p, smoothUca ϕu p)) (θ, ϕ)).det := by
        rw [hdet θ, hsin_t, hcos_t]
        simp only [P, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_pow, t]
        dsimp [k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈]; field_simp; ring
      have hZ_mem : θ ∈ Zθ := by
        simp only [Zθ, mem_preimage, mem_ofPred_eq]
        change P.eval t = 0
        rw [hPeval, h0, mul_zero]
      rcases lt_or_gt_of_ne hneπ with hlt | hgt
      · exact Or.inl ⟨⟨h02π.1, hlt⟩, hZ_mem⟩
      · exact Or.inr ⟨⟨hgt, h02π.2⟩, hZ_mem⟩
    have hfin_roots : {t : ℝ | P.eval t = 0}.Finite := by
      have : {t : ℝ | P.eval t = 0} = (P.roots.toFinset : Set ℝ) := by
        ext t; simp [Polynomial.mem_roots hP_ne]
      rw [this]; exact Finset.finite_toSet _
    have hinj1 : InjOn (fun θ ↦ Real.tan (θ / 2)) (Ioo 0 π) := fun θ₁ h₁ θ₂ h₂ h ↦ by
      have h1 : θ₁ / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [h₁.1, pi_pos], by linarith [h₁.2]⟩
      have h2 : θ₂ / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [h₂.1, pi_pos], by linarith [h₂.2]⟩
      have := Real.strictMonoOn_tan.injOn h1 h2 h
      linarith
    have hinj2 : InjOn (fun θ ↦ Real.tan (θ / 2)) (Ioo π (2 * π)) := fun θ₁ h₁ θ₂ h₂ h ↦ by
      have h1 : θ₁ / 2 - π ∈ Ioo (-(π / 2)) (π / 2) :=
        ⟨by linarith [h₁.1], by linarith [h₁.2, pi_pos]⟩
      have h2 : θ₂ / 2 - π ∈ Ioo (-(π / 2)) (π / 2) :=
        ⟨by linarith [h₂.1], by linarith [h₂.2, pi_pos]⟩
      have heq' : Real.tan (θ₁ / 2 - π) = Real.tan (θ₂ / 2 - π) := by
        dsimp only at h
        have ht1 : Real.tan (θ₁ / 2) = Real.tan (θ₁ / 2 - π + π) := by ring_nf
        have ht2 : Real.tan (θ₂ / 2) = Real.tan (θ₂ / 2 - π + π) := by ring_nf
        rw [ht1, ht2, Real.tan_add_pi, Real.tan_add_pi] at h
        exact h
      have := Real.strictMonoOn_tan.injOn h1 h2 heq'
      linarith
    have himg1 : (fun θ ↦ Real.tan (θ / 2)) '' (Ioo 0 π ∩ Zθ) ⊆ {t | P.eval t = 0} :=
      image_subset_iff.mpr fun _ hθ ↦ hθ.2
    have hfin1 : (Ioo 0 π ∩ Zθ).Finite :=
      (hfin_roots.subset himg1).of_finite_image (hinj1.mono inter_subset_left)
    have himg2 : (fun θ ↦ Real.tan (θ / 2)) '' (Ioo π (2 * π) ∩ Zθ) ⊆ {t | P.eval t = 0} :=
      image_subset_iff.mpr fun _ hθ ↦ hθ.2
    have hfin2 : (Ioo π (2 * π) ∩ Zθ).Finite :=
      (hfin_roots.subset himg2).of_finite_image (hinj2.mono inter_subset_left)
    exact (hfin1.union hfin2).subset hZ_sub

/-- **Theorem (`hasPDF_visibleDelayDopplerCond`)**: the joint conditional delay-Doppler pair
`(\overline{V}, \overline{T}) | A = a` has a 2D Lebesgue density on `ℝ × ℝ`. -/
theorem hasPDF_visibleDelayDopplerCond {r R c v b ϕu σ₁ a : ℝ} (hr : 0 < r) (hrR : r < R)
    (hc : 0 < c) (hv : 0 < v) (hb : b ∈ Ioc 0 (π / 2)) (hϕu : ϕu ∈ Ioc 0 (π / 2))
    (hσ₁ : σ₁ ∈ Ioo 0 (π / 2)) (hvis : polarInclination b - ϕu < σ₁) (ha : a = 1 ∨ a = -1) :
    HasPDF
      (fun ω : (ℝ × ℝ) × ℝ ↦ (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω))
      (visibleDopplerCondMeasure b ϕu σ₁ a) volume := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have := isProbabilityMeasure_visibleDopplerCondMeasure hb ⟨hϕu.1.le, hϕu.2⟩
    ⟨hσ₁.1, hσ₁.2.le⟩ hvis ha
  have hF_m : Measurable (fun ω : (ℝ × ℝ) × ℝ ↦
      (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω)) :=
    (measurable_visibleDopplerRV_jd r R v b ϕu).prodMk (measurable_visibleDelayRV_jd r R c ϕu)
  rw [hasPDF_iff_of_aemeasurable hF_m.aemeasurable]
  refine ⟨inferInstance, Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_⟩
  let F : ℝ × ℝ → ℝ × ℝ := smoothDD r R c v b ϕu a
  let U : Set (ℝ × ℝ) :=
    (Ioo 0 (2 * π) \ {π / 2, π, 3 * π / 2}) ×ˢ
      (Ioo (polarInclination b) (π - polarInclination b) \ {ϕu})
  have hU_open : IsOpen U :=
    (isOpen_Ioo.sdiff (Set.toFinite ({π / 2, π, 3 * π / 2} : Set ℝ)).isClosed).prod
      (isOpen_Ioo.sdiff isClosed_singleton)
  have hsat_Uc : satellitePosMeasure b Uᶜ = 0 := by
    have := isProbabilityMeasure_polarAngleMeasure hb.1 hb.2
    have hac := satPos_absolutelyContinuous_volume hb
    have hbad1 : volume {p : ℝ × ℝ | p.1 ∈ ({0, π / 2, π, 3 * π / 2, 2 * π} : Set ℝ)} = 0 := by
      have heq : {p : ℝ × ℝ | p.1 ∈ ({0, π / 2, π, 3 * π / 2, 2 * π} : Set ℝ)} =
          ({0, π / 2, π, 3 * π / 2, 2 * π} : Set ℝ) ×ˢ univ := by ext p; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod]
      have hf : volume ({0, π / 2, π, 3 * π / 2, 2 * π} : Set ℝ) = 0 :=
        (Set.toFinite _).measure_zero volume
      simp [hf]
    have hbad2 : volume ((univ : Set ℝ) ×ˢ ({ϕu} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hbad_pol :
        polarAngleMeasure b (Ioo (polarInclination b) (π - polarInclination b))ᶜ = 0 := by
      rw [polarAngleMeasure_def, withDensity_apply _ measurableSet_Ioo.compl]
      refine setLIntegral_eq_zero measurableSet_Ioo.compl fun ϕ hϕ ↦ ?_
      rw [Pi.zero_apply, polarAnglePDF_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hϕ,
        ENNReal.ofReal_zero]
    have hbad_az : azimuthMeasure (Ioo 0 (2 * π))ᶜ = 0 := by
      rw [azimuthMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc]
      have hsub : Icc 0 (2 * π) ∩ (Ioo 0 (2 * π))ᶜ = {0, 2 * π} := by
        ext x; simp only [mem_inter_iff, mem_Icc, mem_compl_iff, mem_Ioo, mem_insert_iff,
          mem_singleton_iff]; constructor
        · rintro ⟨⟨h1, h2⟩, hn⟩; by_contra hne; push Not at hne
          exact hn ⟨lt_of_le_of_ne h1 (Ne.symm hne.1), lt_of_le_of_ne h2 hne.2⟩
        · rintro (rfl | rfl)
          · exact ⟨⟨le_rfl, two_pi_pos.le⟩, fun h ↦ lt_irrefl 0 h.1⟩
          · exact ⟨⟨two_pi_pos.le, le_rfl⟩, fun h ↦ lt_irrefl _ h.2⟩
      have hfin0 : volume ({0, 2 * π} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
      rw [hsub, hfin0, mul_zero]
    have hsub : Uᶜ ⊆ ((Ioo 0 (2 * π))ᶜ ×ˢ univ) ∪ (univ ×ˢ (Ioo (polarInclination b)
        (π - polarInclination b))ᶜ) ∪
        {p : ℝ × ℝ | p.1 ∈ ({0, π / 2, π, 3 * π / 2, 2 * π} : Set ℝ)} ∪
        (univ ×ˢ ({ϕu} : Set ℝ)) := fun ⟨θ, ϕ⟩ hp ↦ by
      by_cases h1 : θ ∈ Ioo 0 (2 * π)
      · by_cases h2 : θ ∈ ({π / 2, π, 3 * π / 2} : Set ℝ)
        · left; right; simp only [mem_ofPred_eq]; simp at h2 ⊢; tauto
        · by_cases h3 : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b)
          · by_cases h4 : ϕ = ϕu
            · right; exact ⟨trivial, h4⟩
            · exact False.elim (hp ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
          · left; left; right; exact ⟨trivial, h3⟩
      · left; left; left; exact ⟨h1, trivial⟩
    refine measure_mono_null hsub (measure_union_null (measure_union_null (measure_union_null ?_ ?_)
      (hac hbad1)) (hac hbad2))
    · rw [satellitePosMeasure_def, Measure.prod_prod, hbad_az, zero_mul]
    · rw [satellitePosMeasure_def, Measure.prod_prod, hbad_pol, mul_zero]
  have hpre_eq : volume (U ∩ F ⁻¹' E) = 0 := by
    let Z : Set (ℝ × ℝ) := {x ∈ U | (fderiv ℝ F x).det = 0}
    let Ureg : Set (ℝ × ℝ) := {x ∈ U | (fderiv ℝ F x).det ≠ 0}
    have hsplit : U ∩ F ⁻¹' E ⊆ Z ∪ (Ureg ∩ F ⁻¹' E) := fun x ⟨hxU, hxE⟩ ↦ by
      by_cases hz : (fderiv ℝ F x).det = 0
      · exact Or.inl ⟨hxU, hz⟩
      · exact Or.inr ⟨⟨hxU, hz⟩, hxE⟩
    have hZ_null : volume Z = 0 := by
      let GMap : ℝ × ℝ → ℝ × ℝ := fun p ↦ (smoothA b ϕu a p, smoothUca ϕu p)
      let ZG : Set (ℝ × ℝ) := {x ∈ U | (fderiv ℝ GMap x).det = 0}
      have hZ_sub_ZG : Z ⊆ ZG := by
        intro x hx
        have hxU : x ∈ U := hx.1
        have hx0 : (fderiv ℝ F x).det = 0 := hx.2
        refine ⟨hxU, ?_⟩
        have hF_cd := contDiffAt_smoothDD (c := c) (v := v) (ϕu := ϕu) (a := a) hr hrR hb hxU.2.1
        have hΨ_diff : DifferentiableAt ℝ (psiMap r R c v) (F x) :=
          show DifferentiableAt ℝ (fun q : ℝ × ℝ ↦
              ((c * q.2 / (v * r)) * q.1, (r ^ 2 + R ^ 2 - c ^ 2 * q.2 ^ 2) / (2 * r * R)))
            (F x) by fun_prop
        have hG_eq : GMap = psiMap r R c v ∘ F :=
          funext fun p ↦ (psiMap_comp_smoothDD hr hrR hc hv p).symm
        rw [hG_eq, fderiv_comp x hΨ_diff (hF_cd.differentiableAt (by simp))]
        change LinearMap.det ((fderiv ℝ (psiMap r R c v) (F x)).toLinearMap.comp
          (fderiv ℝ F x).toLinearMap) = 0
        rw [LinearMap.det_comp, show LinearMap.det (fderiv ℝ F x).toLinearMap =
          (fderiv ℝ F x).det from rfl, hx0, mul_zero]
      have hZG_meas : MeasurableSet ZG := by
        have hmG : Measurable (fderiv ℝ GMap) := measurable_fderiv ℝ GMap
        exact hU_open.measurableSet.inter
          ((measurableSet_singleton (0 : ℝ)).preimage
            (ContinuousLinearMap.continuous_det.measurable.comp hmG))
      have hZG_null : volume ZG = 0 := by
        rw [Measure.volume_eq_prod, ← Measure.measurePreserving_swap.measure_preimage
          hZG_meas.nullMeasurableSet]
        refine Measure.measure_prod_null_of_ae_null (hZG_meas.preimage measurable_swap)
          (Eventually.of_forall fun ϕ ↦ ?_)
        by_cases hϕ : ϕ ∈ Ioo (polarInclination b) (π - polarInclination b) \ {ϕu}
        · have hslice : Prod.mk ϕ ⁻¹' (Prod.swap ⁻¹' ZG) =
              {θ ∈ Ioo 0 (2 * π) \ {π / 2, π, 3 * π / 2} |
                (fderiv ℝ GMap (θ, ϕ)).det = 0} := by
            ext θ
            simp only [ZG, U, mem_preimage, mem_ofPred_eq, Prod.swap_prod_mk, mem_prod]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, hϕ⟩, h3⟩⟩
          dsimp only; rw [Pi.zero_apply, hslice]
          exact (fderiv_gMap_det_nonzero_slices hb hϕu ha hϕ).measure_zero volume
        · have hslice : Prod.mk ϕ ⁻¹' (Prod.swap ⁻¹' ZG) = ∅ := by
            ext θ
            simp only [ZG, U, mem_preimage, mem_ofPred_eq, Prod.swap_prod_mk, mem_prod,
              mem_empty_iff_false, iff_false]
            rintro ⟨⟨_, h2⟩, _⟩
            exact hϕ h2
          dsimp only; rw [Pi.zero_apply, hslice, measure_empty]
      exact measure_mono_null hZ_sub_ZG hZG_null
    have hUreg_null : volume (Ureg ∩ F ⁻¹' E) = 0 := by
      have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant :=
        ⟨fun p ↦ by
          rw [Measure.volume_eq_prod]
          exact ((measurePreserving_add_left (volume : Measure ℝ) p.1).prod
            (measurePreserving_add_left (volume : Measure ℝ) p.2)).map_eq⟩
      have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := {}
      have hF_cd : ∀ x ∈ Ureg, ContDiffAt ℝ 1 F x := fun x hx ↦
        contDiffAt_smoothDD (c := c) (v := v) (a := a) hr hrR hb hx.1.2.1
      have hex_open : ∀ x : Ureg, ∃ V : Set (ℝ × ℝ), IsOpen V ∧ x.1 ∈ V ∧
          volume (V ∩ F ⁻¹' E) = 0 := fun ⟨x, hx⟩ ↦ by
        let A := fderiv ℝ F x
        have hA_det : A.det ≠ 0 := hx.2
        let m : ℝ≥0 := ⟨|A.det| / 2, by positivity⟩
        have hm_pos : 0 < m := by
          change (0 : ℝ) < |A.det| / 2; positivity
        have hm_lt : (m : ℝ≥0∞) < ENNReal.ofReal |A.det| := by
          rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (abs_pos.mpr hA_det)]
          exact half_lt_self (abs_pos.mpr hA_det)
        obtain ⟨δ₀, hδ₀, hδ₀_pos⟩ :=
          ((MeasureTheory.mul_le_addHaar_image_of_lt_det (μ := volume) A hm_lt).and
            self_mem_nhdsWithin).exists
        have hstrict := (hF_cd x hx).hasStrictFDerivAt_fderiv (by simp)
        obtain ⟨s, hs_nhds, hs_approx⟩ := hstrict.approximates_deriv_on_nhds (Or.inr hδ₀_pos)
        obtain ⟨V, hVs, hV_open, hxV⟩ := mem_nhds_iff.mp hs_nhds
        refine ⟨V, hV_open, hxV, ?_⟩
        have h_approx_sub : ApproximatesLinearOn F A (V ∩ F ⁻¹' E) δ₀ :=
          fun u hu v hv ↦ hs_approx u (hVs hu.1) v (hVs hv.1)
        have hle := hδ₀ (V ∩ F ⁻¹' E) F h_approx_sub
        have him : volume (F '' (V ∩ F ⁻¹' E)) = 0 :=
          measure_mono_null (image_subset_iff.mpr fun _ h ↦ h.2) hE0
        rw [him, nonpos_iff_eq_zero, mul_eq_zero] at hle
        exact hle.resolve_left (ENNReal.coe_ne_zero.mpr hm_pos.ne')
      choose V hV_open hxV hV_null using hex_open
      let S : Set (Set (ℝ × ℝ)) := Set.range V
      obtain ⟨T, hT_count, hT_sub, hT_eq⟩ := TopologicalSpace.isOpen_sUnion_countable S
        (by rintro _ ⟨x, rfl⟩; exact hV_open x)
      have hUreg_cov : Ureg ⊆ ⋃₀ T := fun x hx ↦ by
        rw [hT_eq]; exact mem_sUnion.mpr ⟨V ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hxV ⟨x, hx⟩⟩
      have h_sub : Ureg ∩ F ⁻¹' E ⊆ ⋃ t ∈ T, t ∩ F ⁻¹' E := fun x ⟨hx1, hx2⟩ ↦ by
        obtain ⟨t, ht, hxt⟩ := mem_sUnion.mp (hUreg_cov hx1)
        exact mem_biUnion ht ⟨hxt, hx2⟩
      refine measure_mono_null h_sub ((measure_biUnion_null_iff hT_count).mpr fun t ht ↦ ?_)
      obtain ⟨y, rfl⟩ := hT_sub ht
      exact hV_null y
    exact measure_mono_null hsplit (measure_union_null hZ_null hUreg_null)
  have hcond_ac : ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁) ≪
      satellitePosMeasure b := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [ProbabilityTheory.cond_apply (measurableSet_visibleCap_jd b ϕu σ₁)]
    have h0 : satellitePosMeasure b (visibleCap b ϕu σ₁ ∩ s) = 0 :=
      measure_mono_null inter_subset_right hs
    rw [h0, mul_zero]
  have hF_pre : (fun p : ℝ × ℝ ↦ (dopplerShift r R v b ϕu a p.1 p.2,
      propDelay r R c (centralAngle ϕu p.1 p.2))) ⁻¹' E ∩ U = F ⁻¹' E ∩ U := by
    ext p; constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩
    · have heq := smoothDD_eq_doppler_delay (r := r) (R := R) (c := c) (v := v) (ϕu := ϕu)
        hb ha h2.2.1
      dsimp only [F]; rwa [mem_preimage, heq]
    · have heq := smoothDD_eq_doppler_delay (r := r) (R := R) (c := c) (v := v) (ϕu := ϕu)
        hb ha h2.2.1
      dsimp only [F] at h1; rwa [mem_preimage, ← heq]
  have h_law_eq : (visibleDopplerCondMeasure b ϕu σ₁ a).map
      (fun ω ↦ (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω)) =
      (ProbabilityTheory.cond (satellitePosMeasure b) (visibleCap b ϕu σ₁)).map
        (fun p : ℝ × ℝ ↦ (dopplerShift r R v b ϕu a p.1 p.2,
          propDelay r R c (centralAngle ϕu p.1 p.2))) := by
    have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
    rw [visibleDopplerCondMeasure_eq_map_prod hb ϕu σ₁ ha]; ext s hs
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ (dopplerShift r R v b ϕu a p.1 p.2,
        propDelay r R c (centralAngle ϕu p.1 p.2))) := by
      simp only [dopplerShift_def, norm_lineOfSight_eq, centralAngle_def, directionAngle_def,
        propDelay_def]
      fun_prop
    rw [Measure.map_apply hF_m hs, Measure.map_apply hm1 hs, Measure.prod_apply_symm (hF_m hs),
      lintegral_dirac' _ (measurable_measure_prodMk_right (hF_m hs))]
    congr 1; ext p; simp [visibleDopplerRV_apply, visibleDelayRV_apply]
  rw [h_law_eq, Measure.map_apply (by
    simp only [dopplerShift_def, norm_lineOfSight_eq, centralAngle_def, directionAngle_def,
      propDelay_def]; fun_prop) hE]
  let G := fun p : ℝ × ℝ ↦ (dopplerShift r R v b ϕu a p.1 p.2,
    propDelay r R c (centralAngle ϕu p.1 p.2))
  have hsplit_Uc : G ⁻¹' E ⊆ (G ⁻¹' E ∩ U) ∪ Uᶜ := fun x hx ↦ by
    by_cases hxU : x ∈ U
    · exact Or.inl ⟨hx, hxU⟩
    · exact Or.inr hxU
  refine measure_mono_null hsplit_Uc (measure_union_null ?_ (hcond_ac hsat_Uc))
  rw [hF_pre]
  exact hcond_ac (satPos_absolutelyContinuous_volume hb (by rwa [inter_comm]))

/-- Conditional joint PDF `f_{\overline{V},\overline{T}|A}(\nu, \tau | a)` of visible
Doppler shift and propagation delay given direction mark `A = a` (`main.tex:518, 779`). -/
noncomputable def jointDelayDopplerCondPDF (r R c v b ϕu σ₁ a ν τ : ℝ) : ℝ :=
  (MeasureTheory.pdf
    (fun ω : (ℝ × ℝ) × ℝ ↦ (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω))
    (visibleDopplerCondMeasure b ϕu σ₁ a) volume (ν, τ)).toReal

theorem jointDelayDopplerCondPDF_def :
    jointDelayDopplerCondPDF = fun r R c v b ϕu σ₁ a ν τ ↦
      (MeasureTheory.pdf
        (fun ω : (ℝ × ℝ) × ℝ ↦ (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω))
        (visibleDopplerCondMeasure b ϕu σ₁ a) volume (ν, τ)).toReal := by rfl

theorem jointDelayDopplerCondPDF_apply (r R c v b ϕu σ₁ a ν τ : ℝ) :
    jointDelayDopplerCondPDF r R c v b ϕu σ₁ a ν τ =
      (MeasureTheory.pdf
        (fun ω : (ℝ × ℝ) × ℝ ↦ (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω))
        (visibleDopplerCondMeasure b ϕu σ₁ a) volume (ν, τ)).toReal := by rfl

theorem jointDelayDopplerCondPDF_nonneg (r R c v b ϕu σ₁ a ν τ : ℝ) :
    0 ≤ jointDelayDopplerCondPDF r R c v b ϕu σ₁ a ν τ :=
  ENNReal.toReal_nonneg

/-- `jointDelayDopplerCondPDF` vanishes a.e. outside `[-v, v] × [T(σmin), T(σ₁)]`. -/
theorem jointDelayDopplerCondPDF_ae_zero_of_notMem {r R c v b ϕu σ₁ a : ℝ} (hr : 0 < r)
    (hrR : r < R) (hc : 0 < c) (hv : 0 < v) (hb : b ∈ Ioc 0 (π / 2))
    (hϕu : ϕu ∈ Ioc 0 (π / 2)) (hσ₁ : σ₁ ∈ Ioo 0 (π / 2))
    (hvis : polarInclination b - ϕu < σ₁) (ha : a = 1 ∨ a = -1) :
    ∀ᵐ q : ℝ × ℝ ∂volume, q ∉ Icc (-v) v ×ˢ Icc (propDelay r R c (minCentralAngle b ϕu))
      (propDelay r R c σ₁) → jointDelayDopplerCondPDF r R c v b ϕu σ₁ a q.1 q.2 = 0 := by
  have := isProbabilityMeasure_satellitePosMeasure hb.1 hb.2
  have := isProbabilityMeasure_visibleSatMeasure hb ⟨hϕu.1.le, hϕu.2⟩
    ⟨hσ₁.1, hσ₁.2.le⟩ hvis
  have := isProbabilityMeasure_visibleDopplerCondMeasure hb ⟨hϕu.1.le, hϕu.2⟩
    ⟨hσ₁.1, hσ₁.2.le⟩ hvis ha
  have := hasPDF_visibleDelayDopplerCond hr hrR hc hv hb hϕu hσ₁ hvis ha
  let X : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun ω ↦
    (visibleDopplerRV r R v b ϕu ω, visibleDelayRV r R c ϕu ω)
  let Bswap : Set (ℝ × ℝ) :=
    Icc (-v) v ×ˢ Icc (propDelay r R c (minCentralAngle b ϕu)) (propDelay r R c σ₁)
  have hm_B : MeasurableSet Bswap := measurableSet_Icc.prod measurableSet_Icc
  have hm_X : Measurable X :=
    (measurable_visibleDopplerRV_jd r R v b ϕu).prodMk (measurable_visibleDelayRV_jd r R c ϕu)
  have h_ae_mem : ∀ᵐ ω ∂(visibleDopplerCondMeasure b ϕu σ₁ a), X ω ∈ Bswap := by
    have hsat_cap : ∀ᵐ ω ∂(visibleSatMeasure b ϕu σ₁), ω.1 ∈ visibleCap b ϕu σ₁ := by
      rw [ae_iff, visibleSatMeasure_def, ProbabilityTheory.cond_apply
        (measurable_fst (measurableSet_visibleCap_jd b ϕu σ₁)),
        show (Prod.fst ⁻¹' visibleCap b ϕu σ₁) ∩ {ω | ¬ω.1 ∈ visibleCap b ϕu σ₁} = ∅ from
          eq_empty_of_forall_notMem fun _ ⟨h1, h2⟩ ↦ h2 h1, measure_empty, mul_zero]
    have hcond_cap : ∀ᵐ ω ∂(visibleDopplerCondMeasure b ϕu σ₁ a), ω.1 ∈ visibleCap b ϕu σ₁ := by
      rw [ae_iff, visibleDopplerCondMeasure_def, ProbabilityTheory.cond_apply
        (measurableSet_eq_fun (by simp only [visibleMarkRV_def]; fun_prop) measurable_const)]
      have h0 : visibleSatMeasure b ϕu σ₁ {ω | ¬ω.1 ∈ visibleCap b ϕu σ₁} = 0 :=
        ae_iff.mp hsat_cap
      rw [measure_mono_null inter_subset_right h0, mul_zero]
    exact hcond_cap.mono fun ω hω ↦ by
      have h0 : 0 ≤ minCentralAngle b ϕu := minCentralAngle_apply b ϕu ▸ le_max_left _ _
      have hlt_s : minCentralAngle b ϕu < σ₁ := minCentralAngle_apply b ϕu ▸ max_lt hσ₁.1 hvis
      have hπ : σ₁ ≤ π := hσ₁.2.le.trans (by linarith [pi_pos])
      have hσ : centralAngle ϕu ω.1.1 ω.1.2 ∈ Icc (minCentralAngle b ϕu) σ₁ :=
        image_centralAngle_visibleCap hb.1.le hb.2 hϕu.1.le hϕu.2 hσ₁.2.le hvis.le ▸
          ⟨ω.1, hω, rfl⟩
      have hmono := (strictMonoOn_propDelay hr hrR hc h0 hπ).monotoneOn
      dsimp only [X]
      rw [visibleDopplerRV_apply, visibleDelayRV_apply]
      exact ⟨abs_le.mp (abs_dopplerShift_le_jd hr hrR hv.le b ϕu ω.2 ω.1.1 ω.1.2),
        ⟨hmono ⟨le_rfl, hlt_s.le⟩ hσ hσ.1, hmono hσ ⟨hlt_s.le, le_rfl⟩ hσ.2⟩⟩
  have h_map0 : (visibleDopplerCondMeasure b ϕu σ₁ a).map X Bswapᶜ = 0 := by
    rw [Measure.map_apply hm_X hm_B.compl]
    exact ae_iff.mp h_ae_mem
  have hl0 : ∫⁻ q in Bswapᶜ, pdf X (visibleDopplerCondMeasure b ϕu σ₁ a) volume q ∂volume = 0 := by
    rw [← MeasureTheory.map_eq_setLIntegral_pdf X (visibleDopplerCondMeasure b ϕu σ₁ a) volume]
    exacts [h_map0, hm_B.compl]
  have hae0 := (setLIntegral_eq_zero_iff' hm_B.compl
    (measurable_pdf X (visibleDopplerCondMeasure b ϕu σ₁ a) volume).aemeasurable).mp hl0
  filter_upwards [hae0] with q hq hn
  rw [jointDelayDopplerCondPDF_apply]
  change (pdf X (visibleDopplerCondMeasure b ϕu σ₁ a) volume q).toReal = 0
  rw [hq hn, ENNReal.toReal_zero]

end Papers.arxiv_2507_20255
