module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Surface-Encoded Partial
   Coherence Transformation: Modeling Source Coherence Effects in Wave Optics", arXiv:2505.17754
   (v1), https://arxiv.org/abs/2505.17754. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2505_17754.Defs

import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Regime Scaling, Discrete Matrix Operators, Multi-Surface Cascades, and Segmented Telescopes

Physical regime scaling, discrete matrix operators, multi-surface cascade complexity bounds, and
segmented-mirror stellar coherence transformation for Surface-Encoded Coherence Transformation
(SECT) from `arXiv:2505.17754v1` (`PCT_12.tex`, Sections 3 and 5 and Appendix B).

## Main declarations

* `Papers.«arxiv-2505.17754».rayleighRange`, `Papers.«arxiv-2505.17754».relativeImportanceEta`,
  `Papers.«arxiv-2505.17754».paraxialWavefrontPhaseError_le`,
  `Papers.«arxiv-2505.17754».paraxialPathError_le_div_twenty`,
  `Papers.«arxiv-2505.17754».gaussianSchellCoherenceRadius`: Rayleigh range, `[0, 1]` dominance
  parameter `η` and regime limits, `λ / 20` paraxial path bounds, and scaling hierarchies.
* `Papers.«arxiv-2505.17754».Grid2D`, `Papers.«arxiv-2505.17754».gridPoint`,
  `Papers.«arxiv-2505.17754».discreteSurfaceMatrix`,
  `Papers.«arxiv-2505.17754».discreteStationarySurfaceMatrix`,
  `Papers.«arxiv-2505.17754».discretePropMatrix`,
  `Papers.«arxiv-2505.17754».discreteFresnelMatrix`,
  `Papers.«arxiv-2505.17754».discreteCurvedPropMatrix`,
  `Papers.«arxiv-2505.17754».discreteTotalMatrix`,
  `Papers.«arxiv-2505.17754».multiSurfaceCascade`,
  `Papers.«arxiv-2505.17754».multiSurface_complexity_lt`: discrete SECT operators, `PosSemidef`
  preservation, contractive `L²` cascades, and `M N² log₂ N < N^{2M}`.
* `Papers.«arxiv-2505.17754».stellarPupilCoherence`,
  `Papers.«arxiv-2505.17754».segmentedMirrorPhase`,
  `Papers.«arxiv-2505.17754».segmentedSurfaceTransform`,
  `Papers.«arxiv-2505.17754».fraunhoferKernel`, `Papers.«arxiv-2505.17754».focalPlaneCoherence`,
  `Papers.«arxiv-2505.17754».focalPlanePSF`,
  `Papers.«arxiv-2505.17754».focalPlanePSF_im_eq_zero_and_re_nonneg`: stellar pupil coherence,
  segmented-mirror piston encoding, and real nonnegativity of the aberrated focal-plane PSF.

## Source correspondence

Corresponds to `arXiv:2505.17754v1` (`PCT_12.tex`), Section 3 (`\label{sec:relative_importance}`,
`\label{fig:Regions_of_Validity_for_Paraxial_Approximation}`, `\label{table:relativeImportance}`),
Section 5 (Sections 5.1--5.5), and Appendix B
(`\label{appendix:Stellar_Coherence_Transformation}`, `\label{eq:mutual_coherence}`). Proved under
standard Lean axioms. No source discrepancies apply to these sections.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Real
open scoped ComplexOrder ENNReal FourierTransform InnerProductSpace Matrix Topology

namespace Papers.arxiv_2505_17754

/-! ### Section 3: Relative Importance Parameter `η` and Regime Scaling
(`PCT_12.tex`, `\label{sec:relative_importance}`, L815--1020) -/

/-- Coherence Rayleigh range `z_R = ρ_s² / λ` for post-surface coherence length `ρ_s` and
wavelength `λ`. -/
def rayleighRange (ρ_s lam : ℝ) : ℝ := ρ_s ^ 2 / lam
theorem rayleighRange_def : rayleighRange = fun ρ_s lam ↦ ρ_s ^ 2 / lam := by
  unfold rayleighRange; rfl
@[simp, grind =] theorem rayleighRange_apply (ρ_s lam : ℝ) :
    rayleighRange ρ_s lam = ρ_s ^ 2 / lam := by unfold rayleighRange; rfl
theorem rayleighRange_pos {ρ_s lam : ℝ} (hρ : 0 < ρ_s) (hlam : 0 < lam) :
    0 < rayleighRange ρ_s lam := by rw [rayleighRange_apply]; positivity

/-- Dimensionless relative-importance parameter `η = |ρ_i - ρ_s| / |ρ_i - ρ_d|` quantifying the
surface contribution relative to total coherence change from `ρ_i` through `ρ_s` to `ρ_d`. -/
def relativeImportanceEta (ρ_i ρ_s ρ_d : ℝ) : ℝ := |ρ_i - ρ_s| / |ρ_i - ρ_d|
theorem relativeImportanceEta_def :
    relativeImportanceEta = fun ρ_i ρ_s ρ_d ↦ |ρ_i - ρ_s| / |ρ_i - ρ_d| := by
  unfold relativeImportanceEta; rfl
@[simp, grind =] theorem relativeImportanceEta_apply (ρ_i ρ_s ρ_d : ℝ) :
    relativeImportanceEta ρ_i ρ_s ρ_d = |ρ_i - ρ_s| / |ρ_i - ρ_d| := by
  unfold relativeImportanceEta; rfl
theorem relativeImportanceEta_nonneg (ρ_i ρ_s ρ_d : ℝ) :
    0 ≤ relativeImportanceEta ρ_i ρ_s ρ_d := by rw [relativeImportanceEta_apply]; positivity

/-- Under monotone ordering (`ρ_s` between `ρ_i` and `ρ_d`) with `ρ_i ≠ ρ_d`, `η ≤ 1`. -/
theorem relativeImportanceEta_le_one_of_between {ρ_i ρ_s ρ_d : ℝ} (hne : ρ_i ≠ ρ_d)
    (hbet : (ρ_d ≤ ρ_s ∧ ρ_s ≤ ρ_i) ∨ (ρ_i ≤ ρ_s ∧ ρ_s ≤ ρ_d)) :
    relativeImportanceEta ρ_i ρ_s ρ_d ≤ 1 := by
  rw [relativeImportanceEta_apply, div_le_one (abs_sub_pos.mpr hne)]
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith
/-- Characterization of negligible surface modification (`η = 0 ↔ ρ_s = ρ_i`) when `ρ_i ≠ ρ_d`. -/
theorem relativeImportanceEta_eq_zero_iff {ρ_i ρ_s ρ_d : ℝ} (hne : ρ_i ≠ ρ_d) :
    relativeImportanceEta ρ_i ρ_s ρ_d = 0 ↔ ρ_s = ρ_i := by
  rw [relativeImportanceEta_apply, div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero,
    sub_eq_zero]
  exact ⟨fun h ↦ h.elim Eq.symm (fun h' ↦ absurd h' hne), fun h ↦ Or.inl h.symm⟩
/-- Characterization of negligible propagation modification (`η = 1 ↔ ρ_s = ρ_d`) under monotone
ordering between `ρ_i` and `ρ_d` with `ρ_i ≠ ρ_d`. -/
theorem relativeImportanceEta_eq_one_iff_of_between {ρ_i ρ_s ρ_d : ℝ} (hne : ρ_i ≠ ρ_d)
    (hbet : (ρ_d ≤ ρ_s ∧ ρ_s ≤ ρ_i) ∨ (ρ_i ≤ ρ_s ∧ ρ_s ≤ ρ_d)) :
    relativeImportanceEta ρ_i ρ_s ρ_d = 1 ↔ ρ_s = ρ_d := by
  rw [relativeImportanceEta_apply, div_eq_one_iff_eq (abs_sub_pos.mpr hne).ne']
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Midpoint evaluation `η = 1 / 2` when `ρ_s = (ρ_i + ρ_d) / 2` and `ρ_i ≠ ρ_d`. -/
theorem relativeImportanceEta_midpoint {ρ_i ρ_d : ℝ} (hne : ρ_i ≠ ρ_d) :
    relativeImportanceEta ρ_i ((ρ_i + ρ_d) / 2) ρ_d = 1 / 2 := by
  rw [relativeImportanceEta_apply, show ρ_i - (ρ_i + ρ_d) / 2 = (ρ_i - ρ_d) / 2 by ring,
    abs_div, Nat.abs_ofNat]
  have hpos : |ρ_i - ρ_d| ≠ 0 := (abs_sub_pos.mpr hne).ne'
  field_simp [hpos]

/-- Near-field dominance limit: as `ρ_d → ρ_s` with `ρ_i ≠ ρ_s`, `η → 1`. -/
theorem tendsto_relativeImportanceEta_nearField {ρ_i ρ_s : ℝ} (hne : ρ_i ≠ ρ_s) :
    Tendsto (fun ρ_d ↦ relativeImportanceEta ρ_i ρ_s ρ_d) (𝓝 ρ_s) (𝓝 1) := by
  have hcont : ContinuousAt (fun ρ_d : ℝ ↦ |ρ_i - ρ_s| / |ρ_i - ρ_d|) ρ_s :=
    continuousAt_const.div (continuous_const.sub continuous_id).abs.continuousAt
      (abs_sub_pos.mpr hne).ne'
  simpa only [relativeImportanceEta_apply, div_self (abs_sub_pos.mpr hne).ne'] using hcont.tendsto

/-- Smooth-surface dominance limit: as `ρ_s → ρ_i` with `ρ_i ≠ ρ_d`, `η → 0`. -/
theorem tendsto_relativeImportanceEta_smoothSurface {ρ_i ρ_d : ℝ} (hne : ρ_i ≠ ρ_d) :
    Tendsto (fun ρ_s ↦ relativeImportanceEta ρ_i ρ_s ρ_d) (𝓝 ρ_i) (𝓝 0) := by
  have hcont : ContinuousAt (fun ρ_s : ℝ ↦ |ρ_i - ρ_s| / |ρ_i - ρ_d|) ρ_i :=
    (continuous_const.sub continuous_id).abs.continuousAt.div continuousAt_const
      (abs_sub_pos.mpr hne).ne'
  simpa only [relativeImportanceEta_apply, sub_self, abs_zero, zero_div] using hcont.tendsto

/-- Far-field asymptotic dominance limit: as `ρ_d → +∞` at fixed `ρ_i, ρ_s`, `η → 0`. -/
theorem tendsto_relativeImportanceEta_farField (ρ_i ρ_s : ℝ) :
    Tendsto (fun ρ_d ↦ relativeImportanceEta ρ_i ρ_s ρ_d) atTop (𝓝 0) := by
  have hsub : Tendsto (fun ρ_d : ℝ ↦ ρ_d - ρ_i) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-ρ_i) tendsto_id
  have habs : Tendsto (fun ρ_d : ℝ ↦ |ρ_i - ρ_d|) atTop atTop := by
    simpa only [Function.comp_def, abs_sub_comm] using tendsto_abs_atTop_atTop.comp hsub
  simpa only [relativeImportanceEta_apply] using tendsto_const_nhds.div_atTop habs

/-- Fourth-order paraxial wavefront phase error bound for `z > 0` and `λ > 0`. -/
theorem paraxialWavefrontPhaseError_le {z lam : ℝ} (hz : 0 < z) (hlam : 0 < lam) (Δr : Plane2D) :
    wavenumber lam * (paraxialAxialDistance z Δr - exactAxialDistance z Δr) ≤
      Real.pi * ‖Δr‖ ^ 4 / (4 * lam * z ^ 3) := by
  have hk : 0 ≤ wavenumber lam := by rw [wavenumber_apply]; positivity
  calc wavenumber lam * (paraxialAxialDistance z Δr - exactAxialDistance z Δr)
      ≤ wavenumber lam * (‖Δr‖ ^ 4 / (8 * z ^ 3)) :=
        mul_le_mul_of_nonneg_left (paraxialAxialDistance_sub_exactAxialDistance_bounds hz Δr).2 hk
    _ = Real.pi * ‖Δr‖ ^ 4 / (4 * lam * z ^ 3) := by
        rw [wavenumber_apply]; field_simp [hlam.ne', hz.ne']; ring

/-- Quartic remainder criterion for `λ / 20` paraxial optical path accuracy (`z > 0`). -/
theorem paraxialPathError_le_div_twenty_of_quartic {z lam : ℝ} (hz : 0 < z) {Δr : Plane2D}
    (hq : ‖Δr‖ ^ 4 / (8 * z ^ 3) ≤ lam / 20) :
    paraxialAxialDistance z Δr - exactAxialDistance z Δr ≤ lam / 20 :=
  (paraxialAxialDistance_sub_exactAxialDistance_bounds hz Δr).2.trans hq

/-- Lateral-to-axial ratio criterion (`‖Δr‖ ≤ 0.2 z`) for `λ / 20` paraxial optical path accuracy
when `0 < z` and `z ≤ 250 λ` (and hence whenever `λ > 0` and `z ≤ 125 λ / 2`). -/
theorem paraxialPathError_le_div_twenty {z lam : ℝ} (hz : 0 < z) {Δr : Plane2D}
    (hratio : ‖Δr‖ ≤ (1 / 5 : ℝ) * z) (hz_le : z ≤ 250 * lam) :
    paraxialAxialDistance z Δr - exactAxialDistance z Δr ≤ lam / 20 := by
  refine paraxialPathError_le_div_twenty_of_quartic hz ?_
  have hpow : ‖Δr‖ ^ 4 ≤ ((1 / 5 : ℝ) * z) ^ 4 := pow_le_pow_left₀ (norm_nonneg Δr) hratio 4
  calc ‖Δr‖ ^ 4 / (8 * z ^ 3)
      ≤ ((1 / 5 : ℝ) * z) ^ 4 / (8 * z ^ 3) := div_le_div_of_nonneg_right hpow (by positivity)
    _ = z / 5000 := by field_simp [hz.ne']; ring
    _ ≤ (250 * lam) / 5000 := div_le_div_of_nonneg_right hz_le (by positivity)
    _ = lam / 20 := by ring
/-- Under `0 < z`, `0 < λ`, `‖Δr‖ ≤ (1 / 5) z`, and `z ≤ 250 λ`, the optical path error is at most
`λ / 20` and the wavefront phase error is at most `π / 10`. -/
theorem paraxialWavefrontPhaseError_le_pi_div_ten {z lam : ℝ} (hz : 0 < z) (hlam : 0 < lam)
    {Δr : Plane2D} (hratio : ‖Δr‖ ≤ (1 / 5 : ℝ) * z) (hz_le : z ≤ 250 * lam) :
    paraxialAxialDistance z Δr - exactAxialDistance z Δr ≤ lam / 20 ∧
      wavenumber lam * (paraxialAxialDistance z Δr - exactAxialDistance z Δr) ≤ Real.pi / 10 := by
  have hpath := paraxialPathError_le_div_twenty hz hratio hz_le
  refine ⟨hpath, ?_⟩
  have hk : 0 ≤ wavenumber lam := by rw [wavenumber_apply]; positivity
  calc wavenumber lam * (paraxialAxialDistance z Δr - exactAxialDistance z Δr)
      ≤ wavenumber lam * (lam / 20) := mul_le_mul_of_nonneg_left hpath hk
    _ = Real.pi / 10 := by rw [wavenumber_apply]; field_simp [hlam.ne']; ring

/-- Smooth-surface coherence-length scaling ratio `ρ_s / ρ_i ≈ 1` (`σ_s ≫ λ`). -/
def smoothSurfaceRatio : ℝ := 1
@[simp, grind =] theorem smoothSurfaceRatio_eq : smoothSurfaceRatio = 1 := by
  unfold smoothSurfaceRatio; rfl
/-- Moderately rough surface coherence-length scaling ratio `ρ_s / ρ_i ≈ σ_s / λ` (`σ_s ≈ λ`). -/
def moderateRoughSurfaceRatio (σ_s lam : ℝ) : ℝ := σ_s / lam
theorem moderateRoughSurfaceRatio_def : moderateRoughSurfaceRatio = fun σ_s lam ↦ σ_s / lam := by
  unfold moderateRoughSurfaceRatio; rfl
@[simp, grind =] theorem moderateRoughSurfaceRatio_apply (σ_s lam : ℝ) :
    moderateRoughSurfaceRatio σ_s lam = σ_s / lam := by unfold moderateRoughSurfaceRatio; rfl
/-- Very rough surface coherence-length scaling ratio `ρ_s / ρ_i ≈ (σ_s / λ)²` (`σ_s ≪ λ`). -/
def veryRoughSurfaceRatio (σ_s lam : ℝ) : ℝ := (σ_s / lam) ^ 2
theorem veryRoughSurfaceRatio_def : veryRoughSurfaceRatio = fun σ_s lam ↦ (σ_s / lam) ^ 2 := by
  unfold veryRoughSurfaceRatio; rfl
@[simp, grind =] theorem veryRoughSurfaceRatio_apply (σ_s lam : ℝ) :
    veryRoughSurfaceRatio σ_s lam = (σ_s / lam) ^ 2 := by unfold veryRoughSurfaceRatio; rfl
theorem surfaceRoughnessRatio_strict_hierarchy {σ_s lam : ℝ} (hσ : 0 < σ_s) (hsub : σ_s < lam) :
    0 < veryRoughSurfaceRatio σ_s lam ∧
      veryRoughSurfaceRatio σ_s lam < moderateRoughSurfaceRatio σ_s lam ∧
      moderateRoughSurfaceRatio σ_s lam < smoothSurfaceRatio := by
  have hlam : 0 < lam := hσ.trans hsub
  have hq_pos : 0 < σ_s / lam := div_pos hσ hlam
  have hq_lt_one : σ_s / lam < 1 := (div_lt_one hlam).mpr hsub
  rw [veryRoughSurfaceRatio_apply, moderateRoughSurfaceRatio_apply, smoothSurfaceRatio_eq]
  exact ⟨sq_pos_of_pos hq_pos, by simpa only [sq] using mul_lt_of_lt_one_right hq_pos hq_lt_one,
    hq_lt_one⟩

/-- Near-field propagation coherence-length scaling ratio `ρ_d / ρ_s ≈ 1` (`z ≪ z_R`). -/
def nearFieldPropRatio : ℝ := 1
@[simp, grind =] theorem nearFieldPropRatio_eq : nearFieldPropRatio = 1 := by
  unfold nearFieldPropRatio; rfl
/-- Transition-region propagation scaling ratio `ρ_d / ρ_s ≈ √(z / z_R)` (`z ≈ z_R`). -/
def transitionPropRatio (z z_R : ℝ) : ℝ := Real.sqrt (z / z_R)
theorem transitionPropRatio_def : transitionPropRatio = fun z z_R ↦ Real.sqrt (z / z_R) := by
  unfold transitionPropRatio; rfl
@[simp, grind =] theorem transitionPropRatio_apply (z z_R : ℝ) :
    transitionPropRatio z z_R = Real.sqrt (z / z_R) := by unfold transitionPropRatio; rfl
/-- Far-field propagation coherence-length scaling ratio `ρ_d / ρ_s ≈ z / z_R` (`z ≫ z_R`). -/
def farFieldPropRatio (z z_R : ℝ) : ℝ := z / z_R
theorem farFieldPropRatio_def : farFieldPropRatio = fun z z_R ↦ z / z_R := by
  unfold farFieldPropRatio; rfl
@[simp, grind =] theorem farFieldPropRatio_apply (z z_R : ℝ) :
    farFieldPropRatio z z_R = z / z_R := by unfold farFieldPropRatio; rfl

/-- Beyond the Rayleigh range (`0 < z_R < z`), `1 < √(z / z_R) < z / z_R`. -/
theorem propRatio_strict_hierarchy {z z_R : ℝ} (hz_R : 0 < z_R) (hfar : z_R < z) :
    nearFieldPropRatio < transitionPropRatio z z_R ∧
      transitionPropRatio z z_R < farFieldPropRatio z z_R := by
  have hq : 1 < z / z_R := (one_lt_div hz_R).mpr hfar
  have hsqrt_gt : 1 < Real.sqrt (z / z_R) := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  rw [nearFieldPropRatio_eq, transitionPropRatio_apply, farFieldPropRatio_apply]
  refine ⟨hsqrt_gt, ?_⟩
  calc Real.sqrt (z / z_R)
      < Real.sqrt (z / z_R) * Real.sqrt (z / z_R) :=
        lt_mul_of_one_lt_right (zero_lt_one.trans hsqrt_gt) hsqrt_gt
    _ = z / z_R := Real.mul_self_sqrt (zero_le_one.trans hq.le)

/-- Continuous Gaussian--Schell coherence-length evolution `ρ_d(z) = ρ_s √(1 + (z / z_R)²)`. -/
def gaussianSchellCoherenceRadius (ρ_s z z_R : ℝ) : ℝ := ρ_s * Real.sqrt (1 + (z / z_R) ^ 2)
theorem gaussianSchellCoherenceRadius_def :
    gaussianSchellCoherenceRadius = fun ρ_s z z_R ↦ ρ_s * Real.sqrt (1 + (z / z_R) ^ 2) := by
  unfold gaussianSchellCoherenceRadius; rfl
@[simp, grind =] theorem gaussianSchellCoherenceRadius_apply (ρ_s z z_R : ℝ) :
    gaussianSchellCoherenceRadius ρ_s z z_R = ρ_s * Real.sqrt (1 + (z / z_R) ^ 2) := by
  unfold gaussianSchellCoherenceRadius; rfl
theorem gaussianSchellCoherenceRadius_zero (ρ_s z_R : ℝ) :
    gaussianSchellCoherenceRadius ρ_s 0 z_R = ρ_s := by simp [gaussianSchellCoherenceRadius_apply]

/-- At the Rayleigh range `z = z_R ≠ 0`, coherence radius equals `√2 * ρ_s`. -/
theorem gaussianSchellCoherenceRadius_self (ρ_s : ℝ) {z_R : ℝ} (hz_R : z_R ≠ 0) :
    gaussianSchellCoherenceRadius ρ_s z_R z_R = Real.sqrt 2 * ρ_s := by
  rw [gaussianSchellCoherenceRadius_apply, div_self hz_R, one_pow, one_add_one_eq_two, mul_comm]

/-- Far-field linear divergence asymptotics of `gaussianSchellCoherenceRadius` (`ρ_s > 0`,
`z_R > 0`). -/
theorem tendsto_gaussianSchellCoherenceRadius_farField {ρ_s z_R : ℝ} (hρ : 0 < ρ_s)
    (hz_R : 0 < z_R) :
    Tendsto (fun z ↦ gaussianSchellCoherenceRadius ρ_s z z_R / (ρ_s * (z / z_R)))
      atTop (𝓝 1) := by
  have h_inv : Tendsto (fun z : ℝ ↦ (z_R / z) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by positivity : 2 ≠ 0)] using
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun z : ℝ ↦ z_R / z) atTop (𝓝 0)).pow 2
  have h_sqrt : Tendsto (fun z : ℝ ↦ Real.sqrt ((z_R / z) ^ 2 + 1)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, zero_add, Real.sqrt_one] using
      (Real.continuous_sqrt.continuousAt.tendsto).comp
        (h_inv.add (tendsto_const_nhds (x := (1 : ℝ))))
  refine h_sqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hq_pos : 0 < z / z_R := div_pos hz hz_R
  calc Real.sqrt ((z_R / z) ^ 2 + 1)
      = Real.sqrt ((1 + (z / z_R) ^ 2) / (z / z_R) ^ 2) := by
          congr 1; field_simp [hz.ne', hz_R.ne']
    _ = Real.sqrt (1 + (z / z_R) ^ 2) / Real.sqrt ((z / z_R) ^ 2) :=
          Real.sqrt_div (by positivity) _
    _ = Real.sqrt (1 + (z / z_R) ^ 2) / (z / z_R) := by rw [Real.sqrt_sq hq_pos.le]
    _ = gaussianSchellCoherenceRadius ρ_s z z_R / (ρ_s * (z / z_R)) := by
          rw [gaussianSchellCoherenceRadius_apply, mul_div_mul_left _ _ hρ.ne']

/-! ### Section 5: Discrete Matrix Formulation and Multi-Surface Optical Cascade
(`PCT_12.tex`, L1193--1311) -/

/-- Two-dimensional `N × N` transverse sampling grid `Fin N × Fin N`. -/
abbrev Grid2D (N : ℕ) : Type := Fin N × Fin N

/-- Transverse grid sampling point `(m Δx, n Δy) ∈ ℝ²` associated with grid index `p = (m, n)`. -/
def gridPoint {N : ℕ} (Δx Δy : ℝ) (p : Grid2D N) : Plane2D := !₂[(p.1 : ℝ) * Δx, (p.2 : ℝ) * Δy]
theorem gridPoint_def {N : ℕ} (Δx Δy : ℝ) :
    gridPoint (N := N) Δx Δy = fun p ↦ !₂[(p.1 : ℝ) * Δx, (p.2 : ℝ) * Δy] := by
  unfold gridPoint; rfl
@[simp, grind =] theorem gridPoint_apply {N : ℕ} (Δx Δy : ℝ) (p : Grid2D N) :
    gridPoint Δx Δy p = !₂[(p.1 : ℝ) * Δx, (p.2 : ℝ) * Δy] := by unfold gridPoint; rfl

/-- Discretized surface-encoded coherence matrix `[C_S]_{p, q} = K_S(r_p, r_q) Δx Δy`. -/
def discreteSurfaceMatrix {N : ℕ} (K_S : Plane2D → Plane2D → ℂ) (Δx Δy : ℝ) :
    Matrix (Grid2D N) (Grid2D N) ℂ :=
  fun p q ↦ K_S (gridPoint Δx Δy p) (gridPoint Δx Δy q) * ((Δx * Δy : ℝ) : ℂ)
theorem discreteSurfaceMatrix_def {N : ℕ} (K_S : Plane2D → Plane2D → ℂ) (Δx Δy : ℝ) :
    discreteSurfaceMatrix (N := N) K_S Δx Δy =
      fun p q ↦ K_S (gridPoint Δx Δy p) (gridPoint Δx Δy q) * ((Δx * Δy : ℝ) : ℂ) := by
  unfold discreteSurfaceMatrix; rfl
@[simp, grind =] theorem discreteSurfaceMatrix_apply {N : ℕ} (K_S : Plane2D → Plane2D → ℂ)
    (Δx Δy : ℝ) (p q : Grid2D N) : discreteSurfaceMatrix K_S Δx Δy p q =
      K_S (gridPoint Δx Δy p) (gridPoint Δx Δy q) * ((Δx * Δy : ℝ) : ℂ) := by
  unfold discreteSurfaceMatrix; rfl

/-- Discretized stationary surface coherence matrix
`[C_S]_{p, q} = k_S((m - i) Δx, (n - j) Δy) Δx Δy`. -/
def discreteStationarySurfaceMatrix {N : ℕ} (k_S : Plane2D → ℂ) (Δx Δy : ℝ) :
    Matrix (Grid2D N) (Grid2D N) ℂ := fun p q ↦
  k_S !₂[((p.1 : ℝ) - (q.1 : ℝ)) * Δx, ((p.2 : ℝ) - (q.2 : ℝ)) * Δy] * ((Δx * Δy : ℝ) : ℂ)
theorem discreteStationarySurfaceMatrix_def {N : ℕ} (k_S : Plane2D → ℂ) (Δx Δy : ℝ) :
    discreteStationarySurfaceMatrix (N := N) k_S Δx Δy = fun p q ↦
      k_S !₂[((p.1 : ℝ) - (q.1 : ℝ)) * Δx, ((p.2 : ℝ) - (q.2 : ℝ)) * Δy] *
        ((Δx * Δy : ℝ) : ℂ) := by unfold discreteStationarySurfaceMatrix; rfl
@[simp, grind =] theorem discreteStationarySurfaceMatrix_apply {N : ℕ} (k_S : Plane2D → ℂ)
    (Δx Δy : ℝ) (p q : Grid2D N) : discreteStationarySurfaceMatrix k_S Δx Δy p q =
      k_S !₂[((p.1 : ℝ) - (q.1 : ℝ)) * Δx, ((p.2 : ℝ) - (q.2 : ℝ)) * Δy] *
        ((Δx * Δy : ℝ) : ℂ) := by unfold discreteStationarySurfaceMatrix; rfl

/-- Discretized planar propagation matrix `[P_z]_{p, q} = h(r_p, r_q) Δx Δy`. -/
def discretePropMatrix {N : ℕ} (h : Plane2D → Plane2D → ℂ) (Δx Δy : ℝ) :
    Matrix (Grid2D N) (Grid2D N) ℂ :=
  fun p q ↦ h (gridPoint Δx Δy p) (gridPoint Δx Δy q) * ((Δx * Δy : ℝ) : ℂ)
theorem discretePropMatrix_def {N : ℕ} (h : Plane2D → Plane2D → ℂ) (Δx Δy : ℝ) :
    discretePropMatrix (N := N) h Δx Δy =
      fun p q ↦ h (gridPoint Δx Δy p) (gridPoint Δx Δy q) * ((Δx * Δy : ℝ) : ℂ) := by
  unfold discretePropMatrix; rfl
@[simp, grind =] theorem discretePropMatrix_apply {N : ℕ} (h : Plane2D → Plane2D → ℂ) (Δx Δy : ℝ)
    (p q : Grid2D N) : discretePropMatrix h Δx Δy p q =
      h (gridPoint Δx Δy p) (gridPoint Δx Δy q) * ((Δx * Δy : ℝ) : ℂ) := by
  unfold discretePropMatrix; rfl

/-- Discretized Fresnel propagation matrix with Cartesian coordinate differences
`(m Δx - i Δx)² + (n Δy - j Δy)²`. -/
def discreteFresnelMatrix {N : ℕ} (z lam Δx Δy : ℝ) : Matrix (Grid2D N) (Grid2D N) ℂ := fun p q ↦
  (Complex.exp (Complex.I * ((wavenumber lam * z : ℝ) : ℂ)) / (Complex.I * ((lam * z : ℝ) : ℂ))) *
    Complex.exp (Complex.I * (((wavenumber lam / (2 * z)) *
      (((p.1 : ℝ) * Δx - (q.1 : ℝ) * Δx) ^ 2 +
        ((p.2 : ℝ) * Δy - (q.2 : ℝ) * Δy) ^ 2) : ℝ) : ℂ)) * ((Δx * Δy : ℝ) : ℂ)
theorem discreteFresnelMatrix_def {N : ℕ} (z lam Δx Δy : ℝ) :
    discreteFresnelMatrix (N := N) z lam Δx Δy = fun p q ↦
      (exp (I * ((wavenumber lam * z : ℝ) : ℂ)) / (I * ((lam * z : ℝ) : ℂ))) *
        exp (I * (((wavenumber lam / (2 * z)) * (((p.1 : ℝ) * Δx - (q.1 : ℝ) * Δx) ^ 2 +
          ((p.2 : ℝ) * Δy - (q.2 : ℝ) * Δy) ^ 2) : ℝ) : ℂ)) * ((Δx * Δy : ℝ) : ℂ) := by
  unfold discreteFresnelMatrix; rfl
@[simp, grind =] theorem discreteFresnelMatrix_apply {N : ℕ} (z lam Δx Δy : ℝ) (p q : Grid2D N) :
    discreteFresnelMatrix z lam Δx Δy p q =
      (exp (I * ((wavenumber lam * z : ℝ) : ℂ)) / (I * ((lam * z : ℝ) : ℂ))) *
        exp (I * (((wavenumber lam / (2 * z)) * (((p.1 : ℝ) * Δx - (q.1 : ℝ) * Δx) ^ 2 +
          ((p.2 : ℝ) * Δy - (q.2 : ℝ) * Δy) ^ 2) : ℝ) : ℂ)) * ((Δx * Δy : ℝ) : ℂ) := by
  unfold discreteFresnelMatrix; rfl

/-- Discretized non-planar propagation matrix
`[P_z]_{p, q} = h_exact(r_det(p), r_surf(q), λ) ΔA_q` between curved three-dimensional meshes. -/
def discreteCurvedPropMatrix {N : ℕ} (lam : ℝ) (r_det r_surf : Grid2D N → Space3D)
    (ΔA : Grid2D N → ℝ) : Matrix (Grid2D N) (Grid2D N) ℂ :=
  fun p q ↦ exactPropKernel lam (r_det p) (r_surf q) * (ΔA q : ℂ)
theorem discreteCurvedPropMatrix_def {N : ℕ} (lam : ℝ) (r_det r_surf : Grid2D N → Space3D)
    (ΔA : Grid2D N → ℝ) : discreteCurvedPropMatrix lam r_det r_surf ΔA =
      fun p q ↦ exactPropKernel lam (r_det p) (r_surf q) * (ΔA q : ℂ) := by
  unfold discreteCurvedPropMatrix; rfl
@[simp, grind =] theorem discreteCurvedPropMatrix_apply {N : ℕ} (lam : ℝ)
    (r_det r_surf : Grid2D N → Space3D) (ΔA : Grid2D N → ℝ) (p q : Grid2D N) :
    discreteCurvedPropMatrix lam r_det r_surf ΔA p q =
      exactPropKernel lam (r_det p) (r_surf q) * (ΔA q : ℂ) := by
  unfold discreteCurvedPropMatrix; rfl

/-- Combined discrete SECT matrix `[C_tot] = [P_z] * [C_S]`. -/
def discreteTotalMatrix {N : ℕ} (h K_S : Plane2D → Plane2D → ℂ) (Δx Δy : ℝ) :
    Matrix (Grid2D N) (Grid2D N) ℂ :=
  discretePropMatrix h Δx Δy * discreteSurfaceMatrix K_S Δx Δy
theorem discreteTotalMatrix_def {N : ℕ} (h K_S : Plane2D → Plane2D → ℂ) (Δx Δy : ℝ) :
    discreteTotalMatrix (N := N) h K_S Δx Δy =
      discretePropMatrix h Δx Δy * discreteSurfaceMatrix K_S Δx Δy := by
  unfold discreteTotalMatrix; rfl
@[simp, grind =] theorem discreteTotalMatrix_apply {N : ℕ} (h K_S : Plane2D → Plane2D → ℂ)
    (Δx Δy : ℝ) (p q : Grid2D N) : discreteTotalMatrix h K_S Δx Δy p q =
      ∑ r : Grid2D N, discretePropMatrix h Δx Δy p r * discreteSurfaceMatrix K_S Δx Δy r q := by
  unfold discreteTotalMatrix; rw [Matrix.mul_apply]

/-- Stationary kernel specialization of `discreteSurfaceMatrix`. -/
theorem discreteStationarySurfaceMatrix_eq {N : ℕ} (k_S : Plane2D → ℂ) (Δx Δy : ℝ) :
    discreteSurfaceMatrix (N := N) (fun r r' ↦ k_S (r - r')) Δx Δy =
      discreteStationarySurfaceMatrix k_S Δx Δy := by
  ext p q; rw [discreteSurfaceMatrix_apply, discreteStationarySurfaceMatrix_apply]
  congr 2; ext k; fin_cases k <;> simp [gridPoint_apply, sub_mul]

/-- Fresnel kernel specialization of `discretePropMatrix`. -/
theorem discreteFresnelMatrix_eq {N : ℕ} (z lam Δx Δy : ℝ) :
    discretePropMatrix (N := N) (paraxialFresnelKernel z lam) Δx Δy =
      discreteFresnelMatrix z lam Δx Δy := by
  ext p q; rw [discretePropMatrix_apply, paraxialFresnelKernel_apply, discreteFresnelMatrix_apply]
  congr 3
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [gridPoint_apply]

/-- Equivalence of sequential discrete matrix application `[P_z] ([C_S] U_refl)` and combined
matrix application `[C_tot] U_refl`. -/
theorem discreteSequential_eq_combined {N : ℕ} (h K_S : Plane2D → Plane2D → ℂ) (Δx Δy : ℝ)
    (U_refl : Grid2D N → ℂ) :
    discretePropMatrix h Δx Δy *ᵥ (discreteSurfaceMatrix K_S Δx Δy *ᵥ U_refl) =
      discreteTotalMatrix h K_S Δx Δy *ᵥ U_refl := by
  rw [discreteTotalMatrix_def, Matrix.mulVec_mulVec]

/-- Entrywise modulus of `discreteCurvedPropMatrix` for `λ > 0`, `ΔA_q ≥ 0`, and distinct
sampling nodes. -/
theorem norm_discreteCurvedPropMatrix_apply {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (r_det r_surf : Grid2D N → Space3D) (ΔA : Grid2D N → ℝ) {p q : Grid2D N}
    (hne : r_det p ≠ r_surf q) (hΔA : 0 ≤ ΔA q) :
    ‖discreteCurvedPropMatrix lam r_det r_surf ΔA p q‖ =
      ΔA q / (lam * ‖r_det p - r_surf q‖) := by
  rw [discreteCurvedPropMatrix_apply, norm_mul, norm_exactPropKernel hlam hne, Complex.norm_real,
    Real.norm_of_nonneg hΔA, one_div_mul_eq_div]

/-- Positive-semidefiniteness preservation under grid discretization when `0 ≤ Δx * Δy`. -/
theorem posSemidef_discreteSurfaceMatrix {N : ℕ} {K_S : Plane2D → Plane2D → ℂ}
    (hK : ∀ x : Grid2D N → Plane2D, Matrix.PosSemidef (fun p q ↦ K_S (x p) (x q)))
    {Δx Δy : ℝ} (hΔ : 0 ≤ Δx * Δy) :
    Matrix.PosSemidef (discreteSurfaceMatrix (N := N) K_S Δx Δy) := by
  let M : Matrix (Grid2D N) (Grid2D N) ℂ :=
    fun p q ↦ K_S (gridPoint Δx Δy p) (gridPoint Δx Δy q)
  have hsmul : discreteSurfaceMatrix (N := N) K_S Δx Δy = ((Δx * Δy : ℝ) : ℂ) • M :=
    Matrix.ext fun p q ↦ by rw [discreteSurfaceMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      mul_comm]
  rw [hsmul]; exact (hK (gridPoint Δx Δy)).smul (Complex.zero_le_real.mpr hΔ)

/-- Discretized Gaussian surface coherence matrix is positive semidefinite for `ρ_c > 0`,
`0 ≤ Δx * Δy`. -/
theorem posSemidef_discreteSurfaceMatrix_gaussian {N : ℕ} {ρ_c Δx Δy : ℝ} (hρ : 0 < ρ_c)
    (hΔ : 0 ≤ Δx * Δy) :
    Matrix.PosSemidef (discreteSurfaceMatrix (N := N) (gaussianCoherenceKernel ρ_c) Δx Δy) := by
  refine posSemidef_discreteSurfaceMatrix (fun x ↦ ?_) hΔ
  let ε : ℝ := 1 / (2 * Real.pi * ρ_c)
  let g : Plane2D → ℝ := fun ξ ↦ (MeasureTheory.unitGaussian2D ε ξ).re
  have hg_int : Integrable g := (MeasureTheory.integrable_unitGaussian2D ε).re
  have hg_nonneg : ∀ ξ : Plane2D, 0 ≤ g ξ := fun ξ ↦ by
    change 0 ≤ (MeasureTheory.unitGaussian2D ε ξ).re
    rw [MeasureTheory.unitGaussian2D_apply, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  have hpd := TauCeti.isPositiveDefiniteSub_iff_posSemidef.mp
    (MeasureTheory.isPositiveDefiniteSub_fourierSpectrumKernel hg_int hg_nonneg)
  have heq : (fun p q : Grid2D N ↦ gaussianCoherenceKernel ρ_c (x p) (x q)) =
      Matrix.submatrix (fun r r' : Plane2D ↦ MeasureTheory.fourierSpectrumKernel g r r') x x := by
    ext p q; exact gaussianCoherenceKernel_eq_fourierSpectrumKernel hρ (x p) (x q)
  rw [heq]; exact hpd.submatrix x

/-- Transverse square-integrable optical field space `L²(ℝ²; ℂ)`. -/
abbrev TransverseL2 : Type := Lp ℂ 2 (volume : Measure Plane2D)

/-- Multi-surface paraxial optical cascade composing `P_{z_m} ∘ C_{S_m}` sequentially from the
first optical stage to the final stage in `L²(ℝ²; ℂ)`. -/
def multiSurfaceCascade (stages : List ((TransverseL2 →L[ℂ] TransverseL2) × ℝ)) (lam : ℝ) :
    TransverseL2 →L[ℂ] TransverseL2 :=
  match stages with
  | [] => ContinuousLinearMap.id ℂ TransverseL2
  | stage :: rest =>
      (multiSurfaceCascade rest lam).comp ((paraxialPropCLM stage.2 lam).comp stage.1)

@[simp, grind =] theorem multiSurfaceCascade_nil (lam : ℝ) :
    multiSurfaceCascade [] lam = ContinuousLinearMap.id ℂ TransverseL2 := by
  unfold multiSurfaceCascade; rfl

@[simp, grind =] theorem multiSurfaceCascade_cons
    (stage : (TransverseL2 →L[ℂ] TransverseL2) × ℝ)
    (rest : List ((TransverseL2 →L[ℂ] TransverseL2) × ℝ)) (lam : ℝ) :
    multiSurfaceCascade (stage :: rest) lam =
      (multiSurfaceCascade rest lam).comp ((paraxialPropCLM stage.2 lam).comp stage.1) := by
  conv_lhs => unfold multiSurfaceCascade

/-- Concatenating stage lists composes the downstream cascade after the upstream cascade. -/
theorem multiSurfaceCascade_append (s₁ s₂ : List ((TransverseL2 →L[ℂ] TransverseL2) × ℝ))
    (lam : ℝ) :
    multiSurfaceCascade (s₁ ++ s₂) lam =
      (multiSurfaceCascade s₂ lam).comp (multiSurfaceCascade s₁ lam) := by
  induction s₁ with
  | nil => ext u; simp [multiSurfaceCascade_nil]
  | cons stage rest ih =>
      rw [List.cons_append, multiSurfaceCascade_cons, ih, multiSurfaceCascade_cons,
        ContinuousLinearMap.comp_assoc]

/-- `L²` field norm non-amplification across an `M`-surface SECT cascade when every surface
operator satisfies `‖C_S‖ ≤ 1`. -/
theorem norm_multiSurfaceCascade_apply_le {stages : List ((TransverseL2 →L[ℂ] TransverseL2) × ℝ)}
    (hstages : ∀ stage ∈ stages, ‖stage.1‖ ≤ 1) (lam : ℝ) (u : TransverseL2) :
    ‖multiSurfaceCascade stages lam u‖ ≤ ‖u‖ := by
  induction stages generalizing u with
  | nil => simp [multiSurfaceCascade_nil]
  | cons stage rest ih =>
      rw [multiSurfaceCascade_cons, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      have hrest : ∀ s ∈ rest, ‖s.1‖ ≤ 1 := fun s hs ↦ hstages s (List.mem_cons_of_mem _ hs)
      have hstage : ‖stage.1‖ ≤ 1 := hstages stage List.mem_cons_self
      calc ‖multiSurfaceCascade rest lam (paraxialPropCLM stage.2 lam (stage.1 u))‖
          ≤ ‖paraxialPropCLM stage.2 lam (stage.1 u)‖ := ih hrest _
        _ = ‖stage.1 u‖ := norm_paraxialPropCLM_apply stage.2 lam (stage.1 u)
        _ ≤ ‖stage.1‖ * ‖u‖ := stage.1.le_opNorm u
        _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hstage (norm_nonneg u)
        _ = ‖u‖ := one_mul ‖u‖

/-- Operator-norm contractivity `‖multiSurfaceCascade stages lam‖ ≤ 1` whenever every surface
coherence operator in `stages` satisfies `‖C_S‖ ≤ 1`. -/
theorem opNorm_multiSurfaceCascade_le_one {stages : List ((TransverseL2 →L[ℂ] TransverseL2) × ℝ)}
    (hstages : ∀ stage ∈ stages, ‖stage.1‖ ≤ 1) (lam : ℝ) :
    ‖multiSurfaceCascade stages lam‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul]; exact norm_multiSurfaceCascade_apply_le hstages lam u

private lemma add_two_le_two_pow_odd (k : ℕ) : k + 2 ≤ 2 ^ (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hstep : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; ring
      omega

/-- Exponential complexity separation `M * N² * log₂ N < N^{2M}` between modular FFT-based SECT
propagation and monolithic `2M`-dimensional coherence quadrature for `M ≥ 2` and `N ≥ 2`. -/
theorem multiSurface_complexity_lt {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    M * N ^ 2 * Nat.log 2 N < N ^ (2 * M) := by
  have hlog : Nat.log 2 N < N := Nat.log_lt_self 2 (by omega)
  have hM_le : M ≤ N ^ (2 * M - 3) := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 2 := Nat.exists_eq_add_of_le' hM
    rw [show 2 * (k + 2) - 3 = 2 * k + 1 by omega]
    exact (add_two_le_two_pow_odd k).trans (Nat.pow_le_pow_left hN _)
  calc M * N ^ 2 * Nat.log 2 N
      < M * N ^ 2 * N := Nat.mul_lt_mul_of_pos_left hlog (by positivity)
    _ = M * N ^ 3 := by ring
    _ ≤ N ^ (2 * M - 3) * N ^ 3 := Nat.mul_le_mul_right (N ^ 3) hM_le
    _ = N ^ (2 * M) := by rw [← pow_add, show 2 * M - 3 + 3 = 2 * M by omega]

/-! ### Appendix B: Stellar Coherence Transformation in Segmented Mirror Telescopes
(`PCT_12.tex`, `\label{appendix:Stellar_Coherence_Transformation}`, L1616--1665) -/

/-- Van Cittert--Zernike entrance-pupil mutual coherence
`Γ₀(r₁, r₂) = 𝓕(I_s)((r₂ - r₁) / (λ z))` of a planar stellar intensity distribution `I_s`. -/
def stellarPupilCoherence (I_s : Plane2D → ℝ) (lam z : ℝ) (r₁ r₂ : Plane2D) : ℂ :=
  𝓕 (fun ρ : Plane2D ↦ (I_s ρ : ℂ)) ((1 / (lam * z)) • (r₂ - r₁))
theorem stellarPupilCoherence_def (I_s : Plane2D → ℝ) (lam z : ℝ) :
    stellarPupilCoherence I_s lam z =
      fun r₁ r₂ ↦ 𝓕 (fun ρ : Plane2D ↦ (I_s ρ : ℂ)) ((1 / (lam * z)) • (r₂ - r₁)) := by
  unfold stellarPupilCoherence; rfl
@[simp, grind =] theorem stellarPupilCoherence_apply (I_s : Plane2D → ℝ) (lam z : ℝ)
    (r₁ r₂ : Plane2D) : stellarPupilCoherence I_s lam z r₁ r₂ =
      𝓕 (fun ρ : Plane2D ↦ (I_s ρ : ℂ)) ((1 / (lam * z)) • (r₂ - r₁)) := by
  unfold stellarPupilCoherence; rfl

/-- Reduction of `stellarPupilCoherence I_s lam z` (`λ ≠ 0`, `z ≠ 0`) to
`MeasureTheory.fourierSpectrumKernel` with rescaled density `ξ ↦ (λ z)² I_s(-(λ z) ξ)`. -/
theorem stellarPupilCoherence_eq_fourierSpectrumKernel (I_s : Plane2D → ℝ) {lam z : ℝ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) (r₁ r₂ : Plane2D) :
    stellarPupilCoherence I_s lam z r₁ r₂ =
      MeasureTheory.fourierSpectrumKernel
        (fun ξ : Plane2D ↦ (lam * z) ^ 2 * I_s (-(lam * z) • ξ)) r₁ r₂ := by
  set c : ℝ := lam * z
  have hc : c ≠ 0 := mul_ne_zero hlam hz
  let F : Plane2D → ℂ := fun ρ ↦ Real.fourierChar (-⟪ρ, (1 / c) • (r₂ - r₁)⟫_ℝ) • (I_s ρ : ℂ)
  rw [stellarPupilCoherence_apply, MeasureTheory.fourierSpectrumKernel_apply, Real.fourier_eq,
    Real.fourier_eq]
  have hrew : (fun ξ : Plane2D ↦
      Real.fourierChar (-⟪ξ, r₁ - r₂⟫_ℝ) • (((c ^ 2 * I_s ((-c) • ξ) : ℝ)) : ℂ)) =
      fun ξ : Plane2D ↦ (c ^ 2 : ℝ) • F ((-c) • ξ) := by
    ext ξ
    have hinner : -⟪(-c) • ξ, (1 / c) • (r₂ - r₁)⟫_ℝ = -⟪ξ, r₁ - r₂⟫_ℝ := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hmul : -c * ((1 / c) * ⟪ξ, r₂ - r₁⟫_ℝ) = -⟪ξ, r₂ - r₁⟫_ℝ := by field_simp [hc]
      rw [hmul, ← inner_neg_right, neg_sub]
    dsimp only [F]
    rw [hinner, Complex.ofReal_mul, Circle.smul_def, Circle.smul_def, Complex.real_smul]; ring
  change ∫ ρ : Plane2D, F ρ = _
  rw [hrew, integral_smul, volume.integral_comp_smul F (-c), finrank_euclideanSpace_fin,
    smul_smul]
  have hpos : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  rw [neg_sq, abs_of_pos (inv_pos.mpr hpos), mul_inv_cancel₀ hpos.ne', one_smul]

/-- Airy-pattern entrance-pupil coherence for a uniform circular stellar disk of radius `θ_r ≥ 0`
at off-diagonal pupil separation `r₁ ≠ r₂` (`λ ≠ 0`, `z ≠ 0`). -/
theorem stellarPupilCoherence_uniformDisk_ne (I₀ : ℝ) {θ_r lam z : ℝ} (hθ : 0 ≤ θ_r)
    (hlam : lam ≠ 0) (hz : z ≠ 0) {r₁ r₂ : Plane2D} (hne : r₁ ≠ r₂) :
    stellarPupilCoherence (fun ρ ↦ (MeasureTheory.uniformDisk2D I₀ θ_r ρ).re) lam z r₁ r₂ =
      ((I₀ * Real.pi * θ_r ^ 2 *
        (2 * Real.besselJ 1 (2 * Real.pi * θ_r * ‖(1 / (lam * z)) • (r₂ - r₁)‖) /
          (2 * Real.pi * θ_r * ‖(1 / (lam * z)) • (r₂ - r₁)‖)) : ℝ) : ℂ) := by
  have hcast : (fun ρ : Plane2D ↦ (((MeasureTheory.uniformDisk2D I₀ θ_r ρ).re : ℝ) : ℂ)) =
      MeasureTheory.uniformDisk2D I₀ θ_r := by
    ext ρ; rw [MeasureTheory.uniformDisk2D_apply]; split_ifs <;> simp
  have harg_ne : ((1 / (lam * z)) • (r₂ - r₁)) ≠ 0 :=
    smul_ne_zero (one_div_ne_zero (mul_ne_zero hlam hz)) (sub_ne_zero.mpr hne.symm)
  rw [stellarPupilCoherence_apply, hcast,
    MeasureTheory.fourier_uniformDisk2D_ne_zero I₀ hθ harg_ne]

/-- Piecewise-constant segmented-mirror phase profile `φ(r) = ∑_i 1_{seg_i}(r) piston_i`. -/
def segmentedMirrorPhase {ι : Type*} [Fintype ι] (seg : ι → Set Plane2D)
    (piston : ι → ℝ) (r : Plane2D) : ℝ := ∑ i : ι, (seg i).indicator (fun _ ↦ piston i) r
theorem segmentedMirrorPhase_def {ι : Type*} [Fintype ι] (seg : ι → Set Plane2D)
    (piston : ι → ℝ) : segmentedMirrorPhase seg piston =
      fun r ↦ ∑ i : ι, (seg i).indicator (fun _ ↦ piston i) r := by
  unfold segmentedMirrorPhase; rfl
@[simp, grind =] theorem segmentedMirrorPhase_apply {ι : Type*} [Fintype ι]
    (seg : ι → Set Plane2D) (piston : ι → ℝ) (r : Plane2D) :
    segmentedMirrorPhase seg piston r = ∑ i : ι, (seg i).indicator (fun _ ↦ piston i) r := by
  unfold segmentedMirrorPhase; rfl

/-- On pairwise disjoint segments, `segmentedMirrorPhase` equals `piston i₀` on `seg i₀`. -/
theorem segmentedMirrorPhase_of_mem {ι : Type*} [Fintype ι] {seg : ι → Set Plane2D}
    (hdisj : Pairwise fun i j ↦ Disjoint (seg i) (seg j)) (piston : ι → ℝ)
    {i₀ : ι} {r : Plane2D} (hr : r ∈ seg i₀) :
    segmentedMirrorPhase seg piston r = piston i₀ := by
  rw [segmentedMirrorPhase_apply, Finset.sum_eq_single i₀]
  · exact Set.indicator_of_mem hr _
  · intro j _ hj; exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hj.symm) hr) _
  · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
theorem segmentedMirrorPhase_of_notMem_iUnion {ι : Type*} [Fintype ι] (seg : ι → Set Plane2D)
    (piston : ι → ℝ) {r : Plane2D} (hr : r ∉ ⋃ i, seg i) :
    segmentedMirrorPhase seg piston r = 0 := by
  rw [segmentedMirrorPhase_apply]
  exact Finset.sum_eq_zero fun i _ ↦
    Set.indicator_of_notMem (fun hri ↦ hr (Set.mem_iUnion.mpr ⟨i, hri⟩)) _
theorem measurable_segmentedMirrorPhase {ι : Type*} [Fintype ι] {seg : ι → Set Plane2D}
    (hseg : ∀ i, MeasurableSet (seg i)) (piston : ι → ℝ) :
    Measurable (segmentedMirrorPhase seg piston) := by
  rw [segmentedMirrorPhase_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hseg i)

/-- Segmented-mirror surface coherence transformation
`Γ_S(r₁, r₂) = exp(i (φ(r₁) - φ(r₂))) Γ₀(r₁, r₂)`. -/
def segmentedSurfaceTransform (φ : Plane2D → ℝ) (Γ₀ : Plane2D → Plane2D → ℂ)
    (r₁ r₂ : Plane2D) : ℂ := exp (I * ((φ r₁ - φ r₂ : ℝ) : ℂ)) * Γ₀ r₁ r₂
theorem segmentedSurfaceTransform_def (φ : Plane2D → ℝ) (Γ₀ : Plane2D → Plane2D → ℂ) :
    segmentedSurfaceTransform φ Γ₀ =
      fun r₁ r₂ ↦ exp (I * ((φ r₁ - φ r₂ : ℝ) : ℂ)) * Γ₀ r₁ r₂ := by
  unfold segmentedSurfaceTransform; rfl
@[simp, grind =] theorem segmentedSurfaceTransform_apply (φ : Plane2D → ℝ)
    (Γ₀ : Plane2D → Plane2D → ℂ) (r₁ r₂ : Plane2D) :
    segmentedSurfaceTransform φ Γ₀ r₁ r₂ = exp (I * ((φ r₁ - φ r₂ : ℝ) : ℂ)) * Γ₀ r₁ r₂ := by
  unfold segmentedSurfaceTransform; rfl
theorem segmentedSurfaceTransform_eq_surfaceMutualCoherence (φ : Plane2D → ℝ)
    (Γ₀ : Plane2D → Plane2D → ℂ) : segmentedSurfaceTransform φ Γ₀ =
      surfaceMutualCoherence (fun r₁ r₂ ↦ exp (I * ((φ r₁ - φ r₂ : ℝ) : ℂ))) Γ₀ := by
  ext r₁ r₂; rw [segmentedSurfaceTransform_apply, surfaceMutualCoherence_apply]

/-- `segmentedSurfaceTransform` preserves Hermitian symmetry of mutual coherence functions. -/
theorem segmentedSurfaceTransform_hermitian (φ : Plane2D → ℝ) {Γ₀ : Plane2D → Plane2D → ℂ}
    (hΓ₀ : ∀ r₁ r₂, starRingEnd ℂ (Γ₀ r₂ r₁) = Γ₀ r₁ r₂) (r₁ r₂ : Plane2D) :
    starRingEnd ℂ (segmentedSurfaceTransform φ Γ₀ r₂ r₁) =
      segmentedSurfaceTransform φ Γ₀ r₁ r₂ := by
  rw [segmentedSurfaceTransform_apply, segmentedSurfaceTransform_apply, map_mul, hΓ₀ r₁ r₂,
    ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.ofReal_sub, map_sub, Complex.conj_ofReal]; ring
theorem segmentedSurfaceTransform_diag (φ : Plane2D → ℝ) (Γ₀ : Plane2D → Plane2D → ℂ)
    (r : Plane2D) : segmentedSurfaceTransform φ Γ₀ r r = Γ₀ r r := by
  simp [segmentedSurfaceTransform_apply]

/-- `segmentedSurfaceTransform` preserves finite-configuration `Matrix.PosSemidef`. -/
theorem posSemidef_segmentedSurfaceTransform {κ : Type*} (φ : Plane2D → ℝ)
    {Γ₀ : Plane2D → Plane2D → ℂ} {r : κ → Plane2D}
    (hΓ₀ : Matrix.PosSemidef (fun i j : κ ↦ Γ₀ (r i) (r j))) :
    Matrix.PosSemidef (fun i j : κ ↦ segmentedSurfaceTransform φ Γ₀ (r i) (r j)) := by
  let g : κ → ℂ := fun i ↦ Complex.exp (-Complex.I * (φ (r i) : ℂ))
  let K : Fin 2 → κ → κ → ℂ := ![fun i j ↦ star (g i) * g j, fun i j ↦ Γ₀ (r i) (r j)]
  have hK : ∀ m ∈ (Finset.univ : Finset (Fin 2)), Matrix.PosSemidef (K m) := fun m _ ↦ by
    fin_cases m
    · exact TauCeti.posSemidef_rankOne g
    · exact hΓ₀
  have hprod := TauCeti.posSemidef_schur_finset_prod hK
  have heq : (fun i j : κ ↦ ∏ m ∈ (Finset.univ : Finset (Fin 2)), K m i j) =
      fun i j : κ ↦ segmentedSurfaceTransform φ Γ₀ (r i) (r j) := by
    ext i j; rw [Fin.prod_univ_two, segmentedSurfaceTransform_apply]
    simp only [K, g, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def,
      ← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]; ring
  rwa [← heq]

/-- Fraunhofer focal-plane propagation kernel `h(x, r) = exp(-i 2π ⟨x, r⟩ / (λ f))`. -/
def fraunhoferKernel (lam f : ℝ) (x r : Plane2D) : ℂ :=
  Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ x r / (lam * f) : ℝ) : ℂ))
theorem fraunhoferKernel_def (lam f : ℝ) : fraunhoferKernel lam f = fun x r ↦
    Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ x r / (lam * f) : ℝ) : ℂ)) := by
  unfold fraunhoferKernel; rfl
@[simp, grind =] theorem fraunhoferKernel_apply (lam f : ℝ) (x r : Plane2D) :
    fraunhoferKernel lam f x r =
      Complex.exp (-Complex.I * ((2 * Real.pi * inner ℝ x r / (lam * f) : ℝ) : ℂ)) := by
  unfold fraunhoferKernel; rfl
theorem norm_fraunhoferKernel (lam f : ℝ) (x r : Plane2D) :
    ‖fraunhoferKernel lam f x r‖ = 1 := by
  have harg : -Complex.I * ((2 * Real.pi * inner ℝ x r / (lam * f) : ℝ) : ℂ) =
      ((-(2 * Real.pi * inner ℝ x r / (lam * f)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [fraunhoferKernel_apply, harg, Complex.norm_exp_ofReal_mul_I]
theorem continuous_fraunhoferKernel (lam f : ℝ) (x : Plane2D) :
    Continuous (fraunhoferKernel lam f x) := by rw [fraunhoferKernel_def]; fun_prop

/-- Focal-plane mutual coherence propagated across entrance pupil `P ⊆ ℝ²` via the Fraunhofer
impulse response. -/
def focalPlaneCoherence (P : Set Plane2D) (lam f : ℝ) (Γ_S : Plane2D → Plane2D → ℂ)
    (x₁ x₂ : Plane2D) : ℂ :=
  ∫ r₁ in P, ∫ r₂ in P,
    fraunhoferKernel lam f x₁ r₁ * starRingEnd ℂ (fraunhoferKernel lam f x₂ r₂) * Γ_S r₁ r₂
theorem focalPlaneCoherence_def (P : Set Plane2D) (lam f : ℝ) (Γ_S : Plane2D → Plane2D → ℂ) :
    focalPlaneCoherence P lam f Γ_S = fun x₁ x₂ ↦ ∫ r₁ in P, ∫ r₂ in P,
      fraunhoferKernel lam f x₁ r₁ * starRingEnd ℂ (fraunhoferKernel lam f x₂ r₂) *
        Γ_S r₁ r₂ := by
  unfold focalPlaneCoherence; rfl
@[simp, grind =] theorem focalPlaneCoherence_apply (P : Set Plane2D) (lam f : ℝ)
    (Γ_S : Plane2D → Plane2D → ℂ) (x₁ x₂ : Plane2D) :
    focalPlaneCoherence P lam f Γ_S x₁ x₂ = ∫ r₁ in P, ∫ r₂ in P,
      fraunhoferKernel lam f x₁ r₁ * starRingEnd ℂ (fraunhoferKernel lam f x₂ r₂) *
        Γ_S r₁ r₂ := by
  unfold focalPlaneCoherence; rfl

/-- Focal-plane intensity point-spread function `I(x) = Γ_det(x, x)`. -/
def focalPlanePSF (P : Set Plane2D) (lam f : ℝ) (Γ_S : Plane2D → Plane2D → ℂ) (x : Plane2D) : ℂ :=
  focalPlaneCoherence P lam f Γ_S x x
theorem focalPlanePSF_def (P : Set Plane2D) (lam f : ℝ) (Γ_S : Plane2D → Plane2D → ℂ) :
    focalPlanePSF P lam f Γ_S = fun x ↦ focalPlaneCoherence P lam f Γ_S x x := by
  unfold focalPlanePSF; rfl
@[simp, grind =] theorem focalPlanePSF_apply (P : Set Plane2D) (lam f : ℝ)
    (Γ_S : Plane2D → Plane2D → ℂ) (x : Plane2D) :
    focalPlanePSF P lam f Γ_S x = focalPlaneCoherence P lam f Γ_S x x := by
  unfold focalPlanePSF; rfl

/-- Real nonnegativity of the segmented-mirror focal-plane point-spread function for any
measurable finite-measure pupil `P ⊆ ℝ²`, measurable phase profile `φ`, `λ ≠ 0`, `z ≠ 0`, and
nonnegative integrable stellar source intensity `I_s`. -/
theorem focalPlanePSF_im_eq_zero_and_re_nonneg {P : Set Plane2D} (hP_meas : MeasurableSet P)
    (hP_fin : volume P < ⊤) {φ : Plane2D → ℝ} (hφ : Measurable φ) {lam f z : ℝ}
    (hlam : lam ≠ 0) (hz : z ≠ 0) {I_s : Plane2D → ℝ} (hI_int : Integrable I_s)
    (hI_nonneg : ∀ ρ, 0 ≤ I_s ρ) (x : Plane2D) :
    (focalPlanePSF P lam f
      (segmentedSurfaceTransform φ (stellarPupilCoherence I_s lam z)) x).im = 0 ∧
    0 ≤ (focalPlanePSF P lam f
      (segmentedSurfaceTransform φ (stellarPupilCoherence I_s lam z)) x).re := by
  let g : Plane2D → ℝ := fun ξ ↦ (lam * z) ^ 2 * I_s (-(lam * z) • ξ)
  have hg_int : Integrable g :=
    (hI_int.comp_smul (neg_ne_zero.mpr (mul_ne_zero hlam hz))).const_mul _
  have hg_nonneg : ∀ ξ : Plane2D, 0 ≤ g ξ := fun ξ ↦ mul_nonneg (sq_nonneg _) (hI_nonneg _)
  let u : Plane2D → ℂ := fun r ↦
    starRingEnd ℂ (fraunhoferKernel lam f x r) * Complex.exp (-Complex.I * (φ r : ℂ))
  let ψ : Plane2D → ℂ := P.indicator u
  have hu_meas : Measurable u :=
    (Complex.continuous_conj.comp (continuous_fraunhoferKernel lam f x)).measurable.mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hφ)))
  have hψ_int : Integrable ψ := by
    have hdom : Integrable (P.indicator fun _ : Plane2D ↦ (1 : ℝ)) :=
      (integrableOn_const (hs := hP_fin.ne)).integrable_indicator hP_meas
    refine hdom.mono' (hu_meas.aestronglyMeasurable.indicator hP_meas) (.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ P
    · simp only [ψ, u, Set.indicator_of_mem hr, norm_mul, Complex.norm_conj,
        norm_fraunhoferKernel, one_mul,
        show -Complex.I * (φ r : ℂ) = ((-(φ r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
      exact le_rfl
    · simp [ψ, Set.indicator_of_notMem hr]
  have heq : focalPlanePSF P lam f
        (segmentedSurfaceTransform φ (stellarPupilCoherence I_s lam z)) x =
      ∫ r₁, ∫ r₂, starRingEnd ℂ (ψ r₁) * MeasureTheory.fourierSpectrumKernel g r₁ r₂ * ψ r₂ := by
    rw [focalPlanePSF_apply, focalPlaneCoherence_apply, ← integral_indicator hP_meas]
    refine integral_congr_ae (.of_forall fun r₁ ↦ ?_)
    by_cases hr₁ : r₁ ∈ P
    · simp only [Set.indicator_of_mem hr₁, ← integral_indicator hP_meas]
      refine integral_congr_ae (.of_forall fun r₂ ↦ ?_)
      by_cases hr₂ : r₂ ∈ P
      · simp only [ψ, u, Set.indicator_of_mem hr₁, Set.indicator_of_mem hr₂,
          segmentedSurfaceTransform_apply,
          stellarPupilCoherence_eq_fourierSpectrumKernel I_s hlam hz r₁ r₂]
        rw [map_mul, starRingEnd_self_apply, ← Complex.exp_conj,
          show starRingEnd ℂ (-Complex.I * (φ r₁ : ℂ)) = Complex.I * (φ r₁ : ℂ) by simp,
          show Complex.exp (Complex.I * ((φ r₁ - φ r₂ : ℝ) : ℂ)) =
            Complex.exp (Complex.I * (φ r₁ : ℂ)) * Complex.exp (-Complex.I * (φ r₂ : ℂ)) by
            rw [← Complex.exp_add]; congr 1; push_cast; ring]
        ring
      · simp [ψ, Set.indicator_of_notMem hr₂]
    · simp [ψ, Set.indicator_of_notMem hr₁]
  rw [heq]
  exact
    (MeasureTheory.integral_conj_mul_fourierSpectrumKernel_nonneg hg_int hg_nonneg hψ_int).symm

end Papers.arxiv_2505_17754
