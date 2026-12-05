module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Josef Simbrunner, Clemens Krenn, Martin Zach,
and Andreas Habring, "Computation of a Consistent System Matrix for Cone-beam Computed Tomography",
arXiv:2511.12235 (v1), https://arxiv.org/abs/2511.12235. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2511_12235/README.md.
-/

public import PaperLib.Geometry.Integral.GeodesicXRayTransform.FourierSlice
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Planar X-Ray Transform, Strip Detector Integration, and System Matrix Consistency

This module formalizes the mathematical foundations from Section I of Simbrunner, Krenn, Zach, and
Habring, *Computation of a Consistent System Matrix for Cone-beam Computed Tomography*
(`arXiv:2511.12235v1`):

1. **Planar line parameterization and 2D X-ray transform**: On `EuclideanSpace ℝ (Fin 2)`, the unit
   direction `xrayUnitDir θ = (cos θ, sin θ)` and orthogonal unit vector
   `xrayOrthDir θ = (-sin θ, cos θ)` parameterize oriented lines
   `xrayLine θ r t = r • xrayOrthDir θ + t • xrayUnitDir θ`. Integrating an attenuation field `μ`
   along `xrayLine θ r` defines `xrayTransform μ θ r`, agreeing with `TauCeti.parallelXRayProj` and
   reducing to a finite interval integral `∫ t in t₀..t₁, μ (xrayLine θ r t)` when the support of
   `μ` along the line lies in `Set.Ioo t₀ t₁`.
2. **Beer--Lambert logarithmic intensity law**: Any positive intensity profile `I` solving the
   attenuation differential equation `I'(t) = -μ(l_{θ,r}(t)) I(t)` on `Set.Icc t₀ t₁` (`t₀ < t₁`)
   satisfies `-log (I t₁ / I t₀) = ∫ t in t₀..t₁, μ (xrayLine θ r t)`, and hence equals
   `xrayTransform μ θ r` when the line intersections with the object support lie in `Set.Ioo t₀ t₁`.
   The explicit exponential solution `beerLambertIntensity` realizes this law whenever `μ` is
   continuous along the ray segment.
3. **Finite-width parallel-beam strip detector model**: Integrating `xrayTransform μ θ (r + δ)`
   across a detector width `δ ∈ [-(w / 2), w / 2]` (`0 ≤ w`) equals the 2D Lebesgue integral of an
   integrable field `μ` over the planar strip `parallelStrip2D θ r w`.
4. **CT forward models, consistent discretization, and line-based inconsistency**: For piecewise
   constant fields `voxelField grid u` on a finite voxel/pixel family, exact consistency
   `IsConsistentSystemMatrix W 𝒲 grid` (`𝒲 (voxelField grid u) = W.mulVec u` for all `u`) holds if
   and only if `W i j = 𝒲 ((grid j).indicator 1) i`. Specializing to normalized beam-volume
   projections `beamVolumeProj` yields `W i j = ν.real (beams i ∩ grid j) / cellVol`, whereas
   single-ray chord-length matrices `c * volume.real {t | l(t) ∈ grid j}` fail consistency on a
   concrete two-pixel planar grid for every scaling factor `c : ℝ`.

## Main declarations

* `xrayUnitDir`, `xrayOrthDir`, `xrayLine`:
  planar unit frame and affine line parameterization `r • xrayOrthDir θ + t • xrayUnitDir θ`.
* `xrayTransform`: the 2D X-ray transform `∫ t : ℝ, μ (xrayLine θ r t)`, bridged
  to `TauCeti.parallelXRayProj` via `xrayTransform_eq_parallelXRayProj` and
  reduced to compact intervals via `Papers.arxiv_2511_12235.xrayTransform_eq_intervalIntegral` and
  `Papers.arxiv_2511_12235.xrayTransform_eq_intervalIntegral_of_support_subset`.
* `Papers.arxiv_2511_12235.neg_log_div_eq_intervalIntegral_of_beerLambert`,
  `neg_log_div_eq_xrayTransform`, `beerLambertIntensity`:
  Beer--Lambert attenuation ODE integration and canonical exponential intensity profile.
* `Papers.arxiv_2511_12235.parallelStrip2D`, `Papers.arxiv_2511_12235.stripDetectorModel`,
  `Papers.arxiv_2511_12235.intervalIntegral_xrayTransform_eq_setIntegral_parallelStrip2D`:
  finite-width parallel-beam strip detector model and Fubini equivalence with 2D strip integration.
* `Papers.arxiv_2511_12235.voxelField`, `Papers.arxiv_2511_12235.ctMeasurement`,
  `discreteCTMeasurement`, `IsConsistentSystemMatrix`,
  `isConsistentSystemMatrix_iff_entry`: continuous and discretized CT forward
  models and entrywise characterization of consistent system matrices.
* `beamVolumeProj`, `beamVolumeProj_voxelField_eq_mulVec_iff`,
  `twoPixelGrid2D`, `not_consistent_lineBased_strip2D`:
  volume-based beam projection consistency vs. universal inconsistency of single-ray chord-length
  discretization on a finite-width 2D detector strip.

## Source correspondence

- `tmi.tex`:

* Section I, Beer--Lambert law and equation `\label{eq:xray_trafo}` (lines 126--135):
  `xrayUnitDir`, `xrayOrthDir`, `xrayLine`,
  `xrayTransform`, `xrayTransform_eq_parallelXRayProj`,
  `Papers.arxiv_2511_12235.xrayTransform_eq_intervalIntegral`,
  `Papers.arxiv_2511_12235.xrayTransform_eq_intervalIntegral_of_support_subset`,
  `Papers.arxiv_2511_12235.neg_log_div_eq_intervalIntegral_of_beerLambert`,
  `neg_log_div_eq_xrayTransform`, `beerLambertIntensity`,
  `Papers.arxiv_2511_12235.hasDerivWithinAt_beerLambertIntensity`,
  `Papers.arxiv_2511_12235.neg_log_div_beerLambertIntensity`.
* Section I, finite-width parallel-beam strip detector model (lines 145--152):
  `Papers.arxiv_2511_12235.parallelStrip2D`, `Papers.arxiv_2511_12235.stripDetectorModel`,
  `Papers.arxiv_2511_12235.intervalIntegral_xrayTransform_eq_setIntegral_parallelStrip2D`,
  `Papers.arxiv_2511_12235.stripDetectorModel_eq_setIntegral_add`.
* Section I, equations `\label{eq:inverse problem}` and `\label{eq:ip}`, system matrix consistency,
  and line-based inconsistency (lines 154--180):
  `Papers.arxiv_2511_12235.voxelField`, `Papers.arxiv_2511_12235.ctMeasurement`,
  `discreteCTMeasurement`, `IsConsistentSystemMatrix`,
  `Papers.arxiv_2511_12235.ctMeasurement_voxelField_eq_discreteCTMeasurement`,
  `isConsistentSystemMatrix_iff_entry`, `beamVolumeProj`,
  `beamVolumeProj_voxelField_eq_mulVec_iff`, `twoPixelGrid2D`,
  `Papers.arxiv_2511_12235.not_consistent_lineBased_strip2D`.

## Formalization Notes

None.
-/

public noncomputable section

open MeasureTheory Set
open scoped Function InnerProductSpace

namespace Papers.arxiv_2511_12235

/-! ### Planar Line Parameterization and 2D X-Ray Transform -/

/-- Unit direction vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)` forming angle `θ` with the
horizontal axis. -/
def xrayUnitDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional formula for `Papers.arxiv_2511_12235.xrayUnitDir`. -/
theorem xrayUnitDir_def (θ : ℝ) :
    xrayUnitDir θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] :=
  (rfl)

@[simp, grind =]
theorem xrayUnitDir_apply_zero (θ : ℝ) : xrayUnitDir θ 0 = Real.cos θ :=
  (rfl)

@[simp, grind =]
theorem xrayUnitDir_apply_one (θ : ℝ) : xrayUnitDir θ 1 = Real.sin θ :=
  (rfl)

/-- Unit vector `(-sin θ, cos θ)` in `EuclideanSpace ℝ (Fin 2)` orthogonal to `xrayUnitDir θ`. -/
def xrayOrthDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]

/-- Definitional formula for `Papers.arxiv_2511_12235.xrayOrthDir`. -/
theorem xrayOrthDir_def (θ : ℝ) :
    xrayOrthDir θ = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] :=
  (rfl)

@[simp, grind =]
theorem xrayOrthDir_apply_zero (θ : ℝ) : xrayOrthDir θ 0 = -Real.sin θ :=
  (rfl)

@[simp, grind =]
theorem xrayOrthDir_apply_one (θ : ℝ) : xrayOrthDir θ 1 = Real.cos θ :=
  (rfl)

/-- `xrayUnitDir θ` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_xrayUnitDir (θ : ℝ) : ‖xrayUnitDir θ‖ = 1 := by
  rw [xrayUnitDir_def, PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]

/-- `xrayOrthDir θ` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_xrayOrthDir (θ : ℝ) : ‖xrayOrthDir θ‖ = 1 := by
  rw [xrayOrthDir_def, PiLp.norm_eq_of_L2]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]

/-- `xrayUnitDir θ` and `xrayOrthDir θ` are orthogonal in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem inner_xrayUnitDir_xrayOrthDir (θ : ℝ) :
    ⟪xrayUnitDir θ, xrayOrthDir θ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
    xrayUnitDir_apply_zero, xrayUnitDir_apply_one, xrayOrthDir_apply_zero, xrayOrthDir_apply_one]
  ring

/-- `xrayOrthDir θ` and `xrayUnitDir θ` are orthogonal in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem inner_xrayOrthDir_xrayUnitDir (θ : ℝ) :
    ⟪xrayOrthDir θ, xrayUnitDir θ⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_xrayUnitDir_xrayOrthDir]

private lemma inner_xrayUnitDir_self (θ : ℝ) :
    ⟪xrayUnitDir θ, xrayUnitDir θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_xrayUnitDir, one_pow]

private lemma inner_xrayOrthDir_self (θ : ℝ) :
    ⟪xrayOrthDir θ, xrayOrthDir θ⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_xrayOrthDir, one_pow]

/-- Planar line `t ↦ r • xrayOrthDir θ + t • xrayUnitDir θ` at signed perpendicular offset `r`
traveling in direction `xrayUnitDir θ`. -/
def xrayLine (θ r t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  r • xrayOrthDir θ + t • xrayUnitDir θ

/-- Definitional formula for `Papers.arxiv_2511_12235.xrayLine`. -/
theorem xrayLine_def (θ r t : ℝ) :
    xrayLine θ r t = r • xrayOrthDir θ + t • xrayUnitDir θ :=
  (rfl)

@[simp, grind =]
theorem xrayLine_apply_zero (θ r t : ℝ) :
    xrayLine θ r t 0 = -(r * Real.sin θ) + t * Real.cos θ := by
  simp [xrayLine_def]

@[simp, grind =]
theorem xrayLine_apply_one (θ r t : ℝ) :
    xrayLine θ r t 1 = r * Real.cos θ + t * Real.sin θ := by
  simp [xrayLine_def]

/-- Projecting `xrayLine θ r t` onto `xrayUnitDir θ` recovers the longitudinal parameter `t`. -/
@[simp, grind =]
theorem inner_xrayLine_xrayUnitDir (θ r t : ℝ) :
    ⟪xrayLine θ r t, xrayUnitDir θ⟫_ℝ = t := by
  rw [xrayLine_def, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, inner_xrayOrthDir_xrayUnitDir, inner_xrayUnitDir_self]
  ring

/-- Projecting `xrayLine θ r t` onto `xrayOrthDir θ` recovers the transverse signed offset `r`. -/
@[simp, grind =]
theorem inner_xrayLine_xrayOrthDir (θ r t : ℝ) :
    ⟪xrayLine θ r t, xrayOrthDir θ⟫_ℝ = r := by
  rw [xrayLine_def, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real, inner_xrayUnitDir_xrayOrthDir, inner_xrayOrthDir_self]
  ring

/-- Pythagorean Euclidean norm formula `‖xrayLine θ r t‖ = √(r ^ 2 + t ^ 2)`. -/
theorem norm_xrayLine_eq_sqrt (θ r t : ℝ) :
    ‖xrayLine θ r t‖ = Real.sqrt (r ^ 2 + t ^ 2) := by
  have hsq : ‖xrayLine θ r t‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [xrayLine_def, norm_add_sq_real, norm_smul, norm_smul, norm_xrayOrthDir, norm_xrayUnitDir,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_xrayOrthDir_xrayUnitDir]
    simp [Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_sq (norm_nonneg (xrayLine θ r t)), hsq]

/-- The velocity vector of `t ↦ xrayLine θ r t` at any `t : ℝ` is `xrayUnitDir θ`. -/
theorem hasDerivAt_xrayLine (θ r t : ℝ) :
    HasDerivAt (xrayLine θ r) (xrayUnitDir θ) t := by
  have h := ((hasDerivAt_id' t).smul_const (xrayUnitDir θ)).const_add (r • xrayOrthDir θ)
  rw [one_smul] at h
  exact h.congr_of_eventuallyEq (.of_forall fun s ↦ (xrayLine_def θ r s).symm)

/-- The 2D X-ray transform `ℛ{μ}(θ, r) = ∫ t : ℝ, μ (xrayLine θ r t)` integrating `μ` along the
oriented line `xrayLine θ r`. -/
def xrayTransform (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r : ℝ) : ℝ :=
  ∫ t : ℝ, μ (xrayLine θ r t)

/-- Definitional formula for `Papers.arxiv_2511_12235.xrayTransform`. -/
theorem xrayTransform_def (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r : ℝ) :
    xrayTransform μ θ r = ∫ t : ℝ, μ (xrayLine θ r t) :=
  (rfl)

@[simp, grind =]
theorem xrayTransform_zero (θ r : ℝ) :
    xrayTransform 0 θ r = 0 := by
  simp [xrayTransform_def]

/-- Scalar homogeneity of `Papers.arxiv_2511_12235.xrayTransform`. -/
@[simp, grind =]
theorem xrayTransform_smul (c : ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r : ℝ) :
    xrayTransform (c • μ) θ r = c * xrayTransform μ θ r := by
  simp [xrayTransform_def, integral_const_mul]

/-- Additivity of `xrayTransform` for line-integrable attenuation fields. -/
theorem xrayTransform_add {μ₁ μ₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {θ r : ℝ}
    (h₁ : Integrable (fun t ↦ μ₁ (xrayLine θ r t)) volume)
    (h₂ : Integrable (fun t ↦ μ₂ (xrayLine θ r t)) volume) :
    xrayTransform (μ₁ + μ₂) θ r = xrayTransform μ₁ θ r + xrayTransform μ₂ θ r := by
  simp only [xrayTransform_def, Pi.add_apply]
  exact integral_add h₁ h₂

/-- Nonnegativity of `xrayTransform` for nonnegative attenuation coefficients
`0 ≤ μ`. -/
theorem xrayTransform_nonneg {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : 0 ≤ μ) (θ r : ℝ) :
    0 ≤ xrayTransform μ θ r := by
  rw [xrayTransform_def]
  exact integral_nonneg fun t ↦ hμ (xrayLine θ r t)

/-- The transverse vector `r • xrayOrthDir θ` lies in the orthogonal complement
`(ℝ ∙ xrayUnitDir θ)ᗮ`. -/
theorem smul_xrayOrthDir_mem_orthogonal (θ r : ℝ) :
    r • xrayOrthDir θ ∈ (ℝ ∙ xrayUnitDir θ)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_smul_left,
    inner_xrayOrthDir_xrayUnitDir, mul_zero]

/-- Bridge between `xrayTransform` and `TauCeti.parallelXRayProj`: the 2D X-ray
transform at `(θ, r)` equals `TauCeti.parallelXRayProj (xrayUnitDir θ) μ` at transverse basepoint
`r • xrayOrthDir θ`. -/
theorem xrayTransform_eq_parallelXRayProj (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r : ℝ) :
    xrayTransform μ θ r =
      PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj (xrayUnitDir θ) μ
        ⟨r • xrayOrthDir θ, smul_xrayOrthDir_mem_orthogonal θ r⟩ := by
  rw [xrayTransform_def,
    PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj_apply]
  rfl

/-- Interval reduction for `xrayTransform`: if `t₀ ≤ t₁` and `μ` vanishes along
`xrayLine θ r` outside `Set.Ioo t₀ t₁`, then `xrayTransform μ θ r` equals the finite interval
integral `∫ t in t₀..t₁, μ (xrayLine θ r t)`. -/
theorem xrayTransform_eq_intervalIntegral {μ : EuclideanSpace ℝ (Fin 2) → ℝ} {θ r t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hsupp : ∀ t, t ∉ Set.Ioo t₀ t₁ → μ (xrayLine θ r t) = 0) :
    xrayTransform μ θ r = ∫ t in t₀..t₁, μ (xrayLine θ r t) := by
  rw [xrayTransform_def, intervalIntegral.integral_of_le ht]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t htIoc ↦ hsupp t fun htIoo ↦ ?_
  exact htIoc (Set.Ioo_subset_Ioc_self htIoo)

/-- Bounded-domain support reduction for `xrayTransform`: if `Function.support μ`
is contained in `Ω` and every intersection of `xrayLine θ r` with `Ω` occurs at a parameter
`t ∈ Set.Ioo t₀ t₁` (`t₀ < t₁`), then `xrayTransform μ θ r = ∫ t in t₀..t₁, μ (xrayLine θ r t)`. -/
theorem xrayTransform_eq_intervalIntegral_of_support_subset {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {θ r t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hsupp : Function.support μ ⊆ Ω)
    (hΩ : ∀ t, xrayLine θ r t ∈ Ω → t ∈ Set.Ioo t₀ t₁) :
    xrayTransform μ θ r = ∫ t in t₀..t₁, μ (xrayLine θ r t) := by
  refine xrayTransform_eq_intervalIntegral ht.le fun t ht_not ↦ ?_
  by_contra hne
  exact ht_not (hΩ t (hsupp hne))

/-! ### Beer--Lambert Law and Logarithmic Intensity Attenuation -/

/-- **Beer--Lambert logarithmic attenuation law** on a finite ray segment: if `t₀ < t₁`, a positive
intensity profile `I : ℝ → ℝ` satisfies `I'(t) = -μ(xrayLine θ r t) * I(t)` within `Set.Icc t₀ t₁`,
and `t ↦ μ (xrayLine θ r t)` is continuous on `Set.Icc t₀ t₁`, then
`-Real.log (I t₁ / I t₀) = ∫ t in t₀..t₁, μ (xrayLine θ r t)`. -/
theorem neg_log_div_eq_intervalIntegral_of_beerLambert {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {I : ℝ → ℝ} {θ r t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hI_pos : ∀ t ∈ Set.Icc t₀ t₁, 0 < I t)
    (hI_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt I (-μ (xrayLine θ r t) * I t) (Set.Icc t₀ t₁) t)
    (hμ_cont : ContinuousOn (fun t ↦ μ (xrayLine θ r t)) (Set.Icc t₀ t₁)) :
    -Real.log (I t₁ / I t₀) = ∫ t in t₀..t₁, μ (xrayLine θ r t) := by
  let g : ℝ → ℝ := fun t ↦ -Real.log (I t)
  have hg_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt g (μ (xrayLine θ r t)) (Set.Icc t₀ t₁) t := by
    intro t ht_mem
    have hne : I t ≠ 0 := (hI_pos t ht_mem).ne'
    have hlog := (hI_deriv t ht_mem).log hne
    have hneg := hlog.neg
    have hval : -((-μ (xrayLine θ r t) * I t) / I t) = μ (xrayLine θ r t) := by
      rw [mul_div_cancel_right₀ _ hne, neg_neg]
    rwa [hval] at hneg
  have hg_cont : ContinuousOn g (Set.Icc t₀ t₁) :=
    fun t ht_mem ↦ (hg_deriv t ht_mem).continuousWithinAt
  have hg_int_deriv : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt g (μ (xrayLine θ r t)) t :=
    fun t ht_mem ↦ (hg_deriv t (Set.Ioo_subset_Icc_self ht_mem)).hasDerivAt
      (Icc_mem_nhds ht_mem.1 ht_mem.2)
  have hμ_int : IntervalIntegrable (fun t ↦ μ (xrayLine θ r t)) volume t₀ t₁ :=
    (hμ_cont.mono (by simp [Set.uIcc_of_le ht.le])).intervalIntegrable
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hg_cont hg_int_deriv hμ_int
  have h0_ne : I t₀ ≠ 0 := (hI_pos t₀ (Set.left_mem_Icc.mpr ht.le)).ne'
  have h1_ne : I t₁ ≠ 0 := (hI_pos t₁ (Set.right_mem_Icc.mpr ht.le)).ne'
  rw [hftc]
  dsimp only [g]
  rw [Real.log_div h1_ne h0_ne]
  ring

/-- **Beer--Lambert X-ray transform identity**: when `Function.support μ ⊆ Ω` and all intersections
of `xrayLine θ r` with `Ω` occur in `Set.Ioo t₀ t₁` (`t₀ < t₁`), any positive solution `I` of the
Beer--Lambert ODE on `Set.Icc t₀ t₁` satisfies `-Real.log (I t₁ / I t₀) = xrayTransform μ θ r`. -/
theorem neg_log_div_eq_xrayTransform {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {I : ℝ → ℝ} {θ r t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hsupp : Function.support μ ⊆ Ω)
    (hΩ : ∀ t, xrayLine θ r t ∈ Ω → t ∈ Set.Ioo t₀ t₁)
    (hI_pos : ∀ t ∈ Set.Icc t₀ t₁, 0 < I t)
    (hI_deriv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivWithinAt I (-μ (xrayLine θ r t) * I t) (Set.Icc t₀ t₁) t)
    (hμ_cont : ContinuousOn (fun t ↦ μ (xrayLine θ r t)) (Set.Icc t₀ t₁)) :
    -Real.log (I t₁ / I t₀) = xrayTransform μ θ r := by
  rw [neg_log_div_eq_intervalIntegral_of_beerLambert ht hI_pos hI_deriv hμ_cont,
    xrayTransform_eq_intervalIntegral_of_support_subset ht hsupp hΩ]

/-- Canonical Beer--Lambert intensity profile `t ↦ I₀ * exp (-∫ s in t₀..t, μ (xrayLine θ r s))`
with initial intensity `I₀` at entry parameter `t₀`. -/
def beerLambertIntensity (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r t₀ I₀ t : ℝ) : ℝ :=
  I₀ * Real.exp (-∫ s in t₀..t, μ (xrayLine θ r s))

/-- Definitional formula for `Papers.arxiv_2511_12235.beerLambertIntensity`. -/
theorem beerLambertIntensity_def (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r t₀ I₀ t : ℝ) :
    beerLambertIntensity μ θ r t₀ I₀ t = I₀ * Real.exp (-∫ s in t₀..t, μ (xrayLine θ r s)) :=
  (rfl)

@[simp, grind =]
theorem beerLambertIntensity_self (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r t₀ I₀ : ℝ) :
    beerLambertIntensity μ θ r t₀ I₀ t₀ = I₀ := by
  simp [beerLambertIntensity_def]

/-- Positivity of `Papers.arxiv_2511_12235.beerLambertIntensity` for positive initial intensity
`0 < I₀`. -/
theorem beerLambertIntensity_pos (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r t₀ : ℝ) {I₀ : ℝ}
    (hI₀ : 0 < I₀) (t : ℝ) :
    0 < beerLambertIntensity μ θ r t₀ I₀ t := by
  rw [beerLambertIntensity_def]
  exact mul_pos hI₀ (Real.exp_pos _)

/-- `beerLambertIntensity μ θ r t₀ I₀` solves the Beer--Lambert differential equation
`I'(t) = -μ(xrayLine θ r t) * I(t)` within `Set.Icc t₀ t₁` whenever `s ↦ μ (xrayLine θ r s)` is
continuous on `Set.Icc t₀ t₁`. -/
theorem hasDerivWithinAt_beerLambertIntensity {μ : EuclideanSpace ℝ (Fin 2) → ℝ} {θ r t₀ t₁ : ℝ}
    (I₀ : ℝ) (hμ_cont : ContinuousOn (fun s ↦ μ (xrayLine θ r s)) (Set.Icc t₀ t₁)) {t : ℝ}
    (ht : t ∈ Set.Icc t₀ t₁) :
    HasDerivWithinAt (beerLambertIntensity μ θ r t₀ I₀)
      (-μ (xrayLine θ r t) * beerLambertIntensity μ θ r t₀ I₀ t) (Set.Icc t₀ t₁) t := by
  have : Fact (t ∈ Set.Icc t₀ t₁) := ⟨ht⟩
  have hsub : Set.uIcc t₀ t ⊆ Set.Icc t₀ t₁ := by
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc_right ht.2
  have hint : IntervalIntegrable (fun s ↦ μ (xrayLine θ r s)) volume t₀ t :=
    (hμ_cont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ μ (xrayLine θ r s))
      (nhdsWithin t (Set.Icc t₀ t₁)) :=
    hμ_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hftc : HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, μ (xrayLine θ r s))
      (μ (xrayLine θ r t)) (Set.Icc t₀ t₁) t :=
    intervalIntegral.integral_hasDerivWithinAt_right hint hmeas (hμ_cont t ht)
  have hexp := (hftc.neg.exp.const_mul I₀).congr
    (fun s _ ↦ (beerLambertIntensity_def μ θ r t₀ I₀ s).symm)
    (beerLambertIntensity_def μ θ r t₀ I₀ t).symm
  refine hexp.congr_deriv ?_
  rw [beerLambertIntensity_def]
  simp only [Pi.neg_apply]
  ring

/-- Exact logarithmic attenuation recovery for `Papers.arxiv_2511_12235.beerLambertIntensity` when
`0 < I₀`. -/
theorem neg_log_div_beerLambertIntensity (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r t₀ t₁ : ℝ)
    {I₀ : ℝ} (hI₀ : 0 < I₀) :
    -Real.log (beerLambertIntensity μ θ r t₀ I₀ t₁ / beerLambertIntensity μ θ r t₀ I₀ t₀) =
      ∫ t in t₀..t₁, μ (xrayLine θ r t) := by
  rw [beerLambertIntensity_self, beerLambertIntensity_def, mul_div_cancel_left₀ _ hI₀.ne',
    Real.log_exp, neg_neg]

/-! ### Parallel-Beam Finite-Width Strip Detector Model -/

/-- Planar strip `{x | ⟪x, xrayOrthDir θ⟫_ℝ ∈ Set.Icc (r - w / 2) (r + w / 2)}` swept by a
parallel-beam detector centered at offset `r` with width `w` at angle `θ`. -/
def parallelStrip2D (θ r w : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ⟪x, xrayOrthDir θ⟫_ℝ ∈ Set.Icc (r - w / 2) (r + w / 2)}

/-- Definitional formula for `Papers.arxiv_2511_12235.parallelStrip2D`. -/
theorem parallelStrip2D_def (θ r w : ℝ) :
    parallelStrip2D θ r w = {x | ⟪x, xrayOrthDir θ⟫_ℝ ∈ Set.Icc (r - w / 2) (r + w / 2)} :=
  (rfl)

@[simp, grind =]
theorem mem_parallelStrip2D_iff {θ r w : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ parallelStrip2D θ r w ↔ ⟪x, xrayOrthDir θ⟫_ℝ ∈ Set.Icc (r - w / 2) (r + w / 2) :=
  (Iff.rfl)

/-- `parallelStrip2D θ r w` is Borel measurable in `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurableSet_parallelStrip2D (θ r w : ℝ) :
    MeasurableSet (parallelStrip2D θ r w) :=
  measurableSet_Icc.preimage (continuous_id.inner continuous_const).measurable

/-- Finite-width parallel-beam detector measurement model
`(∫ δ in -(w / 2)..(w / 2), xrayTransform μ θ (r + δ)) + ε` with additive measurement noise `ε`. -/
def stripDetectorModel (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r w ε : ℝ) : ℝ :=
  (∫ δ in -(w / 2)..(w / 2), xrayTransform μ θ (r + δ)) + ε

/-- Definitional formula for `Papers.arxiv_2511_12235.stripDetectorModel`. -/
theorem stripDetectorModel_def (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r w ε : ℝ) :
    stripDetectorModel μ θ r w ε = (∫ δ in -(w / 2)..(w / 2), xrayTransform μ θ (r + δ)) + ε :=
  (rfl)

@[simp, grind =]
theorem stripDetectorModel_zero_width (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (θ r ε : ℝ) :
    stripDetectorModel μ θ r 0 ε = ε := by
  simp [stripDetectorModel_def]

/-- Orthogonal coordinate linear isometry `WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` sending
`(s, t)` to `xrayLine θ s t`. -/
private def xrayCoordIsometry (θ : ℝ) :
    WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := xrayLine θ p.ofLp.1 p.ofLp.2
  map_add' p q := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, xrayLine_apply_zero, PiLp.add_apply,
        WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
      ring
    · simp only [Fin.mk_one, Fin.isValue, xrayLine_apply_one, PiLp.add_apply,
        WithLp.ofLp_add, Prod.fst_add, Prod.snd_add]
      ring
  map_smul' c p := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, xrayLine_apply_zero, PiLp.smul_apply,
        WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Fin.mk_one, Fin.isValue, xrayLine_apply_one, PiLp.smul_apply,
        WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring
  invFun x := WithLp.toLp 2 (⟪x, xrayOrthDir θ⟫_ℝ, ⟪x, xrayUnitDir θ⟫_ℝ)
  left_inv p := by
    apply WithLp.ofLp_injective
    ext <;> simp
  right_inv x := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, xrayLine_apply_zero, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real, xrayOrthDir_apply_zero,
        xrayOrthDir_apply_one, xrayUnitDir_apply_zero, xrayUnitDir_apply_one]
      linear_combination x 0 * Real.sin_sq_add_cos_sq θ
    · simp only [Fin.mk_one, Fin.isValue, xrayLine_apply_one, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real, xrayOrthDir_apply_zero,
        xrayOrthDir_apply_one, xrayUnitDir_apply_zero, xrayUnitDir_apply_one]
      linear_combination x 1 * Real.sin_sq_add_cos_sq θ
  norm_map' p := by
    change ‖xrayLine θ p.ofLp.1 p.ofLp.2‖ = ‖p‖
    rw [norm_xrayLine_eq_sqrt, WithLp.prod_norm_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_xrayLine_uncurry (θ : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ xrayLine θ p.1 p.2) (volume.prod volume) volume :=
  (xrayCoordIsometry θ).measurePreserving.comp (WithLp.volume_preserving_toLp ℝ ℝ)

private def xrayLineMeasurableEquiv (θ : ℝ) : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (ℝ × ℝ)).trans (xrayCoordIsometry θ).toMeasurableEquiv

@[simp]
private lemma xrayLineMeasurableEquiv_apply (θ : ℝ) (p : ℝ × ℝ) :
    xrayLineMeasurableEquiv θ p = xrayLine θ p.1 p.2 :=
  rfl

/-- **Fubini equivalence for finite-width strip detectors**: for `0 ≤ w` and `μ` integrable on
`EuclideanSpace ℝ (Fin 2)`, integrating `xrayTransform μ θ (r + δ)` across `δ ∈ [-(w / 2), w / 2]`
equals the 2D Lebesgue integral of `μ` over `parallelStrip2D θ r w`. -/
theorem intervalIntegral_xrayTransform_eq_setIntegral_parallelStrip2D
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ} (hμ : Integrable μ volume) (θ r : ℝ) {w : ℝ}
    (hw : 0 ≤ w) :
    ∫ δ in -(w / 2)..(w / 2), xrayTransform μ θ (r + δ) =
      ∫ x in parallelStrip2D θ r w, μ x := by
  have hmp : MeasurePreserving (xrayLineMeasurableEquiv θ) (volume.prod volume) volume :=
    measurePreserving_xrayLine_uncurry θ
  have hemb : MeasurableEmbedding (xrayLineMeasurableEquiv θ) :=
    (xrayLineMeasurableEquiv θ).measurableEmbedding
  have hpre : (xrayLineMeasurableEquiv θ) ⁻¹' parallelStrip2D θ r w =
      Set.Icc (r - w / 2) (r + w / 2) ×ˢ Set.univ := by
    ext ⟨s, t⟩
    simp
  have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦ μ (xrayLine θ p.1 p.2))
      (Set.Icc (r - w / 2) (r + w / 2) ×ˢ Set.univ) (volume.prod volume) :=
    (hmp.integrable_comp_of_integrable hμ).integrableOn
  rw [← hmp.setIntegral_preimage_emb hemb μ (parallelStrip2D θ r w), hpre]
  simp only [xrayLineMeasurableEquiv_apply]
  rw [setIntegral_prod _ hprod_int]
  simp only [Measure.restrict_univ, ← xrayTransform_def]
  have hle : -(w / 2) ≤ w / 2 := by linarith
  have hshift := intervalIntegral.integral_comp_add_left (fun s ↦ xrayTransform μ θ s) r
    (a := -(w / 2)) (b := w / 2)
  have hbounds : r + -(w / 2) = r - w / 2 := by ring
  rw [hbounds] at hshift
  rw [hshift, intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

/-- Area-integral representation of `Papers.arxiv_2511_12235.stripDetectorModel` for `0 ≤ w` and
integrable `μ`. -/
theorem stripDetectorModel_eq_setIntegral_add {μ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hμ : Integrable μ volume) (θ r : ℝ) {w : ℝ} (hw : 0 ≤ w) (ε : ℝ) :
    stripDetectorModel μ θ r w ε = (∫ x in parallelStrip2D θ r w, μ x) + ε := by
  rw [stripDetectorModel_def,
    intervalIntegral_xrayTransform_eq_setIntegral_parallelStrip2D hμ θ r hw]

/-! ### Forward CT Models, Piecewise-Constant Discretization, and System Matrix Consistency -/

section Discretization

/-- Piecewise-constant pixel/voxel field `x ↦ ∑ j, (grid j).indicator (fun _ ↦ u j) x` associated to
a finite grid `grid : J → Set E` and coefficient vector `u : J → ℝ`. -/
def voxelField {E J : Type*} [Fintype J] (grid : J → Set E) (u : J → ℝ) (x : E) : ℝ :=
  ∑ j : J, (grid j).indicator (fun _ ↦ u j) x

/-- Definitional formula for `Papers.arxiv_2511_12235.voxelField`. -/
theorem voxelField_def {E J : Type*} [Fintype J] (grid : J → Set E) (u : J → ℝ) :
    voxelField grid u = fun x ↦ ∑ j : J, (grid j).indicator (fun _ ↦ u j) x :=
  (rfl)

@[simp, grind =]
theorem voxelField_zero {E J : Type*} [Fintype J] (grid : J → Set E) :
    voxelField grid (0 : J → ℝ) = 0 := by
  ext x
  simp [voxelField_def]

/-- Additivity of `Papers.arxiv_2511_12235.voxelField` in the voxel coefficient vector `u`. -/
@[simp, grind =]
theorem voxelField_add {E J : Type*} [Fintype J] (grid : J → Set E) (u v : J → ℝ) :
    voxelField grid (u + v) = voxelField grid u + voxelField grid v := by
  ext x
  simp only [voxelField_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ grid j <;> simp [hx]

/-- Scalar homogeneity of `voxelField` in the voxel coefficient vector `u`. -/
@[simp, grind =]
theorem voxelField_smul {E J : Type*} [Fintype J] (grid : J → Set E) (c : ℝ) (u : J → ℝ) :
    voxelField grid (c • u) = c • voxelField grid u := by
  ext x
  simp only [voxelField_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ grid j <;> simp [hx]

/-- Nonnegativity of `Papers.arxiv_2511_12235.voxelField` when `0 ≤ u`. -/
theorem voxelField_nonneg {E J : Type*} [Fintype J] (grid : J → Set E) {u : J → ℝ} (hu : 0 ≤ u) :
    0 ≤ voxelField grid u := by
  intro x
  rw [Pi.zero_apply, voxelField_def]
  exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ hu j) x

/-- On a pairwise-disjoint voxel grid, `voxelField grid u` evaluates to `u j` at every point
`x ∈ grid j`. -/
theorem voxelField_apply_of_mem {E J : Type*} [Fintype J] {grid : J → Set E}
    (hdisj : Pairwise (Disjoint on grid)) (u : J → ℝ) {j : J} {x : E} (hx : x ∈ grid j) :
    voxelField grid u x = u j := by
  rw [voxelField_def]
  dsimp only
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro k _ hkj
    exact Set.indicator_of_notMem (Disjoint.notMem_of_mem_right (hdisj hkj) hx) _
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma voxelField_eq_sum_smul_indicator {E J : Type*} [Fintype J] (grid : J → Set E)
    (u : J → ℝ) :
    voxelField grid u = ∑ j : J, u j • (grid j).indicator (1 : E → ℝ) := by
  ext x
  simp only [voxelField_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hx : x ∈ grid j <;> simp [hx]

/-- Continuous CT forward measurement model `p = 𝒲 μ + ε` with linear forward operator `𝒲` and
additive measurement noise `ε`. -/
def ctMeasurement {E I : Type*} (𝒲 : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (μ : E → ℝ) (ε : I → ℝ) : I → ℝ :=
  𝒲 μ + ε

/-- Definitional formula for `Papers.arxiv_2511_12235.ctMeasurement`. -/
theorem ctMeasurement_def {E I : Type*} (𝒲 : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (μ : E → ℝ) (ε : I → ℝ) :
    ctMeasurement 𝒲 μ ε = 𝒲 μ + ε :=
  (rfl)

@[simp, grind =]
theorem ctMeasurement_apply {E I : Type*} (𝒲 : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (μ : E → ℝ) (ε : I → ℝ)
    (i : I) :
    ctMeasurement 𝒲 μ ε i = 𝒲 μ i + ε i :=
  (rfl)

/-- Discretized CT forward measurement model `p = W.mulVec u + ε` with system matrix `W`, voxel
coefficients `u`, and additive noise `ε`. -/
def discreteCTMeasurement {I J : Type*} [Fintype J] (W : Matrix I J ℝ) (u : J → ℝ) (ε : I → ℝ) :
    I → ℝ :=
  W.mulVec u + ε

/-- Definitional formula for `Papers.arxiv_2511_12235.discreteCTMeasurement`. -/
theorem discreteCTMeasurement_def {I J : Type*} [Fintype J] (W : Matrix I J ℝ) (u : J → ℝ)
    (ε : I → ℝ) :
    discreteCTMeasurement W u ε = W.mulVec u + ε :=
  (rfl)

@[simp, grind =]
theorem discreteCTMeasurement_apply {I J : Type*} [Fintype J] (W : Matrix I J ℝ) (u : J → ℝ)
    (ε : I → ℝ) (i : I) :
    discreteCTMeasurement W u ε i = W.mulVec u i + ε i :=
  (rfl)

/-- Consistency of a system matrix `W` with respect to a linear CT forward operator `𝒲` and voxel
grid `grid`: `𝒲 (voxelField grid u) = W.mulVec u` holds identically for all voxel coefficient
vectors `u : J → ℝ`. -/
def IsConsistentSystemMatrix {E I J : Type*} [Fintype J] (W : Matrix I J ℝ)
    (𝒲 : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (grid : J → Set E) : Prop :=
  ∀ u : J → ℝ, 𝒲 (voxelField grid u) = W.mulVec u

/-- Definitional formula for `Papers.arxiv_2511_12235.IsConsistentSystemMatrix`. -/
theorem isConsistentSystemMatrix_def {E I J : Type*} [Fintype J] (W : Matrix I J ℝ)
    (𝒲 : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (grid : J → Set E) :
    IsConsistentSystemMatrix W 𝒲 grid = ∀ u : J → ℝ, 𝒲 (voxelField grid u) = W.mulVec u :=
  (rfl)

@[simp, grind =]
theorem isConsistentSystemMatrix_iff {E I J : Type*} [Fintype J] {W : Matrix I J ℝ}
    {𝒲 : (E → ℝ) →ₗ[ℝ] (I → ℝ)} {grid : J → Set E} :
    IsConsistentSystemMatrix W 𝒲 grid ↔ ∀ u : J → ℝ, 𝒲 (voxelField grid u) = W.mulVec u :=
  (Iff.rfl)

/-- Under `IsConsistentSystemMatrix W 𝒲 grid`, the continuous CT forward measurement of any
piecewise-constant voxel field `voxelField grid u` coincides identically with the discrete CT
measurement `discreteCTMeasurement W u ε`. -/
theorem ctMeasurement_voxelField_eq_discreteCTMeasurement {E I J : Type*} [Fintype J]
    {W : Matrix I J ℝ} {𝒲 : (E → ℝ) →ₗ[ℝ] (I → ℝ)} {grid : J → Set E}
    (hW : IsConsistentSystemMatrix W 𝒲 grid) (u : J → ℝ) (ε : I → ℝ) :
    ctMeasurement 𝒲 (voxelField grid u) ε = discreteCTMeasurement W u ε := by
  rw [ctMeasurement_def, discreteCTMeasurement_def, hW u]

/-- **Entrywise characterization of consistent system matrices**: `W` is consistent with `𝒲` on
`grid` if and only if each matrix entry `W i j` equals the `i`-th forward measurement of the `j`-th
voxel indicator `(grid j).indicator 1`. -/
theorem isConsistentSystemMatrix_iff_entry {E I J : Type*} [Fintype J] (W : Matrix I J ℝ)
    (𝒲 : (E → ℝ) →ₗ[ℝ] (I → ℝ)) (grid : J → Set E) :
    IsConsistentSystemMatrix W 𝒲 grid ↔ ∀ i j, W i j = 𝒲 ((grid j).indicator 1) i := by
  classical
  constructor
  · intro hW i j
    have hsingle : voxelField grid (Pi.single j 1) = (grid j).indicator (1 : E → ℝ) := by
      rw [voxelField_eq_sum_smul_indicator, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have heval := congrFun (hW (Pi.single j 1)) i
    rw [hsingle, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at heval
    exact heval.symm
  · intro hentry u
    ext i
    rw [voxelField_eq_sum_smul_indicator, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hentry i j, mul_comm]

/-- Normalized beam-volume projection functional `i ↦ (∫ x in beams i, μ x ∂ν) / cellVol`
integrating `μ` over detector beam region `beams i` with respect to ambient measure `ν` and scaling
by normalization factor `cellVol`. -/
def beamVolumeProj {E I : Type*} [MeasurableSpace E] (ν : Measure E) (beams : I → Set E)
    (cellVol : ℝ) (μ : E → ℝ) (i : I) : ℝ :=
  (∫ x in beams i, μ x ∂ν) / cellVol

/-- Definitional formula for `Papers.arxiv_2511_12235.beamVolumeProj`. -/
theorem beamVolumeProj_def {E I : Type*} [MeasurableSpace E] (ν : Measure E) (beams : I → Set E)
    (cellVol : ℝ) (μ : E → ℝ) :
    beamVolumeProj ν beams cellVol μ = fun i ↦ (∫ x in beams i, μ x ∂ν) / cellVol :=
  (rfl)

@[simp, grind =]
theorem beamVolumeProj_apply {E I : Type*} [MeasurableSpace E] (ν : Measure E) (beams : I → Set E)
    (cellVol : ℝ) (μ : E → ℝ) (i : I) :
    beamVolumeProj ν beams cellVol μ i = (∫ x in beams i, μ x ∂ν) / cellVol :=
  (rfl)

private lemma integrable_and_integral_finset_sum_real {E J : Type*} [MeasurableSpace E]
    (ν : Measure E) (s : Finset J) (f : J → E → ℝ) (hf : ∀ j ∈ s, Integrable (f j) ν) :
    Integrable (fun x ↦ ∑ j ∈ s, f j x) ν ∧
      (∫ x, (∑ j ∈ s, f j x) ∂ν) = ∑ j ∈ s, ∫ x, f j x ∂ν := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons j t hjt ih =>
    obtain ⟨h_int, h_eq⟩ := ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)
    have hj : Integrable (f j) ν := hf j (Finset.mem_cons_self j t)
    simp_rw [Finset.sum_cons]
    exact ⟨hj.add h_int, by rw [integral_add hj h_int, h_eq]⟩

/-- **Volume-based system matrix consistency theorem**: for measurable beam regions `beams` and
measurable voxels `grid` with finite pairwise intersection measures `ν (beams i ∩ grid j) ≠ ⊤` and
nonzero normalization `cellVol ≠ 0`, `beamVolumeProj ν beams cellVol` agrees with `W.mulVec` on all
voxel fields if and only if `W i j = ν.real (beams i ∩ grid j) / cellVol` for all `i` and `j`. -/
theorem beamVolumeProj_voxelField_eq_mulVec_iff {E I J : Type*} [MeasurableSpace E] [Fintype J]
    {ν : Measure E} {beams : I → Set E} {grid : J → Set E} {cellVol : ℝ}
    (hbeams : ∀ i, MeasurableSet (beams i)) (hgrid : ∀ j, MeasurableSet (grid j))
    (hfin : ∀ i j, ν (beams i ∩ grid j) ≠ ⊤) (hvol : cellVol ≠ 0) (W : Matrix I J ℝ) :
    (∀ u : J → ℝ, beamVolumeProj ν beams cellVol (voxelField grid u) = W.mulVec u) ↔
      ∀ i j, W i j = ν.real (beams i ∩ grid j) / cellVol := by
  have hind_sum (i : I) (u : J → ℝ) :
      (beams i).indicator (voxelField grid u) =
        fun x ↦ ∑ j : J, (beams i ∩ grid j).indicator (fun _ ↦ u j) x := by
    ext x
    by_cases hbi : x ∈ beams i
    · simp only [Set.indicator_of_mem hbi, voxelField_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hgj : x ∈ grid j <;> simp [hbi, hgj]
    · simp only [Set.indicator_of_notMem hbi]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hbi]
  have hproj_eval (i : I) (u : J → ℝ) :
      beamVolumeProj ν beams cellVol (voxelField grid u) i =
        (∑ j : J, ν.real (beams i ∩ grid j) * u j) / cellVol := by
    have hterm_int (j : J) (_ : j ∈ (Finset.univ : Finset J)) :
        Integrable ((beams i ∩ grid j).indicator (fun _ ↦ u j)) ν := by
      rw [integrable_indicator_iff ((hbeams i).inter (hgrid j))]
      exact integrableOn_const (hfin i j)
    rw [beamVolumeProj_apply, ← integral_indicator (hbeams i), hind_sum i u,
      (integrable_and_integral_finset_sum_real ν Finset.univ _ hterm_int).2]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_indicator_const _ ((hbeams i).inter (hgrid j)), smul_eq_mul]
  classical
  constructor
  · intro hW i j
    have heval := congrFun (hW (Pi.single j 1)) i
    rw [hproj_eval i (Pi.single j 1), Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      div_eq_iff hvol] at heval
    have hsum : (∑ k : J, ν.real (beams i ∩ grid k) * Pi.single (M := fun _ ↦ ℝ) j 1 k) =
        ν.real (beams i ∩ grid j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [Pi.single_eq_of_ne hkj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hsum] at heval
    exact (eq_div_iff hvol).mpr heval.symm
  · intro hentry u
    ext i
    rw [hproj_eval i u, Matrix.mulVec, dotProduct, div_eq_iff hvol, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : W i j * cellVol = ν.real (beams i ∩ grid j) := (eq_div_iff hvol).mp (hentry i j)
    calc
      ν.real (beams i ∩ grid j) * u j = (W i j * cellVol) * u j := by rw [hij]
      _ = W i j * u j * cellVol := by ring

end Discretization

/-! ### Inconsistency of Single-Ray Line-Based Integration on Finite-Width Strips -/

/-- Concrete two-pixel planar grid on `EuclideanSpace ℝ (Fin 2)` consisting of unit squares
`[0, 1] × [0, 1]` (`j = 0`) and `[0, 1] × [1, 2]` (`j = 1`). -/
def twoPixelGrid2D : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1}
  | 1 => {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 1 2}

/-- Definitional formula for `Papers.arxiv_2511_12235.twoPixelGrid2D`. -/
theorem twoPixelGrid2D_def :
    twoPixelGrid2D = fun j : Fin 2 ↦
      match j with
      | 0 => {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1}
      | 1 => {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 1 2} :=
  (rfl)

@[simp, grind =]
theorem twoPixelGrid2D_zero :
    twoPixelGrid2D 0 = {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1} :=
  (rfl)

@[simp, grind =]
theorem twoPixelGrid2D_one :
    twoPixelGrid2D 1 = {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 1 2} :=
  (rfl)

/-- Each pixel of `Papers.arxiv_2511_12235.twoPixelGrid2D` is Borel measurable. -/
theorem measurableSet_twoPixelGrid2D (j : Fin 2) :
    MeasurableSet (twoPixelGrid2D j) := by
  fin_cases j
  · exact (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  · exact (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)

private lemma volume_rect2D (a₀ b₀ a₁ b₁ : ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc a₀ b₀ ∧ p 1 ∈ Set.Icc a₁ b₁} =
      ENNReal.ofReal (b₀ - a₀) * ENNReal.ofReal (b₁ - a₁) := by
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p 0 ∈ Set.Icc a₀ b₀ ∧ p 1 ∈ Set.Icc a₁ b₁}
  have hmeas : MeasurableSet R :=
    (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable).inter
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable)
  have hpre : (@WithLp.toLp 2 (Fin 2 → ℝ)) ⁻¹' R =
      Set.univ.pi ![Set.Icc a₀ b₀, Set.Icc a₁ b₁] := by
    ext f
    simp [R, Fin.forall_fin_two]
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage hmeas.nullMeasurableSet, hpre,
    volume_pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc]

/-- The detector strip `parallelStrip2D 0 (4 / 5) 1` (`y ∈ [3 / 10, 13 / 10]`) overlaps pixel `0`
(`[0, 1] × [0, 1]`) in positive 2D Lebesgue area `7 / 10`. -/
theorem volume_real_parallelStrip2D_inter_twoPixelGrid2D_zero :
    volume.real (parallelStrip2D 0 (4 / 5) 1 ∩ twoPixelGrid2D 0) = 7 / 10 := by
  have heq : parallelStrip2D 0 (4 / 5) 1 ∩ twoPixelGrid2D 0 =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc (3 / 10) 1} := by
    ext p
    simp only [Set.mem_inter_iff, mem_parallelStrip2D_iff, twoPixelGrid2D_zero, Set.mem_ofPred_eq,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
      xrayOrthDir_apply_zero, xrayOrthDir_apply_one, Real.sin_zero, Real.cos_zero, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hs1, hs2⟩, ⟨hx1, hx2⟩, hy1, hy2⟩
      exact ⟨⟨hx1, hx2⟩, by linarith, by linarith⟩
    · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨hx1, hx2⟩, by linarith, by linarith⟩
  rw [heq, Measure.real, volume_rect2D, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- The detector strip `parallelStrip2D 0 (4 / 5) 1` (`y ∈ [3 / 10, 13 / 10]`) overlaps pixel `1`
(`[0, 1] × [1, 2]`) in positive 2D Lebesgue area `3 / 10`. -/
theorem volume_real_parallelStrip2D_inter_twoPixelGrid2D_one :
    volume.real (parallelStrip2D 0 (4 / 5) 1 ∩ twoPixelGrid2D 1) = 3 / 10 := by
  have heq : parallelStrip2D 0 (4 / 5) 1 ∩ twoPixelGrid2D 1 =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 1 (13 / 10)} := by
    ext p
    simp only [Set.mem_inter_iff, mem_parallelStrip2D_iff, twoPixelGrid2D_one, Set.mem_ofPred_eq,
      PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
      xrayOrthDir_apply_zero, xrayOrthDir_apply_one, Real.sin_zero, Real.cos_zero, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hs1, hs2⟩, ⟨hx1, hx2⟩, hy1, hy2⟩
      exact ⟨⟨hx1, hx2⟩, by linarith, by linarith⟩
    · rintro ⟨⟨hx1, hx2⟩, hy1, hy2⟩
      exact ⟨⟨by linarith, by linarith⟩, ⟨hx1, hx2⟩, by linarith, by linarith⟩
  rw [heq, Measure.real, volume_rect2D, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- The central ray `xrayLine 0 (4 / 5)` intersects pixel `0` in chord length `1`. -/
theorem volume_real_xrayLine_mem_twoPixelGrid2D_zero :
    volume.real {t : ℝ | xrayLine 0 (4 / 5) t ∈ twoPixelGrid2D 0} = 1 := by
  have heq : {t : ℝ | xrayLine 0 (4 / 5) t ∈ twoPixelGrid2D 0} = Set.Icc 0 1 := by
    ext t
    simp only [Set.mem_ofPred_eq, twoPixelGrid2D_zero, xrayLine_apply_zero, xrayLine_apply_one,
      Real.sin_zero, Real.cos_zero, Set.mem_Icc]
    constructor
    · rintro ⟨⟨ht1, ht2⟩, _, _⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ht1, ht2⟩
      exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
  rw [heq, Real.volume_real_Icc]
  norm_num

/-- The central ray `xrayLine 0 (4 / 5)` misses pixel `1` (`[0, 1] × [1, 2]`) completely, giving
chord length `0`. -/
theorem volume_real_xrayLine_mem_twoPixelGrid2D_one :
    volume.real {t : ℝ | xrayLine 0 (4 / 5) t ∈ twoPixelGrid2D 1} = 0 := by
  have heq : {t : ℝ | xrayLine 0 (4 / 5) t ∈ twoPixelGrid2D 1} = ∅ := by
    ext t
    simp only [Set.mem_ofPred_eq, twoPixelGrid2D_one, xrayLine_apply_zero, xrayLine_apply_one,
      Real.sin_zero, Real.cos_zero, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h1, _⟩
    linarith
  rw [heq]
  simp

/-- **Inconsistency of single-ray line-based discretization**: on the concrete two-pixel planar grid
`twoPixelGrid2D` and finite-width strip `parallelStrip2D 0 (4 / 5) 1`, for **every** scaling factor
`c : ℝ`, the central-ray chord-length matrix
`W_line 0 j = c * volume.real {t : ℝ | xrayLine 0 (4 / 5) t ∈ twoPixelGrid2D j}` fails to reproduce
the strip-area projection `beamVolumeProj volume (fun _ : Fin 1 ↦ parallelStrip2D 0 (4 / 5) 1) 1`
across piecewise-constant pixel fields. -/
theorem not_consistent_lineBased_strip2D (c : ℝ) :
    ¬ ∀ u : Fin 2 → ℝ,
      beamVolumeProj volume (fun _ : Fin 1 ↦ parallelStrip2D 0 (4 / 5) 1) 1
        (voxelField twoPixelGrid2D u) =
        (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
          c * volume.real {t : ℝ | xrayLine 0 (4 / 5) t ∈ twoPixelGrid2D j}).mulVec u := by
  intro hcons
  have hfin (i : Fin 1) (j : Fin 2) :
      volume (parallelStrip2D 0 (4 / 5) 1 ∩ twoPixelGrid2D j) ≠ ⊤ := by
    fin_cases j
    · have sub0 : parallelStrip2D 0 (4 / 5) 1 ∩ twoPixelGrid2D 0 ⊆ twoPixelGrid2D 0 :=
        Set.inter_subset_right
      refine ne_top_of_le_ne_top ?_ (measure_mono sub0)
      rw [twoPixelGrid2D_zero, volume_rect2D]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · have sub1 : parallelStrip2D 0 (4 / 5) 1 ∩ twoPixelGrid2D 1 ⊆ twoPixelGrid2D 1 :=
        Set.inter_subset_right
      refine ne_top_of_le_ne_top ?_ (measure_mono sub1)
      rw [twoPixelGrid2D_one, volume_rect2D]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hentry := (beamVolumeProj_voxelField_eq_mulVec_iff
    (fun _ ↦ measurableSet_parallelStrip2D 0 (4 / 5) 1) measurableSet_twoPixelGrid2D
    hfin one_ne_zero _).mp hcons 0 1
  simp only [Matrix.of_apply, volume_real_xrayLine_mem_twoPixelGrid2D_one, mul_zero,
    volume_real_parallelStrip2D_inter_twoPixelGrid2D_one, div_one] at hentry
  norm_num at hentry

end Papers.arxiv_2511_12235
