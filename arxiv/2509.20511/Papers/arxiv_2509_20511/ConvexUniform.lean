module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Leong, Yann Traonmilin, "A Recovery
   Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm",
   arXiv:2509.20511 (v1), https://arxiv.org/abs/2509.20511. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20511.Defs
public import PaperLib.Geometry.Convex.IntrinsicBallVolume
public import PaperLib.Optimization.VariationalAnalysis.RestrictedLipschitz
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Uniform Measures on Compact Convex Sets for arXiv:2509.20511

Tweedie's formula for the uniform measure on a compact convex set `S`, membership and positivity
properties of `convexUniformDenoiser`, the truncated Gaussian representation, repaired
projection-error bounds (`claim:convex-projection`, `prop:uniform-convex`), and GPGD-VP
convergence rates (`cor:convex-convergence` and geometric noise schedules) from Oscar Leong and
Yann Traonmilin, *A Recovery Theory for Diffusion Priors: Deterministic Analysis of the Implicit
Prior Algorithm* (`arXiv:2509.20511v1`). All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20511

open MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

section DensityAndTweedie

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Noise-convolved density `p_σ = p * N(0, σ² I)` of the uniform probability measure on `S`
with respect to the `s`-dimensional Euclidean Hausdorff measure `μHE[s]`. -/
noncomputable def convexUniformSmoothedDensity [FiniteDimensional ℝ E]
    (S : Set E) (s : ℕ) (σ : ℝ) (y : E) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    (μHE[s] S).toReal⁻¹ *
    ∫ x in S,
      Real.exp (-‖(stdOrthonormalBasis ℝ E).repr (y - x)‖ ^ 2 / (2 * σ ^ 2)) ∂μHE[s]

/-- Definitional equation for `convexUniformSmoothedDensity`. -/
theorem convexUniformSmoothedDensity_def [FiniteDimensional ℝ E]
    (S : Set E) (s : ℕ) (σ : ℝ) (y : E) :
    convexUniformSmoothedDensity S s σ y =
      (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (μHE[s] S).toReal⁻¹ *
        ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) ∂μHE[s] := by
  simp only [convexUniformSmoothedDensity, LinearIsometryEquiv.norm_map]

variable [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_gaussWeight (σ : ℝ) (y : E) :
    Continuous (fun x : E ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))) :=
  Real.continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)

private theorem isFiniteMeasure_restrict_compact {S : Set E} (hcomp : IsCompact S) :
    IsFiniteMeasure (μHE[Module.finrank ℝ (affineSpan ℝ S).direction].restrict S) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact Convex.euclideanHausdorffMeasure_lt_top_of_isCompact hcomp⟩

private theorem integrableOn_of_continuous_compact {F : Type*} [NormedAddCommGroup F]
    {S : Set E} (hcomp : IsCompact S) {f : E → F} (hf : Continuous f) :
    IntegrableOn f S μHE[Module.finrank ℝ (affineSpan ℝ S).direction] := by
  have := isFiniteMeasure_restrict_compact hcomp
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hcomp.measurableSet).mpr (Filter.Eventually.of_forall hC))

private theorem hausdorffMeasure_toReal_pos {S : Set E} (hcomp : IsCompact S)
    (hconv : Convex ℝ S) (hne : S.Nonempty) :
    0 < (μHE[Module.finrank ℝ (affineSpan ℝ S).direction] S).toReal :=
  ENNReal.toReal_pos (Convex.euclideanHausdorffMeasure_pos_of_convex hconv hne).ne'
    (Convex.euclideanHausdorffMeasure_lt_top_of_isCompact hcomp).ne

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_sub_le_two_mul_of_mem_closedBall {S : Set E} {R : ℝ}
    (hS : S ⊆ Metric.closedBall (0 : E) R) {a b : E} (ha : a ∈ S) (hb : b ∈ S) :
    ‖a - b‖ ≤ 2 * R := by
  have ha' : ‖a‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hS ha
  have hb' : ‖b‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hS hb
  calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ R + R := add_le_add ha' hb'
    _ = 2 * R := by ring

/-- Positivity of the Gaussian partition function on a nonempty compact convex set. -/
theorem convexUniformDenoiser_partition_pos {S : Set E} (hcomp : IsCompact S)
    (hconv : Convex ℝ S) (hne : S.Nonempty) (σ : ℝ) (y : E) :
    0 < ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))
        ∂μHE[Module.finrank ℝ (affineSpan ℝ S).direction] := by
  set s := Module.finrank ℝ (affineSpan ℝ S).direction
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall y
  set M' := max M 0
  have hle : ∀ x ∈ S, Real.exp (-M' ^ 2 / (2 * σ ^ 2)) ≤
      Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) := fun x hx ↦ by
    apply Real.exp_le_exp.mpr
    have hx' : dist x y ≤ M := by simpa [Metric.mem_closedBall] using hM hx
    rw [dist_comm, dist_eq_norm] at hx'
    exact div_le_div_of_nonneg_right
      (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) (hx'.trans (le_max_left _ _)) 2))
      (by positivity)
  have hmono := setIntegral_mono_on
    (integrableOn_const (Convex.euclideanHausdorffMeasure_lt_top_of_isCompact hcomp).ne)
    (integrableOn_of_continuous_compact hcomp (continuous_gaussWeight σ y)) hcomp.measurableSet hle
  rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
  exact lt_of_lt_of_le (mul_pos (hausdorffMeasure_toReal_pos hcomp hconv hne) (Real.exp_pos _))
    hmono

/-- Positivity of the noise-convolved uniform convex density `convexUniformSmoothedDensity`. -/
theorem convexUniformSmoothedDensity_pos {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hne : S.Nonempty) {σ : ℝ} (hσ : σ ≠ 0) (y : E) :
    0 < convexUniformSmoothedDensity S (Module.finrank ℝ (affineSpan ℝ S).direction) σ y := by
  rw [convexUniformSmoothedDensity_def]
  have hpiσ : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hvol := hausdorffMeasure_toReal_pos hcomp hconv hne
  have hZ := convexUniformDenoiser_partition_pos hcomp hconv hne σ y
  positivity

/-- The convex uniform denoiser always maps into `S` when `S` is nonempty, compact, and convex. -/
theorem convexUniformDenoiser_mem {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hne : S.Nonempty) (σ : ℝ) (y : E) :
    convexUniformDenoiser S (Module.finrank ℝ (affineSpan ℝ S).direction) σ y ∈ S := by
  set s := Module.finrank ℝ (affineSpan ℝ S).direction
  set μ : Measure E := μHE[s].restrict S
  set Z : ℝ := ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) ∂μHE[s]
  have hZpos : 0 < Z := convexUniformDenoiser_partition_pos hcomp hconv hne σ y
  set w : E → ℝ := fun x ↦ Z⁻¹ * Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))
  have hw_cont : Continuous w := continuous_const.mul (continuous_gaussWeight σ y)
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ mul_nonneg (inv_nonneg.mpr hZpos.le) (Real.exp_pos _).le
  set wNN : E → ℝ≥0 := fun x ↦ ⟨w x, hw_nonneg x⟩
  have hwNN_cont : Continuous wNN := hw_cont.subtype_mk hw_nonneg
  set ν : Measure E := μ.withDensity (fun x ↦ (wNN x : ℝ≥0∞))
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcoe : (fun x ↦ (wNN x : ℝ≥0∞)) = fun x ↦ ENNReal.ofReal (w x) := by
      funext x; exact (ENNReal.ofReal_eq_coe_nnreal (hw_nonneg x)).symm
    have hw_int := integrableOn_of_continuous_compact hcomp hw_cont
    rw [hcoe, ← ofReal_integral_eq_lintegral_ofReal hw_int (Filter.Eventually.of_forall hw_nonneg)]
    have hw1 : ∫ x, w x ∂μ = 1 := by
      change ∫ x in S, Z⁻¹ * Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) ∂μHE[s] = 1
      rw [integral_const_mul, inv_mul_cancel₀ hZpos.ne']
    rw [hw1, ENNReal.ofReal_one]⟩
  have hae_mem : ∀ᵐ x ∂ν, x ∈ S :=
    (withDensity_absolutelyContinuous μ _) (ae_restrict_mem hcomp.measurableSet)
  have hid_int : Integrable (fun x : E ↦ x) ν := by
    rw [integrable_withDensity_iff_integrable_smul₀ hwNN_cont.measurable.aemeasurable]
    exact integrableOn_of_continuous_compact hcomp (hw_cont.smul continuous_id)
  have hmem : (∫ x, x ∂ν) ∈ S := Convex.integral_mem hconv hcomp.isClosed hae_mem hid_int
  have hEq : ∫ x, x ∂ν = convexUniformDenoiser S s σ y := by
    rw [integral_withDensity_eq_integral_smul hwNN_cont.measurable]
    change ∫ x in S, (Z⁻¹ * Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))) • x ∂μHE[s] = _
    simp_rw [mul_smul]; rw [integral_smul, convexUniformDenoiser_def]
  rwa [hEq] at hmem

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_gaussWeight (σ : ℝ) (hσ : σ ≠ 0) (x y : E) :
    HasFDerivAt (fun z ↦ Real.exp (-‖z - x‖ ^ 2 / (2 * σ ^ 2)))
      (innerSL ℝ ((σ ^ 2)⁻¹ • (Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • (x - y)))) y := by
  have h2 : HasFDerivAt (fun z : E ↦ ‖z - x‖ ^ 2) (2 • innerSL ℝ (y - x)) y := by
    simpa [ContinuousLinearMap.comp_id] using ((hasFDerivAt_id y).sub_const x).norm_sq
  have h3 : HasFDerivAt (fun z : E ↦ -‖z - x‖ ^ 2 / (2 * σ ^ 2))
      ((-(2 * σ ^ 2)⁻¹) • (2 • innerSL ℝ (y - x))) y := by
    convert h2.const_mul (-(2 * σ ^ 2)⁻¹) using 1; funext z; ring
  convert h3.exp using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, inner_smul_left, inner_sub_left,
    RCLike.conj_to_real, smul_eq_mul]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  field_simp [hσ2]; ring

/-- Tweedie's formula for the noise-convolved uniform measure on a compact convex set `S`:
`∇ log p_σ(y) = σ⁻² (D_σ(y) - y)`. -/
theorem hasGradientAt_log_convexUniformSmoothedDensity {S : Set E} (hcomp : IsCompact S)
    (hconv : Convex ℝ S) (hne : S.Nonempty) {σ : ℝ} (hσ : σ ≠ 0) (y : E) :
    HasGradientAt
      (fun z ↦ Real.log (convexUniformSmoothedDensity S
        (Module.finrank ℝ (affineSpan ℝ S).direction) σ z))
      ((σ ^ 2)⁻¹ •
        (convexUniformDenoiser S (Module.finrank ℝ (affineSpan ℝ S).direction) σ y - y)) y := by
  set s := Module.finrank ℝ (affineSpan ℝ S).direction
  set μ : Measure E := μHE[s].restrict S
  have := isFiniteMeasure_restrict_compact hcomp
  set g : E → E → ℝ := fun z x ↦ Real.exp (-‖z - x‖ ^ 2 / (2 * σ ^ 2))
  set g' : E → E → E →L[ℝ] ℝ := fun z x ↦ innerSL ℝ ((σ ^ 2)⁻¹ • (g z x • (x - z)))
  obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall y
  set B : ℝ := (σ ^ 2)⁻¹ * (1 + max M 0)
  have hg_int : Integrable (g y) μ :=
    integrableOn_of_continuous_compact hcomp (continuous_gaussWeight σ y)
  have hv_cont : Continuous (fun x ↦ (σ ^ 2)⁻¹ • (g y x • (x - y))) :=
    continuous_const.smul ((continuous_gaussWeight σ y).smul (continuous_id.sub continuous_const))
  have hbound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball y 1, ‖g' z x‖ ≤ B := by
    refine (ae_restrict_iff' hcomp.measurableSet).mpr <|
      Filter.Eventually.of_forall fun x hx z hz ↦ ?_
    have hinner : ‖g' z x‖ ≤ ‖(σ ^ 2)⁻¹ • (g z x • (x - z))‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [innerSL_apply_apply, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ v
    have hgz : g z x ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hxz : ‖x - z‖ ≤ 1 + max M 0 := by
      have hzy : ‖y - z‖ ≤ 1 := by
        have h : dist z y < 1 := Metric.mem_ball.mp hz
        rw [dist_comm, dist_eq_norm] at h; exact h.le
      have hxy : ‖x - y‖ ≤ max M 0 := by
        have h : dist x y ≤ M := by simpa [Metric.mem_closedBall] using hM hx
        rw [dist_eq_norm] at h; exact h.trans (le_max_left _ _)
      calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by abel_nf
        _ ≤ ‖x - y‖ + ‖y - z‖ := norm_add_le _ _
        _ ≤ 1 + max M 0 := by linarith
    have hσ2 : 0 ≤ (σ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg σ)
    have hgz0 : 0 ≤ g z x := (Real.exp_pos _).le
    calc ‖g' z x‖ ≤ ‖(σ ^ 2)⁻¹ • (g z x • (x - z))‖ := hinner
      _ = (σ ^ 2)⁻¹ * (g z x * ‖x - z‖) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hσ2, abs_of_nonneg hgz0]
      _ ≤ (σ ^ 2)⁻¹ * (1 * (1 + max M 0)) := by gcongr
      _ = B := by ring
  have hZ_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds y zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦ (continuous_gaussWeight σ z).aestronglyMeasurable)
    hg_int ((innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).continuous.comp hv_cont).aestronglyMeasurable
    hbound (integrable_const B)
    (Filter.Eventually.of_forall fun x z _ ↦ hasFDerivAt_gaussWeight σ hσ x z)
  rw [(innerSL ℝ : E →L[ℝ] (E →L[ℝ] ℝ)).integral_comp_comm
    (integrableOn_of_continuous_compact hcomp hv_cont)] at hZ_fderiv
  set c : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (μHE[s] S).toReal⁻¹
  have hc_pos : 0 < c := by
    have hpiσ : 0 < 2 * Real.pi * σ ^ 2 := by positivity
    have hvol := hausdorffMeasure_toReal_pos hcomp hconv hne
    positivity
  set Z : ℝ := ∫ x in S, g y x ∂μHE[s]
  have hZ_pos : 0 < Z := convexUniformDenoiser_partition_pos hcomp hconv hne σ y
  have hp_fderiv : HasFDerivAt (fun z ↦ convexUniformSmoothedDensity S s σ z)
      (c • innerSL ℝ (∫ x, (σ ^ 2)⁻¹ • (g y x • (x - y)) ∂μ)) y := by
    have hEq : (fun z ↦ convexUniformSmoothedDensity S s σ z) = fun z ↦ c * ∫ x, g z x ∂μ := by
      funext z; rw [convexUniformSmoothedDensity_def]
    rw [hEq]; exact hZ_fderiv.const_mul c
  have hlog_fderiv := hp_fderiv.log (by
    rw [convexUniformSmoothedDensity_def]; exact (mul_pos hc_pos hZ_pos).ne')
  rw [hasGradientAt_iff_hasFDerivAt]
  have hvec : ∫ x, (σ ^ 2)⁻¹ • (g y x • (x - y)) ∂μ =
      (σ ^ 2)⁻¹ • (Z • (convexUniformDenoiser S s σ y - y)) := by
    rw [integral_smul]; congr 1
    have hsub := convexUniformDenoiser_sub_eq y hZ_pos.ne'
      (integrableOn_of_continuous_compact hcomp ((continuous_gaussWeight σ y).smul continuous_id))
      hg_int
    rw [hsub, smul_smul, mul_inv_cancel₀ hZ_pos.ne', one_smul]
  convert hlog_fderiv using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, innerSL_apply_apply, hvec,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul, convexUniformSmoothedDensity_def]
  change (σ ^ 2)⁻¹ * ⟪convexUniformDenoiser S s σ y - y, v⟫ =
    (c * Z)⁻¹ * (c * ((σ ^ 2)⁻¹ * (Z * ⟪convexUniformDenoiser S s σ y - y, v⟫)))
  field_simp [hc_pos.ne', hZ_pos.ne']

/-- Tweedie's score identity written with `gradient`: `σ² ∇ log p_σ(y) = D_σ(y) - y`. -/
theorem smul_gradient_log_convexUniformSmoothedDensity {S : Set E} (hcomp : IsCompact S)
    (hconv : Convex ℝ S) (hne : S.Nonempty) {σ : ℝ} (hσ : σ ≠ 0) (y : E) :
    σ ^ 2 • gradient
      (fun z ↦ Real.log (convexUniformSmoothedDensity S
        (Module.finrank ℝ (affineSpan ℝ S).direction) σ z)) y =
      convexUniformDenoiser S (Module.finrank ℝ (affineSpan ℝ S).direction) σ y - y := by
  rw [(hasGradientAt_log_convexUniformSmoothedDensity hcomp hconv hne hσ y).gradient,
    smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_smul]

end DensityAndTweedie

section TruncatedGaussianAndBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Step 1 (`supp:262-265`): Truncated Gaussian representation of `D_σ(y) - xStar` on the shifted
set `S_* = (fun x ↦ x - xStar) '' S`. -/
theorem convexUniformDenoiser_sub_proj_eq {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hne : S.Nonempty) (σ : ℝ) (y xStar : E) :
    convexUniformDenoiser S (Module.finrank ℝ (affineSpan ℝ S).direction) σ y - xStar =
      (∫ z in (fun x ↦ x - xStar) '' S,
          Real.exp (-‖z - (y - xStar)‖ ^ 2 / (2 * σ ^ 2))
            ∂μHE[Module.finrank ℝ (affineSpan ℝ S).direction])⁻¹ •
        ∫ z in (fun x ↦ x - xStar) '' S,
          Real.exp (-‖z - (y - xStar)‖ ^ 2 / (2 * σ ^ 2)) • z
            ∂μHE[Module.finrank ℝ (affineSpan ℝ S).direction] := by
  set s := Module.finrank ℝ (affineSpan ℝ S).direction
  set e : E ≃ᵢ E := IsometryEquiv.addRight (-xStar)
  have he_apply : ∀ x, e x = x - xStar := fun x ↦ (sub_eq_add_neg x xStar).symm
  have hmp : MeasurePreserving e μHE[s] μHE[s] := ⟨e.continuous.measurable, by
    ext A hA
    rw [Measure.map_apply e.continuous.measurable hA, e.isometry.euclideanHausdorffMeasure_preimage,
      e.surjective.range_eq, Set.inter_univ]⟩
  have himg : (fun x ↦ x - xStar) '' S = e '' S := by ext z; simp [he_apply]
  have hnorm_eq : ∀ x, ‖e x - (y - xStar)‖ = ‖y - x‖ := fun x ↦ by
    rw [he_apply, show x - xStar - (y - xStar) = -(y - x) by abel, norm_neg]
  have hden_eq :
      ∫ z in (fun x ↦ x - xStar) '' S, Real.exp (-‖z - (y - xStar)‖ ^ 2 / (2 * σ ^ 2)) ∂μHE[s] =
        ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) ∂μHE[s] := by
    rw [himg, hmp.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
    exact setIntegral_congr_fun hcomp.measurableSet fun x _ ↦ by rw [hnorm_eq x]
  have hnum_eq :
      ∫ z in (fun x ↦ x - xStar) '' S,
          Real.exp (-‖z - (y - xStar)‖ ^ 2 / (2 * σ ^ 2)) • z ∂μHE[s] =
        ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • (x - xStar) ∂μHE[s] := by
    rw [himg, hmp.setIntegral_image_emb e.toHomeomorph.measurableEmbedding]
    exact setIntegral_congr_fun hcomp.measurableSet fun x _ ↦ by rw [hnorm_eq x, he_apply]
  rw [hden_eq, hnum_eq]
  exact convexUniformDenoiser_sub_eq xStar
    (convexUniformDenoiser_partition_pos hcomp hconv hne σ y).ne'
    (integrableOn_of_continuous_compact hcomp ((continuous_gaussWeight σ y).smul continuous_id))
    (integrableOn_of_continuous_compact hcomp (continuous_gaussWeight σ y))

/-- Weighted Cauchy-Schwarz / Jensen inequality for the centered denoiser integral. -/
private theorem norm_sq_weighted_integral_le {S : Set E} (hcomp : IsCompact S)
    {w : E → ℝ} (hw_cont : Continuous w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hZ_pos : 0 < ∫ x in S, w x ∂μHE[Module.finrank ℝ (affineSpan ℝ S).direction])
    (xStar : E) :
    ‖(∫ x in S, w x ∂μHE[Module.finrank ℝ (affineSpan ℝ S).direction])⁻¹ •
        ∫ x in S, w x • (x - xStar) ∂μHE[Module.finrank ℝ (affineSpan ℝ S).direction]‖ ^ 2 ≤
      (∫ x in S, w x ∂μHE[Module.finrank ℝ (affineSpan ℝ S).direction])⁻¹ *
        ∫ x in S, w x * ‖x - xStar‖ ^ 2 ∂μHE[Module.finrank ℝ (affineSpan ℝ S).direction] := by
  set s := Module.finrank ℝ (affineSpan ℝ S).direction
  set Z : ℝ := ∫ x in S, w x ∂μHE[s]
  set I₁ : ℝ := ∫ x in S, w x * ‖x - xStar‖ ∂μHE[s]
  set I₂ : ℝ := ∫ x in S, w x * ‖x - xStar‖ ^ 2 ∂μHE[s]
  have hint0 : IntegrableOn w S μHE[s] := integrableOn_of_continuous_compact hcomp hw_cont
  have hint1 : IntegrableOn (fun x ↦ w x * ‖x - xStar‖) S μHE[s] :=
    integrableOn_of_continuous_compact hcomp (hw_cont.mul (continuous_id.sub continuous_const).norm)
  have hint2 : IntegrableOn (fun x ↦ w x * ‖x - xStar‖ ^ 2) S μHE[s] :=
    integrableOn_of_continuous_compact hcomp
      (hw_cont.mul ((continuous_id.sub continuous_const).norm.pow 2))
  have hnorm_le : ‖∫ x in S, w x • (x - xStar) ∂μHE[s]‖ ≤ I₁ :=
    (norm_integral_le_integral_norm _).trans_eq <| setIntegral_congr_fun hcomp.measurableSet
      fun x _ ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nonneg x)]
  set t : ℝ := I₁ / Z
  have hquad_nonneg : 0 ≤ ∫ x in S, w x * (‖x - xStar‖ - t) ^ 2 ∂μHE[s] :=
    setIntegral_nonneg hcomp.measurableSet fun x _ ↦ mul_nonneg (hw_nonneg x) (sq_nonneg _)
  have hquad_eq :
      ∫ x in S, w x * (‖x - xStar‖ - t) ^ 2 ∂μHE[s] = I₂ - 2 * t * I₁ + t ^ 2 * Z := by
    have hfun : (fun x ↦ w x * (‖x - xStar‖ - t) ^ 2) =
        fun x ↦ (w x * ‖x - xStar‖ ^ 2 - (2 * t) * (w x * ‖x - xStar‖)) + t ^ 2 * w x := by
      funext x; ring
    have hint12 : IntegrableOn (fun x ↦ w x * ‖x - xStar‖ ^ 2 - (2 * t) * (w x * ‖x - xStar‖))
        S μHE[s] := hint2.sub (hint1.const_mul (2 * t))
    rw [hfun, integral_add hint12 (hint0.const_mul (t ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * t)), integral_const_mul, integral_const_mul]
  have hcs : I₁ ^ 2 ≤ Z * I₂ := by
    have h0 : 0 ≤ Z * (I₂ - 2 * (I₁ / Z) * I₁ + (I₁ / Z) ^ 2 * Z) :=
      mul_nonneg hZ_pos.le (hquad_eq ▸ hquad_nonneg)
    have h1 : Z * (I₂ - 2 * (I₁ / Z) * I₁ + (I₁ / Z) ^ 2 * Z) = Z * I₂ - I₁ ^ 2 := by
      field_simp [hZ_pos.ne']; ring
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hZ_pos.le), mul_pow]
  calc Z⁻¹ ^ 2 * ‖∫ x in S, w x • (x - xStar) ∂μHE[s]‖ ^ 2
      ≤ Z⁻¹ ^ 2 * I₁ ^ 2 := by gcongr
    _ ≤ Z⁻¹ ^ 2 * (Z * I₂) := by gcongr
    _ = Z⁻¹ * I₂ := by field_simp [hZ_pos.ne']

/-- Strengthened Step 2 tail-vs-ball exponential bound with exponent `-δ² / (4 σ²)`. -/
private theorem claim_convex_projection_step2_quarter {S : Set E} (hcomp : IsCompact S)
    (hconv : Convex ℝ S) (h0 : (0 : E) ∈ intrinsicInterior ℝ S)
    {r R R_S σ δ : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ∩ (affineSpan ℝ S : Set E) ⊆ S)
    (hbound : S ⊆ Metric.closedBall (0 : E) R)
    (hRS : S ⊆ Metric.closedBall (0 : E) R_S)
    (hσ : 0 < σ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {y xStar : E} (hxStar : xStar ∈ VariationalAnalysis.nearestPts S y) :
    let s := Module.finrank ℝ (affineSpan ℝ S).direction
    let κ := Convex.intrinsicBallVolumeConst s r R
    let ε := δ ^ 2 / (8 * max 1 (Metric.infDist y S))
    ‖convexUniformDenoiser S s σ y - xStar‖ ^ 2 ≤
      δ ^ 2 + (2 * R_S) ^ 2 * ((μHE[s] S).toReal / (κ * ε ^ s)) *
        Real.exp (-δ ^ 2 / (4 * σ ^ 2)) := by
  intro s κ ε
  have hne : S.Nonempty := ⟨0, intrinsicInterior_subset h0⟩
  have hd_eq : ‖y - xStar‖ = Metric.infDist y S := by
    rw [← dist_eq_norm]
    exact (VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.mp hxStar).2
  set d : ℝ := Metric.infDist y S
  set M : ℝ := max 1 d
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hε_pos : 0 < ε := div_pos (pow_pos hδ.1 2) (by positivity)
  have hε_le_one : ε ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [hδ.1, hδ.2, hM1])
  set w : E → ℝ := fun x ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))
  have hw_cont : Continuous w := continuous_gaussWeight σ y
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦ (Real.exp_pos _).le
  set Z : ℝ := ∫ x in S, w x ∂μHE[s]
  have hZ_pos : 0 < Z := convexUniformDenoiser_partition_pos hcomp hconv hne σ y
  have hint_den : IntegrableOn w S μHE[s] := integrableOn_of_continuous_compact hcomp hw_cont
  have hjensen : ‖convexUniformDenoiser S s σ y - xStar‖ ^ 2 ≤
      Z⁻¹ * ∫ x in S, w x * ‖x - xStar‖ ^ 2 ∂μHE[s] := by
    rw [convexUniformDenoiser_sub_eq xStar hZ_pos.ne'
      (integrableOn_of_continuous_compact hcomp (hw_cont.smul continuous_id)) hint_den]
    exact norm_sq_weighted_integral_le hcomp hw_cont hw_nonneg hZ_pos xStar
  set T : Set E := S ∩ {x : E | δ < ‖x - xStar‖}
  have hT_meas : MeasurableSet T :=
    hcomp.measurableSet.inter
      (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hT_sub : T ⊆ S := Set.inter_subset_left
  have hpt : ∀ x ∈ S, w x * ‖x - xStar‖ ^ 2 ≤
      δ ^ 2 * w x + (2 * R_S) ^ 2 * T.indicator w x := fun x hx ↦ by
    by_cases hxt : δ < ‖x - xStar‖
    · have hxT : x ∈ T := ⟨hx, hxt⟩
      rw [Set.indicator_of_mem hxT]
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le_two_mul_of_mem_closedBall hRS hx hxStar.1) 2
      nlinarith [hw_nonneg x, sq_nonneg δ]
    · push Not at hxt
      have hxT : x ∉ T := fun h ↦ not_lt_of_ge hxt h.2
      rw [Set.indicator_of_notMem hxT, mul_zero, add_zero]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hxt 2
      nlinarith [hw_nonneg x]
  have hsplit : ∫ x in S, w x * ‖x - xStar‖ ^ 2 ∂μHE[s] ≤
      δ ^ 2 * Z + (2 * R_S) ^ 2 * ∫ x in T, w x ∂μHE[s] := by
    have hsum_int : IntegrableOn (fun x ↦ δ ^ 2 * w x + (2 * R_S) ^ 2 * T.indicator w x)
        S μHE[s] := (hint_den.const_mul (δ ^ 2)).add ((hint_den.indicator hT_meas).const_mul _)
    have h1 := setIntegral_mono_on
      (integrableOn_of_continuous_compact hcomp
        (hw_cont.mul ((continuous_id.sub continuous_const).norm.pow 2)))
      hsum_int hcomp.measurableSet hpt
    rw [integral_add (hint_den.const_mul _) ((hint_den.indicator hT_meas).const_mul _),
      integral_const_mul, integral_const_mul, setIntegral_indicator hT_meas,
      Set.inter_eq_right.mpr hT_sub] at h1
    exact h1
  have htail_le : ∫ x in T, w x ∂μHE[s] ≤
      Real.exp (-(δ ^ 2 + d ^ 2) / (2 * σ ^ 2)) * (μHE[s] S).toReal := by
    have hT_fin : μHE[s] T ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hT_sub)
        (Convex.euclideanHausdorffMeasure_lt_top_of_isCompact hcomp)).ne
    have h1 := setIntegral_mono_on (hint_den.mono_set hT_sub)
      (integrableOn_const (C := Real.exp (-(δ ^ 2 + d ^ 2) / (2 * σ ^ 2))) hT_fin) hT_meas
      fun x hx ↦ Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right (neg_le_neg (by
        have hinner := (VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hconv).mp
          hxStar |>.2 x hx.1
        have hdecom : y - x = (y - xStar) - (x - xStar) := by abel
        rw [hdecom, norm_sub_sq_real, hd_eq]
        linarith [pow_le_pow_left₀ hδ.1.le hx.2.le 2])) (by positivity)
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (Convex.euclideanHausdorffMeasure_lt_top_of_isCompact hcomp).ne
        (measure_mono hT_sub)) (Real.exp_pos _).le)
  set Bset : Set E := Metric.ball xStar ε ∩ S
  have hB_meas : MeasurableSet Bset := Metric.isOpen_ball.measurableSet.inter hcomp.measurableSet
  have hB_sub : Bset ⊆ S := Set.inter_subset_right
  have hZ_ge : Real.exp (-(d ^ 2 + 2 * ε * d + ε ^ 2) / (2 * σ ^ 2)) * (κ * ε ^ s) ≤ Z := by
    have hB_fin : μHE[s] Bset ≠ ⊤ :=
      (lt_of_le_of_lt (measure_mono hB_sub)
        (Convex.euclideanHausdorffMeasure_lt_top_of_isCompact hcomp)).ne
    have h1 := setIntegral_mono_on
      (integrableOn_const (C := Real.exp (-(d ^ 2 + 2 * ε * d + ε ^ 2) / (2 * σ ^ 2))) hB_fin)
      (hint_den.mono_set hB_sub) hB_meas
      fun x hx ↦ Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right (neg_le_neg (by
        have hxB : ‖x - xStar‖ ≤ ε := by
          have h := Metric.mem_ball.mp hx.1; rw [dist_eq_norm] at h; exact h.le
        have hnorm : ‖y - x‖ ≤ d + ε := by
          calc ‖y - x‖ = ‖(y - xStar) - (x - xStar)‖ := by abel_nf
            _ ≤ ‖y - xStar‖ + ‖x - xStar‖ := norm_sub_le _ _
            _ ≤ d + ε := by rw [hd_eq]; linarith
        linarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
          show (d + ε) ^ 2 = d ^ 2 + 2 * ε * d + ε ^ 2 by ring])) (by positivity)
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm] at h1
    have h2 : ∫ x in Bset, w x ∂μHE[s] ≤ Z :=
      setIntegral_mono_set hint_den (Filter.Eventually.of_forall hw_nonneg) hB_sub.eventuallySubset
    have hvol := Convex.intrinsicBallVolumeLower_zero_toReal hconv h0 hr hball hbound hxStar.1
      hε_pos hε_le_one
    exact (mul_le_mul_of_nonneg_left hvol (Real.exp_pos _).le).trans (h1.trans h2)
  have hκε_pos : 0 < κ * ε ^ s :=
    mul_pos (Convex.intrinsicBallVolumeConst_pos s hr) (pow_pos hε_pos s)
  have hratio : Z⁻¹ * ∫ x in T, w x ∂μHE[s] ≤
      ((μHE[s] S).toReal / (κ * ε ^ s)) * Real.exp (-δ ^ 2 / (4 * σ ^ 2)) := by
    have hstep1 := mul_le_mul (inv_anti₀ (mul_pos (Real.exp_pos _) hκε_pos) hZ_ge) htail_le
      (setIntegral_nonneg hT_meas fun x _ ↦ hw_nonneg x)
      (inv_nonneg.mpr (mul_pos (Real.exp_pos _) hκε_pos).le)
    have hrew : (Real.exp (-(d ^ 2 + 2 * ε * d + ε ^ 2) / (2 * σ ^ 2)) * (κ * ε ^ s))⁻¹ *
          (Real.exp (-(δ ^ 2 + d ^ 2) / (2 * σ ^ 2)) * (μHE[s] S).toReal) =
        ((μHE[s] S).toReal / (κ * ε ^ s)) *
          Real.exp ((2 * ε * d + ε ^ 2 - δ ^ 2) / (2 * σ ^ 2)) := by
      rw [mul_inv, ← Real.exp_neg, div_eq_mul_inv]
      calc (Real.exp (-(-(d ^ 2 + 2 * ε * d + ε ^ 2) / (2 * σ ^ 2))) * (κ * ε ^ s)⁻¹) *
              (Real.exp (-(δ ^ 2 + d ^ 2) / (2 * σ ^ 2)) * (μHE[s] S).toReal)
          = (μHE[s] S).toReal * (κ * ε ^ s)⁻¹ *
              (Real.exp (-(-(d ^ 2 + 2 * ε * d + ε ^ 2) / (2 * σ ^ 2))) *
                Real.exp (-(δ ^ 2 + d ^ 2) / (2 * σ ^ 2))) := by ring
        _ = (μHE[s] S).toReal * (κ * ε ^ s)⁻¹ *
              Real.exp ((2 * ε * d + ε ^ 2 - δ ^ 2) / (2 * σ ^ 2)) := by
            rw [← Real.exp_add]; congr 2; ring
    have h2εd : 2 * ε * d ≤ δ ^ 2 / 4 := by
      have h1 : 2 * ε * d = (δ ^ 2 / 4) * (d / M) := by
        dsimp only [ε, M, d]; field_simp [hMpos.ne']; ring
      rw [h1]; nlinarith [sq_nonneg δ, (div_le_one hMpos).mpr (le_max_right 1 d)]
    have hε2 : ε ^ 2 ≤ δ ^ 2 / 64 := by
      have h1 : ε ^ 2 = δ ^ 2 * (δ ^ 2 / (64 * M ^ 2)) := by dsimp only [ε, M, d]; ring
      have h2 : δ ^ 2 / (64 * M ^ 2) ≤ 1 / 64 :=
        (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
          (by nlinarith [hδ.1, hδ.2, hM1])
      rw [h1]; nlinarith [sq_nonneg δ]
    have hexp : (2 * ε * d + ε ^ 2 - δ ^ 2) / (2 * σ ^ 2) ≤ -δ ^ 2 / (4 * σ ^ 2) := by
      calc (2 * ε * d + ε ^ 2 - δ ^ 2) / (2 * σ ^ 2)
          ≤ (-(1 / 2) * δ ^ 2) / (2 * σ ^ 2) :=
            div_le_div_of_nonneg_right (by nlinarith [sq_nonneg δ, h2εd, hε2]) (by positivity)
        _ = -δ ^ 2 / (4 * σ ^ 2) := by ring
    refine hstep1.trans ?_
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
      (div_nonneg ENNReal.toReal_nonneg hκε_pos.le)
  calc ‖convexUniformDenoiser S s σ y - xStar‖ ^ 2
      ≤ Z⁻¹ * ∫ x in S, w x * ‖x - xStar‖ ^ 2 ∂μHE[s] := hjensen
    _ ≤ Z⁻¹ * (δ ^ 2 * Z + (2 * R_S) ^ 2 * ∫ x in T, w x ∂μHE[s]) :=
        mul_le_mul_of_nonneg_left hsplit (inv_nonneg.mpr hZ_pos.le)
    _ = δ ^ 2 + (2 * R_S) ^ 2 * (Z⁻¹ * ∫ x in T, w x ∂μHE[s]) := by field_simp [hZ_pos.ne']
    _ ≤ δ ^ 2 + (2 * R_S) ^ 2 * (((μHE[s] S).toReal / (κ * ε ^ s)) *
          Real.exp (-δ ^ 2 / (4 * σ ^ 2))) := by gcongr
    _ = δ ^ 2 + (2 * R_S) ^ 2 * ((μHE[s] S).toReal / (κ * ε ^ s)) *
          Real.exp (-δ ^ 2 / (4 * σ ^ 2)) := by ring

/-- Step 2 (`supp:270-298`): Tail-vs-ball exponential bound for arbitrary `δ ∈ (0, 1)`. -/
theorem claim_convex_projection_step2 {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ S)
    {r R R_S σ δ : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ∩ (affineSpan ℝ S : Set E) ⊆ S)
    (hbound : S ⊆ Metric.closedBall (0 : E) R)
    (hRS : S ⊆ Metric.closedBall (0 : E) R_S)
    (hσ : 0 < σ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {y xStar : E} (hxStar : xStar ∈ VariationalAnalysis.nearestPts S y) :
    let s := Module.finrank ℝ (affineSpan ℝ S).direction
    let κ := Convex.intrinsicBallVolumeConst s r R
    let ε := δ ^ 2 / (8 * max 1 (Metric.infDist y S))
    ‖convexUniformDenoiser S s σ y - xStar‖ ^ 2 ≤
      δ ^ 2 + (2 * R_S) ^ 2 * ((μHE[s] S).toReal / (κ * ε ^ s)) *
        Real.exp (-δ ^ 2 / (8 * σ ^ 2)) := by
  intro s κ ε
  have h1 := claim_convex_projection_step2_quarter hcomp hconv h0 hr hball hbound hRS hσ hδ hxStar
  have hexp : -δ ^ 2 / (4 * σ ^ 2) ≤ -δ ^ 2 / (8 * σ ^ 2) := by
    have : 0 ≤ δ ^ 2 / (8 * σ ^ 2) := by positivity
    linarith [show -δ ^ 2 / (8 * σ ^ 2) - (-δ ^ 2 / (4 * σ ^ 2)) = δ ^ 2 / (8 * σ ^ 2) by ring]
  have hε_pos : 0 < ε := div_pos (pow_pos hδ.1 2)
    (by have : (1 : ℝ) ≤ max 1 (Metric.infDist y S) := le_max_left _ _; positivity)
  have hcoeff : 0 ≤ (2 * R_S) ^ 2 * ((μHE[s] S).toReal / (κ * ε ^ s)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (Convex.intrinsicBallVolumeConst_nonneg s hr) (pow_nonneg hε_pos.le s)))
  exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hcoeff) _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem subset_closedBall_sSup_norm {S : Set E} (hcomp : IsCompact S) :
    S ⊆ Metric.closedBall (0 : E) (sSup ((fun z : E ↦ ‖z‖) '' S)) := fun x hx ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_csSup (hcomp.image continuous_norm).bddAbove ⟨x, hx, rfl⟩

private theorem one_le_hausdorff_div_kappa {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ S) {r R : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ∩ (affineSpan ℝ S : Set E) ⊆ S)
    (hbound : S ⊆ Metric.closedBall (0 : E) R) :
    1 ≤ (μHE[Module.finrank ℝ (affineSpan ℝ S).direction] S).toReal /
      Convex.intrinsicBallVolumeConst (Module.finrank ℝ (affineSpan ℝ S).direction) r R := by
  set s := Module.finrank ℝ (affineSpan ℝ S).direction
  rw [one_le_div (Convex.intrinsicBallVolumeConst_pos s hr)]
  have h1 := Convex.intrinsicBallVolumeLower_zero_toReal hconv h0 hr hball hbound
    (intrinsicInterior_subset h0) zero_lt_one le_rfl
  rw [one_pow, mul_one] at h1
  exact h1.trans <|
    ENNReal.toReal_mono (Convex.euclideanHausdorffMeasure_lt_top_of_isCompact hcomp).ne
      (measure_mono Set.inter_subset_right)

/-- Step 3 (`claim:convex-projection`, repaired): Explicit quantitative squared projection-error
bound for the convex uniform denoiser for every `y : E` and `0 < σ ≤ exp (-1)`. -/
theorem claim_convex_projection_repaired {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ S)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction)
    {r R σ : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ∩ (affineSpan ℝ S : Set E) ⊆ S)
    (hbound : S ⊆ Metric.closedBall (0 : E) R)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ Real.exp (-1))
    {y xStar : E} (hxStar : xStar ∈ VariationalAnalysis.nearestPts S y) :
    let s := Module.finrank ℝ (affineSpan ℝ S).direction
    let R_S := sSup ((fun z : E ↦ ‖z‖) '' S)
    let κ := Convex.intrinsicBallVolumeConst s r R
    ‖convexUniformDenoiser S s σ y - xStar‖ ^ 2 ≤
      64 * ((s : ℝ) * max 1 (R_S ^ 2) * max 1 (Metric.infDist y S) ^ s *
        (μHE[s] S).toReal / κ) * (σ ^ 2 * Real.log (1 / σ)) := by
  intro s R_S κ
  have hne : S.Nonempty := ⟨0, intrinsicInterior_subset h0⟩
  have hRS_sub : S ⊆ Metric.closedBall (0 : E) R_S := subset_closedBall_sSup_norm hcomp
  have hκ_pos : 0 < κ := Convex.intrinsicBallVolumeConst_pos s hr
  have hvol_div : 1 ≤ (μHE[s] S).toReal / κ :=
    one_le_hausdorff_div_kappa hcomp hconv h0 hr hball hbound
  set M : ℝ := max 1 (Metric.infDist y S)
  have hMs1 : 1 ≤ M ^ s := one_le_pow₀ (le_max_left _ _)
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hRmax1 : 1 ≤ max 1 (R_S ^ 2) := le_max_left _ _
  have hRsq_le : R_S ^ 2 ≤ max 1 (R_S ^ 2) := le_max_right _ _
  set L : ℝ := Real.log (1 / σ)
  have hL1 : 1 ≤ L := by
    have h1 : Real.exp 1 ≤ 1 / σ := (le_div_iff₀ hσ0).mpr <|
      (mul_le_mul_of_nonneg_left hσ1 (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; simp)
    exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) h1)
  have hσ2L_pos : 0 < σ ^ 2 * L := mul_pos (pow_pos hσ0 2) (lt_of_lt_of_le zero_lt_one hL1)
  set Q : ℝ := (s : ℝ) * max 1 (R_S ^ 2) * M ^ s * (μHE[s] S).toReal / κ
  have hQ_eq : Q = (s : ℝ) * max 1 (R_S ^ 2) * M ^ s * ((μHE[s] S).toReal / κ) := by
    dsimp only [Q]; ring
  have hs_le_Q : (s : ℝ) ≤ Q := by
    rw [hQ_eq]
    have h1 := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hRmax1 hMs1) hvol_div
    nlinarith [hs_real]
  have hterm2_le_Q : R_S ^ 2 * M ^ s * ((μHE[s] S).toReal / κ) ≤ Q := by
    rw [hQ_eq]
    have h1 : R_S ^ 2 * M ^ s * ((μHE[s] S).toReal / κ) ≤
        max 1 (R_S ^ 2) * M ^ s * ((μHE[s] S).toReal / κ) := by gcongr
    have h2 : 0 ≤ max 1 (R_S ^ 2) * M ^ s * ((μHE[s] S).toReal / κ) := by positivity
    nlinarith [hs_real]
  set A : ℝ := 8 * (1 + (s : ℝ))
  have hA_le : A ≤ 16 * (s : ℝ) := by dsimp only [A]; linarith
  by_cases hsmall : A * (σ ^ 2 * L) < 1
  · set δ : ℝ := Real.sqrt (A * (σ ^ 2 * L))
    have hA_pos : 0 < A := by dsimp only [A]; linarith
    have hδ2 : δ ^ 2 = A * (σ ^ 2 * L) := Real.sq_sqrt (mul_pos hA_pos hσ2L_pos).le
    have hstep2 := claim_convex_projection_step2_quarter hcomp hconv h0 hr hball hbound hRS_sub
      hσ0 ⟨Real.sqrt_pos.mpr (mul_pos hA_pos hσ2L_pos),
        (Real.sqrt_lt_sqrt (mul_pos hA_pos hσ2L_pos).le hsmall).trans_eq Real.sqrt_one⟩ hxStar
    dsimp only at hstep2
    set ε : ℝ := δ ^ 2 / (8 * M)
    have hexp_eq : Real.exp (-δ ^ 2 / (4 * σ ^ 2)) = σ ^ 2 * (σ ^ 2) ^ s := by
      have harg : -δ ^ 2 / (4 * σ ^ 2) = ((2 + 2 * s : ℕ) : ℝ) * Real.log σ := by
        rw [hδ2, show L = -Real.log σ by dsimp only [L]; rw [one_div, Real.log_inv]]
        push_cast; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ0.ne'
        dsimp only [A]; field_simp [hσ2]; ring
      rw [harg, Real.exp_nat_mul, Real.exp_log hσ0, pow_add, pow_mul]
    have hεs_eq : ε ^ s = (1 + (s : ℝ)) ^ s * L ^ s * (σ ^ 2) ^ s / M ^ s := by
      rw [show ε = (1 + (s : ℝ)) * L * σ ^ 2 / M by dsimp only [ε]; rw [hδ2]; dsimp only [A]; ring,
        div_pow, mul_pow, mul_pow]
    have hden_ge : 1 ≤ (1 + (s : ℝ)) ^ s * L ^ s :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hL1)
    have hsecond : (2 * R_S) ^ 2 * ((μHE[s] S).toReal / (κ * ε ^ s)) *
        Real.exp (-δ ^ 2 / (4 * σ ^ 2)) ≤ 4 * Q * (σ ^ 2 * L) := by
      rw [hexp_eq, hεs_eq]
      have hden_pos : 0 < (1 + (s : ℝ)) ^ s * L ^ s := lt_of_lt_of_le zero_lt_one hden_ge
      have hMpos : 0 < M ^ s := lt_of_lt_of_le zero_lt_one hMs1
      have hσ2s : 0 < (σ ^ 2) ^ s := pow_pos (pow_pos hσ0 2) s
      rw [show (2 * R_S) ^ 2 *
            ((μHE[s] S).toReal / (κ * ((1 + (s : ℝ)) ^ s * L ^ s * (σ ^ 2) ^ s / M ^ s))) *
            (σ ^ 2 * (σ ^ 2) ^ s) =
          (4 * (R_S ^ 2 * M ^ s * ((μHE[s] S).toReal / κ))) *
            (σ ^ 2 / ((1 + (s : ℝ)) ^ s * L ^ s)) by
        field_simp [hκ_pos.ne', hden_pos.ne', hσ2s.ne', hMpos.ne']; ring]
      have hfrac : σ ^ 2 / ((1 + (s : ℝ)) ^ s * L ^ s) ≤ σ ^ 2 * L :=
        ((div_le_div_of_nonneg_left (sq_nonneg σ) zero_lt_one hden_ge).trans_eq (div_one _)).trans
          (le_mul_of_one_le_right (sq_nonneg σ) hL1)
      calc 4 * (R_S ^ 2 * M ^ s * ((μHE[s] S).toReal / κ)) *
              (σ ^ 2 / ((1 + (s : ℝ)) ^ s * L ^ s))
          ≤ 4 * (R_S ^ 2 * M ^ s * ((μHE[s] S).toReal / κ)) * (σ ^ 2 * L) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ ≤ 4 * Q * (σ ^ 2 * L) := by gcongr
    have hfirst : δ ^ 2 ≤ 16 * Q * (σ ^ 2 * L) := by
      rw [hδ2]; calc A * (σ ^ 2 * L) ≤ 16 * (s : ℝ) * (σ ^ 2 * L) := by gcongr
        _ ≤ 16 * Q * (σ ^ 2 * L) := by gcongr
    calc ‖convexUniformDenoiser S s σ y - xStar‖ ^ 2
        ≤ δ ^ 2 + (2 * R_S) ^ 2 * ((μHE[s] S).toReal / (κ * ε ^ s)) *
            Real.exp (-δ ^ 2 / (4 * σ ^ 2)) := hstep2
      _ ≤ 16 * Q * (σ ^ 2 * L) + 4 * Q * (σ ^ 2 * L) := add_le_add hfirst hsecond
      _ ≤ 64 * Q * (σ ^ 2 * L) := by nlinarith [hs_le_Q, hs_real, hσ2L_pos]
  · push Not at hsmall
    have hdiff := norm_sub_le_two_mul_of_mem_closedBall hRS_sub
      (convexUniformDenoiser_mem hcomp hconv hne σ y) hxStar.1
    have hsq : ‖convexUniformDenoiser S s σ y - xStar‖ ^ 2 ≤ 4 * R_S ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hdiff 2, show (2 * R_S) ^ 2 = 4 * R_S ^ 2 by ring]
    have h1_le : 1 ≤ 16 * (s : ℝ) * (σ ^ 2 * L) :=
      hsmall.trans (mul_le_mul_of_nonneg_right hA_le hσ2L_pos.le)
    have hle : (s : ℝ) * R_S ^ 2 ≤ Q := by
      rw [hQ_eq]
      have h1 := one_le_mul_of_one_le_of_one_le hMs1 hvol_div
      calc (s : ℝ) * R_S ^ 2 ≤ (s : ℝ) * max 1 (R_S ^ 2) := by gcongr
        _ ≤ (s : ℝ) * max 1 (R_S ^ 2) * (M ^ s * ((μHE[s] S).toReal / κ)) :=
          le_mul_of_one_le_right (by positivity) h1
        _ = (s : ℝ) * max 1 (R_S ^ 2) * M ^ s * ((μHE[s] S).toReal / κ) := by ring
    calc ‖convexUniformDenoiser S s σ y - xStar‖ ^ 2
        ≤ 4 * R_S ^ 2 := hsq
      _ ≤ 4 * R_S ^ 2 * (16 * (s : ℝ) * (σ ^ 2 * L)) := le_mul_of_one_le_right (by positivity) h1_le
      _ = 64 * ((s : ℝ) * R_S ^ 2) * (σ ^ 2 * L) := by ring
      _ ≤ 64 * Q * (σ ^ 2 * L) := by gcongr

/-- Proposition (`prop:uniform-convex`, repaired): Unit-sphere operator norm bound between the
convex uniform denoiser `D_{σ_n}` and the metric projection `P_S`. -/
theorem prop_uniform_convex_repaired {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ S)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction)
    {r R : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : E) r ∩ (affineSpan ℝ S : Set E) ⊆ S)
    (hbound : S ⊆ Metric.closedBall (0 : E) R)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj S P_S)
    {σ : ℕ → ℝ} {n : ℕ} (hσ0 : 0 < σ n) (hσ1 : σ n ≤ Real.exp (-1)) :
    let s := Module.finrank ℝ (affineSpan ℝ S).direction
    let R_S := sSup ((fun z : E ↦ ‖z‖) '' S)
    let κ := Convex.intrinsicBallVolumeConst s r R
    unitSphereOpNorm (fun x ↦ convexUniformDenoiser S s (σ n) x - P_S x) ≤
      8 * Real.sqrt ((s : ℝ) * max 1 (R_S ^ 2) * (μHE[s] S).toReal / κ *
        (σ n ^ 2 * Real.log (1 / σ n))) := by
  intro s R_S κ
  refine unitSphereOpNorm_le_of_bound (by positivity) fun x hx ↦ ?_
  have hinf : Metric.infDist x S ≤ 1 :=
    (Metric.infDist_le_dist_of_mem (intrinsicInterior_subset h0)).trans_eq
      ((dist_zero_right x).trans hx)
  have hsq := claim_convex_projection_repaired hcomp hconv h0 hs hr hball hbound hσ0 hσ1 (hP x)
  dsimp only at hsq
  rw [max_eq_left hinf, one_pow, mul_one] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), mul_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64),
    show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at hsqrt
  simpa [mul_assoc] using hsqrt

/-- As `σ n → 0⁺`, the unit-sphere operator norm `‖D_{σ_n} - P_S‖_op` converges to `0`. -/
theorem tendsto_unitSphereOpNorm_convexUniformDenoiser {S : Set E} (hcomp : IsCompact S)
    (hconv : Convex ℝ S) (h0 : (0 : E) ∈ intrinsicInterior ℝ S)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj S P_S)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hσ_tendsto : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun n ↦ unitSphereOpNorm (fun x ↦
      convexUniformDenoiser S (Module.finrank ℝ (affineSpan ℝ S).direction) (σ n) x - P_S x))
      atTop (𝓝 0) := by
  set s := Module.finrank ℝ (affineSpan ℝ S).direction
  set r := Convex.affineInradius S 0
  set R := Convex.affineOutradius S 0
  have hr : 0 < r := Convex.affineInradius_pos hcomp.isBounded hs h0
  set R_S := sSup ((fun z : E ↦ ‖z‖) '' S)
  set κ := Convex.intrinsicBallVolumeConst s r R
  set C : ℝ := (s : ℝ) * max 1 (R_S ^ 2) * (μHE[s] S).toReal / κ
  have hC_nonneg : 0 ≤ C := by
    have hκ_pos : 0 < κ := Convex.intrinsicBallVolumeConst_pos s hr
    positivity
  have hupper : Tendsto (fun n ↦ 8 * Real.sqrt (C * σ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ C * σ n) atTop (𝓝 0) := by simpa using hσ_tendsto.const_mul C
    have h2 : Tendsto (fun n ↦ Real.sqrt (C * σ n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1
    simpa using h2.const_mul 8
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ unitSphereOpNorm_nonneg _) ?_ hupper
  refine (hσ_tendsto.eventually (Iio_mem_nhds (Real.exp_pos (-1)))).mono fun n hn ↦ ?_
  have hprop := prop_uniform_convex_repaired hcomp hconv h0 hs hr
    (Convex.ball_affineInradius_inter_affineSpan_subset hr)
    (Convex.subset_closedBall_affineOutradius (x₀ := (0 : E)) hcomp.isBounded)
    hP (hσ_pos n) hn.le
  have hlog : σ n ^ 2 * Real.log (1 / σ n) ≤ σ n := by
    have h1 := (Real.log_le_sub_one_of_pos (one_div_pos.mpr (hσ_pos n))).trans
      (sub_le_self _ zero_le_one)
    calc σ n ^ 2 * Real.log (1 / σ n) ≤ σ n ^ 2 * (1 / σ n) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = σ n := by field_simp [(hσ_pos n).ne']
  exact hprop.trans <| mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog hC_nonneg)) (by norm_num)

end TruncatedGaussianAndBounds

section ConvexConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private theorem iter_error_recurrence {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hne : S.Nonempty) {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj S P_S)
    {A : E →L[ℝ] F} {μ δ : ℝ} {y : F} {xHat x₀ : E} (hxHat : xHat ∈ S) (hy : y = A xHat)
    (hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ) (σ : ℕ → ℝ) :
    let s := Module.finrank ℝ (affineSpan ℝ S).direction
    let x := gpgdVPIterates (fun k ↦ convexUniformDenoiser S s (σ k)) A μ y x₀
    ∀ n : ℕ, ‖x n - xHat‖ ≤
      δ ^ n * ‖x₀ - xHat‖ +
        ∑ l ∈ Finset.range n,
          δ ^ (n - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ := by
  intro s x n
  have hlip := hP.isRestrictedLipschitz_one_of_convex hconv
  have hδ0 : 0 ≤ δ := hRIC.nonneg
  induction n with
  | zero => simp [x]
  | succ k ih =>
    set Dk : E := convexUniformDenoiser S s (σ k) (x k)
    have hstep1 : ‖x (k + 1) - xHat‖ ≤ δ * ‖Dk - xHat‖ := by
      have hrec := gpgdVPIterates_succ_sub_op (fun m ↦ convexUniformDenoiser S s (σ m)) A μ hy x₀ k
      have hneg : (ContinuousLinearMap.id ℝ E - gpgdOperator A μ) (Dk - xHat) =
          -((gpgdOperator A μ - ContinuousLinearMap.id ℝ E) (Dk - xHat)) := by simp
      rw [show x (k + 1) - xHat = (ContinuousLinearMap.id ℝ E - gpgdOperator A μ) (Dk - xHat) from
        hrec, hneg, norm_neg]
      exact hRIC.bound (convexUniformDenoiser_mem hcomp hconv hne (σ k) (x k)) hxHat
    have hstep2 : ‖Dk - xHat‖ ≤ ‖x k - xHat‖ + ‖Dk - P_S (x k)‖ := by
      have hproj : ‖P_S (x k) - xHat‖ ≤ ‖x k - xHat‖ := by
        simpa [dist_eq_norm] using hlip.dist_le (x k) hxHat
      calc ‖Dk - xHat‖ = ‖(P_S (x k) - xHat) + (Dk - P_S (x k))‖ := by abel_nf
        _ ≤ ‖P_S (x k) - xHat‖ + ‖Dk - P_S (x k)‖ := norm_add_le _ _
        _ ≤ ‖x k - xHat‖ + ‖Dk - P_S (x k)‖ := add_le_add_left hproj _
    have hsum : δ * (∑ l ∈ Finset.range k,
          δ ^ (k - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖) +
          δ * ‖Dk - P_S (x k)‖ =
        ∑ l ∈ Finset.range (k + 1),
          δ ^ (k + 1 - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_comm (le_of_lt (Finset.mem_range.mp hl))]
      · simp [Dk]
    calc ‖x (k + 1) - xHat‖
        ≤ δ * ‖Dk - xHat‖ := hstep1
      _ ≤ δ * ‖x k - xHat‖ + δ * ‖Dk - P_S (x k)‖ := by
          linarith [mul_le_mul_of_nonneg_left hstep2 hδ0]
      _ ≤ δ * (δ ^ k * ‖x₀ - xHat‖ + ∑ l ∈ Finset.range k,
            δ ^ (k - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖) +
          δ * ‖Dk - P_S (x k)‖ := by gcongr
      _ = δ ^ (k + 1) * ‖x₀ - xHat‖ +
          (δ * (∑ l ∈ Finset.range k,
            δ ^ (k - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖) +
            δ * ‖Dk - P_S (x k)‖) := by rw [pow_succ']; ring
      _ = δ ^ (k + 1) * ‖x₀ - xHat‖ + ∑ l ∈ Finset.range (k + 1),
            δ ^ (k + 1 - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ := by rw [hsum]

private theorem geom_sum_le_inv_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, a ^ k ≤ (1 - a)⁻¹ := by
  have hpos : 0 < 1 - a := sub_pos.mpr ha1
  rw [geom_sum_eq ha1.ne, div_eq_mul_inv,
    show (a ^ n - 1) * (a - 1)⁻¹ = (1 - a ^ n) * (1 - a)⁻¹ by
      have hne : a - 1 ≠ 0 := by linarith
      field_simp [hpos.ne', hne]; ring]
  exact (mul_le_mul_of_nonneg_right (by linarith [pow_nonneg ha0 n])
    (inv_nonneg.mpr hpos.le)).trans_eq (one_mul _)

private theorem sum_pow_sub_le_inv_one_sub {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (m : ℕ) :
    ∑ l ∈ Finset.range m, a ^ (m - l) ≤ (1 - a)⁻¹ := by
  have hinj : ∑ l ∈ Finset.range m, a ^ (m - l) =
      ∑ l ∈ Finset.range m, a * a ^ (m - 1 - l) :=
    Finset.sum_congr rfl fun l hl ↦ by
      have hlm : l < m := Finset.mem_range.mp hl
      rw [← pow_succ', show m - 1 - l + 1 = m - l by omega]
  rw [hinj, ← Finset.mul_sum, Finset.sum_range_reflect (fun k ↦ a ^ k) m]
  exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ pow_nonneg ha0 _) ha1.le).trans
    (geom_sum_le_inv_one_sub ha0 ha1 m)

private theorem convex_iterates_infDist_bound {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hne : S.Nonempty) {A : E →L[ℝ] F} {μ δ : ℝ} {y : F} {xHat x₀ : E} (hxHat : xHat ∈ S)
    (hy : y = A xHat) (hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ)
    (hδ : δ < 1) (σ : ℕ → ℝ) (n : ℕ) :
    let s := Module.finrank ℝ (affineSpan ℝ S).direction
    let R_S := sSup ((fun z : E ↦ ‖z‖) '' S)
    Metric.infDist
      (gpgdVPIterates (fun k ↦ convexUniformDenoiser S s (σ k)) A μ y x₀ n) S ≤
      max ‖x₀ - xHat‖ (2 * R_S) := by
  intro s R_S
  set x := gpgdVPIterates (fun k ↦ convexUniformDenoiser S s (σ k)) A μ y x₀
  refine (by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hxHat :
    Metric.infDist (x n) S ≤ ‖x n - xHat‖).trans ?_
  cases n with
  | zero => simp [x]
  | succ k =>
    set Dk : E := convexUniformDenoiser S s (σ k) (x k)
    have hDk_mem : Dk ∈ S := convexUniformDenoiser_mem hcomp hconv hne (σ k) (x k)
    have hstep : ‖x (k + 1) - xHat‖ ≤ δ * ‖Dk - xHat‖ := by
      have hrec := gpgdVPIterates_succ_sub_op (fun m ↦ convexUniformDenoiser S s (σ m)) A μ hy x₀ k
      have hneg : (ContinuousLinearMap.id ℝ E - gpgdOperator A μ) (Dk - xHat) =
          -((gpgdOperator A μ - ContinuousLinearMap.id ℝ E) (Dk - xHat)) := by simp
      rw [show x (k + 1) - xHat = (ContinuousLinearMap.id ℝ E - gpgdOperator A μ) (Dk - xHat) from
        hrec, hneg, norm_neg]
      exact hRIC.bound hDk_mem hxHat
    have hdiam := norm_sub_le_two_mul_of_mem_closedBall (subset_closedBall_sSup_norm hcomp)
      hDk_mem hxHat
    exact (hstep.trans ((mul_le_mul hδ.le hdiam (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))).trans (le_max_right _ _)

private theorem convex_denoiser_err_bound {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ S)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction)
    {P_S : E → E} (hP : VariationalAnalysis.IsMetricProj S P_S)
    {A : E →L[ℝ] F} {μ δ : ℝ} {y : F} {xHat x₀ : E} (hxHat : xHat ∈ S) (hy : y = A xHat)
    (hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ) (hδ : δ < 1)
    (σ : ℕ → ℝ) :
    let s := Module.finrank ℝ (affineSpan ℝ S).direction
    let x := gpgdVPIterates (fun k ↦ convexUniformDenoiser S s (σ k)) A μ y x₀
    ∃ K ≥ 0, ∀ l : ℕ, 0 < σ l → σ l ≤ Real.exp (-1) →
      ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ ≤
        K * (σ l * Real.sqrt (Real.log (1 / σ l))) := by
  intro s x
  have hne : S.Nonempty := ⟨0, intrinsicInterior_subset h0⟩
  set r := Convex.affineInradius S 0
  set R := Convex.affineOutradius S 0
  have hr : 0 < r := Convex.affineInradius_pos hcomp.isBounded hs h0
  set R_S := sSup ((fun z : E ↦ ‖z‖) '' S)
  set κ := Convex.intrinsicBallVolumeConst s r R
  set M₀ : ℝ := max 1 (max ‖x₀ - xHat‖ (2 * R_S))
  set K : ℝ := 8 * Real.sqrt ((s : ℝ) * max 1 (R_S ^ 2) * M₀ ^ s * (μHE[s] S).toReal / κ)
  refine ⟨K, by positivity, fun l hσ0 hσ1 ↦ ?_⟩
  have hinf := convex_iterates_infDist_bound (x₀ := x₀) hcomp hconv hne hxHat hy hRIC hδ σ l
  dsimp only at hinf
  have hMle : max 1 (Metric.infDist (x l) S) ≤ M₀ :=
    max_le (le_max_left _ _) (hinf.trans (le_max_right _ _))
  have hsq := claim_convex_projection_repaired hcomp hconv h0 hs hr
    (Convex.ball_affineInradius_inter_affineSpan_subset hr)
    (Convex.subset_closedBall_affineOutradius (x₀ := (0 : E)) hcomp.isBounded)
    hσ0 hσ1 (hP (x l))
  dsimp only at hsq
  have hLnonneg : 0 ≤ Real.log (1 / σ l) :=
    Real.log_nonneg ((one_le_div hσ0).mpr (hσ1.trans (Real.exp_le_one_iff.mpr (by norm_num))))
  have hκ_pos : 0 < κ := Convex.intrinsicBallVolumeConst_pos s hr
  have hM₀_nonneg : (0 : ℝ) ≤ M₀ := le_trans zero_le_one (le_max_left _ _)
  have hCnonneg : 0 ≤ (s : ℝ) * max 1 (R_S ^ 2) * M₀ ^ s * (μHE[s] S).toReal / κ := by positivity
  have hsq' : ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ ^ 2 ≤
      64 * ((s : ℝ) * max 1 (R_S ^ 2) * M₀ ^ s * (μHE[s] S).toReal / κ) *
        (σ l ^ 2 * Real.log (1 / σ l)) := by
    refine hsq.trans ?_
    have hM1 : 0 ≤ max 1 (Metric.infDist (x l) S) := le_trans zero_le_one (le_max_left _ _)
    have hpow := pow_le_pow_left₀ hM1 hMle s
    have hσL : 0 ≤ σ l ^ 2 * Real.log (1 / σ l) := mul_nonneg (sq_nonneg _) hLnonneg
    gcongr
  have hsqrt := Real.sqrt_le_sqrt hsq'
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64),
    show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσ0.le] at hsqrt
  exact hsqrt

/-- Corollary (`cor:convex-convergence`, repaired): Convergence rate of GPGD-VP with the uniform
convex prior denoiser under any vanishing positive noise schedule `σ n → 0`. -/
theorem convex_convergence_repaired {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ S)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction)
    {A : E →L[ℝ] F} {μ δ : ℝ} {y : F} {xHat x₀ : E} (hxHat : xHat ∈ S) (hy : y = A xHat)
    (hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ) (hδ : δ < 1)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hσ_tendsto : Tendsto σ atTop (𝓝 0)) :
    let s := Module.finrank ℝ (affineSpan ℝ S).direction
    let x := gpgdVPIterates (fun k ↦ convexUniformDenoiser S s (σ k)) A μ y x₀
    ∃ C ≥ 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ‖x n - xHat‖ ≤
        C * (δ ^ ((n : ℝ) / 2) +
          (Finset.Icc (n / 2) n).sup' (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2))
            (fun l ↦ σ l * Real.sqrt (Real.log (1 / σ l)))) := by
  intro s x
  have hne : S.Nonempty := ⟨0, intrinsicInterior_subset h0⟩
  obtain ⟨P_S, hP⟩ := VariationalAnalysis.exists_isMetricProj_of_isClosed_convex
    hne hcomp.isClosed hconv
  obtain ⟨K, hK_nonneg, hK⟩ :=
    convex_denoiser_err_bound (x₀ := x₀) hcomp hconv h0 hs hP hxHat hy hRIC hδ σ
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((hσ_tendsto.eventually (Iio_mem_nhds (Real.exp_pos (-1)))).mono fun _ h ↦ h.le)
  set R_S := sSup ((fun z : E ↦ ‖z‖) '' S)
  have hRS_sub : S ⊆ Metric.closedBall (0 : E) R_S := subset_closedBall_sSup_norm hcomp
  have hu_bdd : ∀ l, ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ ≤ 2 * R_S := fun l ↦
    norm_sub_le_two_mul_of_mem_closedBall hRS_sub
      (convexUniformDenoiser_mem hcomp hconv hne (σ l) (x l)) (hP.apply_mem (x l))
  have hRS_nonneg : 0 ≤ R_S := by
    have h : ‖(0 : E)‖ ≤ R_S := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRS_sub (intrinsicInterior_subset h0)
    simpa using h
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ
  set C : ℝ := max (‖x₀ - xHat‖ + 2 * R_S * (1 - δ)⁻¹) (K * (1 - δ)⁻¹)
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_right _ _)
  refine ⟨C, hC0, max 1 (2 * N₁), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have h2N : 2 * N₁ ≤ n := le_trans (le_max_right _ _) hn
  set supTerm : ℝ := (Finset.Icc (n / 2) n).sup' (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2))
    (fun l ↦ σ l * Real.sqrt (Real.log (1 / σ l)))
  have hsup_nonneg : 0 ≤ supTerm := le_trans (mul_nonneg (hσ_pos n).le (Real.sqrt_nonneg _))
    (Finset.le_sup' (fun l ↦ σ l * Real.sqrt (Real.log (1 / σ l)))
      (Finset.mem_Icc.mpr ⟨Nat.div_le_self n 2, le_rfl⟩))
  by_cases hδ0 : δ = 0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hrec := iter_error_recurrence (x₀ := x₀) hcomp hconv hne hP hxHat hy hRIC σ (k + 1)
    have hsum0 : ∑ l ∈ Finset.range (k + 1),
        δ ^ (k + 1 - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hpos : k + 1 - l ≠ 0 := by have := Finset.mem_range.mp hl; omega
        simp [hδ0, zero_pow hpos]
    rw [hsum0, hδ0, zero_pow (Nat.succ_ne_zero k), zero_mul, add_zero] at hrec
    rw [le_antisymm hrec (norm_nonneg _), hδ0]
    exact mul_nonneg hC0 (add_nonneg (Real.rpow_nonneg le_rfl _) hsup_nonneg)
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hRIC.nonneg (Ne.symm hδ0)
    have hrec := iter_error_recurrence (x₀ := x₀) hcomp hconv hne hP hxHat hy hRIC σ n
    set m := n / 2
    have hsplit_range : Finset.range n = Finset.range m ∪ Finset.Ico m n := by
      ext l; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) :=
      Finset.disjoint_left.mpr fun l h1 h2 ↦
        by have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    rw [hsplit_range, Finset.sum_union hdisj] at hrec
    have hpow_le : δ ^ n ≤ δ ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ.le (by linarith)
    have hhalf_exp : δ ^ (n - m) ≤ δ ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast]
      have hnm : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - m))
      exact Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ.le (by linarith)
    have hfirst_sum : ∑ l ∈ Finset.range m,
        δ ^ (n - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ ≤
        (2 * R_S * (1 - δ)⁻¹) * δ ^ ((n : ℝ) / 2) := by
      have h1 : ∑ l ∈ Finset.range m,
          δ ^ (n - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ ≤
          ∑ l ∈ Finset.range m, δ ^ (n - m) * δ ^ (m - l) * (2 * R_S) :=
        Finset.sum_le_sum fun l hl ↦ by
          have hlm : l < m := Finset.mem_range.mp hl
          rw [show n - l = (n - m) + (m - l) by omega, pow_add]
          exact mul_le_mul_of_nonneg_left (hu_bdd l) (by positivity)
      calc ∑ l ∈ Finset.range m,
              δ ^ (n - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖
          ≤ ∑ l ∈ Finset.range m, δ ^ (n - m) * δ ^ (m - l) * (2 * R_S) := h1
        _ = (2 * R_S) * δ ^ (n - m) * ∑ l ∈ Finset.range m, δ ^ (m - l) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (2 * R_S) * δ ^ ((n : ℝ) / 2) * (1 - δ)⁻¹ := by
            have := sum_pow_sub_le_inv_one_sub hδ_pos.le hδ m; gcongr
        _ = (2 * R_S * (1 - δ)⁻¹) * δ ^ ((n : ℝ) / 2) := by ring
    have hsecond_sum : ∑ l ∈ Finset.Ico m n,
        δ ^ (n - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ ≤
        (K * (1 - δ)⁻¹) * supTerm := by
      have h1 : ∑ l ∈ Finset.Ico m n,
          δ ^ (n - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ ≤
          ∑ l ∈ Finset.Ico m n, δ ^ (n - l) * (K * supTerm) :=
        Finset.sum_le_sum fun l hl ↦ by
          obtain ⟨hlm, hln⟩ := Finset.mem_Ico.mp hl
          have hKl := hK l (hσ_pos l) (hN₁ l (by omega))
          have hle_sup : σ l * Real.sqrt (Real.log (1 / σ l)) ≤ supTerm :=
            Finset.le_sup' (fun j ↦ σ j * Real.sqrt (Real.log (1 / σ j)))
              (Finset.mem_Icc.mpr ⟨hlm, hln.le⟩)
          exact mul_le_mul_of_nonneg_left
            (hKl.trans (mul_le_mul_of_nonneg_left hle_sup hK_nonneg)) (pow_nonneg hδ_pos.le _)
      have h2 : ∑ l ∈ Finset.Ico m n, δ ^ (n - l) ≤ (1 - δ)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (fun l hl ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hl).2)
          fun _ _ _ ↦ pow_nonneg hδ_pos.le _).trans (sum_pow_sub_le_inv_one_sub hδ_pos.le hδ n)
      calc ∑ l ∈ Finset.Ico m n,
              δ ^ (n - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖
          ≤ (∑ l ∈ Finset.Ico m n, δ ^ (n - l)) * (K * supTerm) :=
            h1.trans_eq (Finset.sum_mul _ _ _).symm
        _ ≤ (1 - δ)⁻¹ * (K * supTerm) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg hK_nonneg hsup_nonneg)
        _ = (K * (1 - δ)⁻¹) * supTerm := by ring
    have hinit : δ ^ n * ‖x₀ - xHat‖ ≤ ‖x₀ - xHat‖ * δ ^ ((n : ℝ) / 2) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
    have hC1 : ‖x₀ - xHat‖ + 2 * R_S * (1 - δ)⁻¹ ≤ C := le_max_left _ _
    have hC2 : K * (1 - δ)⁻¹ ≤ C := le_max_right _ _
    calc ‖x n - xHat‖
        ≤ δ ^ n * ‖x₀ - xHat‖ +
            (∑ l ∈ Finset.range m,
              δ ^ (n - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖ +
            ∑ l ∈ Finset.Ico m n,
              δ ^ (n - l) * ‖convexUniformDenoiser S s (σ l) (x l) - P_S (x l)‖) := hrec
      _ ≤ ‖x₀ - xHat‖ * δ ^ ((n : ℝ) / 2) +
            ((2 * R_S * (1 - δ)⁻¹) * δ ^ ((n : ℝ) / 2) + (K * (1 - δ)⁻¹) * supTerm) := by gcongr
      _ = (‖x₀ - xHat‖ + 2 * R_S * (1 - δ)⁻¹) * δ ^ ((n : ℝ) / 2) +
            (K * (1 - δ)⁻¹) * supTerm := by ring
      _ ≤ C * δ ^ ((n : ℝ) / 2) + C * supTerm := by gcongr
      _ = C * (δ ^ ((n : ℝ) / 2) + supTerm) := by ring

private theorem nat_add_one_mul_pow_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ M ≥ 0, ∀ l : ℕ, ((l : ℝ) + 1) * a ^ l ≤ M := by
  set t : ℝ := a⁻¹ - 1
  have ht_pos : 0 < t := sub_pos.mpr ((one_lt_inv₀ ha0).mpr ha1)
  set c : ℝ := min 1 t
  have hc_pos : 0 < c := lt_min zero_lt_one ht_pos
  refine ⟨c⁻¹, inv_nonneg.mpr hc_pos.le, fun l ↦ ?_⟩
  have h1 : c * ((l : ℝ) + 1) ≤ (a ^ l)⁻¹ := by
    have h2 : c * ((l : ℝ) + 1) ≤ 1 + (l : ℝ) * t := by
      nlinarith [min_le_left 1 t, min_le_right 1 t, Nat.cast_nonneg (α := ℝ) l]
    have h3 : 1 + (l : ℝ) * t ≤ (1 + t) ^ l := one_add_mul_le_pow (by linarith) l
    rw [show 1 + t = a⁻¹ by dsimp only [t]; ring, inv_pow] at h3
    exact h2.trans h3
  have h4 : c * ((l : ℝ) + 1) * a ^ l ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (pow_nonneg ha0.le l)).trans_eq
      (inv_mul_cancel₀ (pow_ne_zero l ha0.ne'))
  calc ((l : ℝ) + 1) * a ^ l = c⁻¹ * (c * ((l : ℝ) + 1) * a ^ l) := by field_simp [hc_pos.ne']
    _ ≤ c⁻¹ := (mul_le_mul_of_nonneg_left h4 (inv_nonneg.mpr hc_pos.le)).trans_eq (mul_one _)

/-- Geometric noise schedule convergence rate (`sec-theory.tex:113-115`): when `σ_n = σ₀ q^n`
(`0 < q < 1`), for any `r ∈ (q, 1)`, GPGD-VP with the uniform convex prior denoiser converges
linearly at rate `max (√δ) r < 1`. -/
theorem convex_convergence_geometric {S : Set E} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ S)
    (hs : 1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction)
    {A : E →L[ℝ] F} {μ δ : ℝ} {y : F} {xHat x₀ : E} (hxHat : xHat ∈ S) (hy : y = A xHat)
    (hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ) (hδ : δ < 1)
    {σ₀ q r : ℝ} (hσ₀ : 0 < σ₀) (hq0 : 0 < q) (hq1 : q < 1) (hr : r ∈ Set.Ioo q 1) :
    let s := Module.finrank ℝ (affineSpan ℝ S).direction
    let x := gpgdVPIterates (fun k ↦ convexUniformDenoiser S s (infGeomSchedule σ₀ q k)) A μ y x₀
    max (Real.sqrt δ) r < 1 ∧
      ∃ C' ≥ 0, ∀ n : ℕ, ‖x n - xHat‖ ≤ C' * (max (Real.sqrt δ) r) ^ n := by
  intro s x
  set γ : ℝ := max (Real.sqrt δ) r
  have hγ_lt : γ < 1 :=
    max_lt ((Real.sqrt_lt_sqrt hRIC.nonneg hδ).trans_eq Real.sqrt_one) hr.2
  refine ⟨hγ_lt, ?_⟩
  have hne : S.Nonempty := ⟨0, intrinsicInterior_subset h0⟩
  obtain ⟨P_S, hP⟩ := VariationalAnalysis.exists_isMetricProj_of_isClosed_convex
    hne hcomp.isClosed hconv
  obtain ⟨K, hK_nonneg, hK⟩ := convex_denoiser_err_bound (x₀ := x₀) hcomp hconv h0 hs hP hxHat hy
    hRIC hδ (infGeomSchedule σ₀ q)
  have hσ_pos : ∀ k, 0 < infGeomSchedule σ₀ q k := fun k ↦ by
    rw [infGeomSchedule_apply]; exact mul_pos hσ₀ (pow_pos hq0 k)
  have hσ_tendsto : Tendsto (infGeomSchedule σ₀ q) atTop (𝓝 0) := by
    simpa [infGeomSchedule_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul σ₀
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((hσ_tendsto.eventually (Iio_mem_nhds (Real.exp_pos (-1)))).mono fun _ h ↦ h.le)
  set r₁ : ℝ := (q + r) / 2
  have hr₁_gt_q : q < r₁ := by dsimp only [r₁]; linarith [hr.1]
  have hr₁_lt_r : r₁ < r := by dsimp only [r₁]; linarith [hr.1]
  have hr₁_pos : 0 < r₁ := lt_trans hq0 hr₁_gt_q
  have hr₁_lt_γ : r₁ < γ := lt_of_lt_of_le hr₁_lt_r (le_max_right _ _)
  have hγ_pos : 0 < γ := lt_trans hr₁_pos hr₁_lt_γ
  have hδ_le_γ : δ ≤ γ :=
    ((Real.sqrt_sq hRIC.nonneg).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [hRIC.nonneg, hδ]))).trans (le_max_left _ _)
  obtain ⟨M₁, hM₁_nonneg, hM₁⟩ := nat_add_one_mul_pow_le (div_pos hq0 hr₁_pos)
    ((div_lt_one hr₁_pos).mpr hr₁_gt_q)
  set A₀ : ℝ := max (Real.log (1 / σ₀)) 0
  set B₀ : ℝ := Real.log (1 / q)
  have hB₀_nonneg : 0 ≤ B₀ := Real.log_nonneg ((one_le_div hq0).mpr hq1.le)
  have hA₀_nonneg : 0 ≤ A₀ := le_max_right _ _
  set R_S := sSup ((fun z : E ↦ ‖z‖) '' S)
  have hRS_sub : S ⊆ Metric.closedBall (0 : E) R_S := subset_closedBall_sSup_norm hcomp
  have hRS_nonneg : 0 ≤ R_S := by
    have h : ‖(0 : E)‖ ≤ R_S := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hRS_sub (intrinsicInterior_subset h0)
    simpa using h
  set K₁ : ℝ := max (K * σ₀ * (1 + A₀ + B₀) * M₁) (2 * R_S / r₁ ^ N₁)
  have hK₁_nonneg : 0 ≤ K₁ :=
    le_trans (div_nonneg (by linarith) (pow_nonneg hr₁_pos.le N₁)) (le_max_right _ _)
  have hu_le : ∀ l : ℕ,
      ‖convexUniformDenoiser S s (infGeomSchedule σ₀ q l) (x l) - P_S (x l)‖ ≤ K₁ * r₁ ^ l := by
    intro l
    by_cases hl : N₁ ≤ l
    · have hlog_le : Real.log (1 / infGeomSchedule σ₀ q l) ≤ (A₀ + B₀) * ((l : ℝ) + 1) := by
        rw [infGeomSchedule_apply, one_div, mul_inv, Real.log_mul (inv_ne_zero hσ₀.ne')
          (inv_ne_zero (pow_ne_zero l hq0.ne')), ← one_div, ← inv_pow, Real.log_pow, ← one_div]
        nlinarith [le_max_left (Real.log (1 / σ₀)) 0, hA₀_nonneg, hB₀_nonneg,
          Nat.cast_nonneg (α := ℝ) l]
      have hsqrt_le : Real.sqrt (Real.log (1 / infGeomSchedule σ₀ q l)) ≤
          (1 + A₀ + B₀) * ((l : ℝ) + 1) := by
        have hl1 : (1 : ℝ) ≤ (l : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
        have h3 : (A₀ + B₀) * ((l : ℝ) + 1) ≤ (1 + A₀ + B₀) * ((l : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h2 : 1 ≤ (1 + A₀ + B₀) * ((l : ℝ) + 1) := by nlinarith [hA₀_nonneg, hB₀_nonneg]
        exact (Real.sqrt_le_sqrt (hlog_le.trans (by nlinarith))).trans_eq
          (Real.sqrt_sq (by positivity))
      have hql : ((l : ℝ) + 1) * q ^ l ≤ M₁ * r₁ ^ l := by
        have h := hM₁ l; rw [div_pow] at h
        have hr1l : 0 < r₁ ^ l := pow_pos hr₁_pos l
        calc ((l : ℝ) + 1) * q ^ l = (((l : ℝ) + 1) * (q ^ l / r₁ ^ l)) * r₁ ^ l := by
              field_simp [hr1l.ne']
          _ ≤ M₁ * r₁ ^ l := mul_le_mul_of_nonneg_right h hr1l.le
      calc ‖convexUniformDenoiser S s (infGeomSchedule σ₀ q l) (x l) - P_S (x l)‖
          ≤ K * (infGeomSchedule σ₀ q l * Real.sqrt (Real.log (1 / infGeomSchedule σ₀ q l))) :=
            hK l (hσ_pos l) (hN₁ l hl)
        _ ≤ K * (infGeomSchedule σ₀ q l * ((1 + A₀ + B₀) * ((l : ℝ) + 1))) := by
            have hσl : 0 ≤ infGeomSchedule σ₀ q l := (hσ_pos l).le; gcongr
        _ = K * σ₀ * (1 + A₀ + B₀) * (((l : ℝ) + 1) * q ^ l) := by
            rw [infGeomSchedule_apply]; ring
        _ ≤ K * σ₀ * (1 + A₀ + B₀) * (M₁ * r₁ ^ l) := by gcongr
        _ ≤ K₁ * r₁ ^ l := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr₁_pos.le l)
    · push Not at hl
      have hdiam := norm_sub_le_two_mul_of_mem_closedBall hRS_sub
        (convexUniformDenoiser_mem hcomp hconv hne (infGeomSchedule σ₀ q l) (x l))
        (hP.apply_mem (x l))
      have hpow : r₁ ^ N₁ ≤ r₁ ^ l :=
        pow_le_pow_of_le_one hr₁_pos.le (lt_trans hr₁_lt_γ hγ_lt).le hl.le
      have hrN_pos : 0 < r₁ ^ N₁ := pow_pos hr₁_pos N₁
      have h3 : 2 * R_S ≤ (2 * R_S / r₁ ^ N₁) * r₁ ^ l := by
        calc 2 * R_S = (2 * R_S / r₁ ^ N₁) * r₁ ^ N₁ := by field_simp [hrN_pos.ne']
          _ ≤ (2 * R_S / r₁ ^ N₁) * r₁ ^ l := by gcongr
      exact (hdiam.trans h3).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr₁_pos.le l))
  set θ : ℝ := r₁ / γ
  have hθ0 : 0 ≤ θ := div_nonneg hr₁_pos.le hγ_pos.le
  have hθ1 : θ < 1 := (div_lt_one hγ_pos).mpr hr₁_lt_γ
  set C' : ℝ := ‖x₀ - xHat‖ + K₁ * (1 - θ)⁻¹
  refine ⟨C', by have : 0 < 1 - θ := sub_pos.mpr hθ1; positivity, fun n ↦ ?_⟩
  have hrec := iter_error_recurrence (x₀ := x₀) hcomp hconv hne hP hxHat hy hRIC
    (infGeomSchedule σ₀ q) n
  have hsum_le : ∑ l ∈ Finset.range n,
      δ ^ (n - l) * ‖convexUniformDenoiser S s (infGeomSchedule σ₀ q l) (x l) - P_S (x l)‖ ≤
      K₁ * (1 - θ)⁻¹ * γ ^ n := by
    have h1 : ∑ l ∈ Finset.range n,
        δ ^ (n - l) * ‖convexUniformDenoiser S s (infGeomSchedule σ₀ q l) (x l) - P_S (x l)‖ ≤
        ∑ l ∈ Finset.range n, K₁ * θ ^ l * γ ^ n := Finset.sum_le_sum fun l hl ↦ by
      have hln : l ≤ n := le_of_lt (Finset.mem_range.mp hl)
      have hrew : γ ^ (n - l) * r₁ ^ l = θ ^ l * γ ^ n := by
        calc γ ^ (n - l) * r₁ ^ l = γ ^ (n - l) * (θ * γ) ^ l := by
              rw [div_mul_cancel₀ r₁ hγ_pos.ne']
          _ = θ ^ l * (γ ^ (n - l) * γ ^ l) := by rw [mul_pow]; ring
          _ = θ ^ l * γ ^ n := by rw [← pow_add, Nat.sub_add_cancel hln]
      have hδpow := pow_le_pow_left₀ hRIC.nonneg hδ_le_γ (n - l)
      calc δ ^ (n - l) * ‖convexUniformDenoiser S s (infGeomSchedule σ₀ q l) (x l) - P_S (x l)‖
          ≤ δ ^ (n - l) * (K₁ * r₁ ^ l) :=
            mul_le_mul_of_nonneg_left (hu_le l) (pow_nonneg hRIC.nonneg _)
        _ = K₁ * (δ ^ (n - l) * r₁ ^ l) := by ring
        _ ≤ K₁ * (γ ^ (n - l) * r₁ ^ l) := by gcongr
        _ = K₁ * θ ^ l * γ ^ n := by rw [hrew]; ring
    calc ∑ l ∈ Finset.range n,
            δ ^ (n - l) * ‖convexUniformDenoiser S s (infGeomSchedule σ₀ q l) (x l) - P_S (x l)‖
        ≤ K₁ * (∑ l ∈ Finset.range n, θ ^ l) * γ ^ n := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact h1
      _ ≤ K₁ * (1 - θ)⁻¹ * γ ^ n := by
          have := geom_sum_le_inv_one_sub hθ0 hθ1 n; gcongr
  have hinit : δ ^ n * ‖x₀ - xHat‖ ≤ ‖x₀ - xHat‖ * γ ^ n := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRIC.nonneg hδ_le_γ n) (norm_nonneg _)
  calc ‖x n - xHat‖
      ≤ δ ^ n * ‖x₀ - xHat‖ + ∑ l ∈ Finset.range n,
          δ ^ (n - l) * ‖convexUniformDenoiser S s (infGeomSchedule σ₀ q l) (x l) - P_S (x l)‖ :=
        hrec
    _ ≤ ‖x₀ - xHat‖ * γ ^ n + K₁ * (1 - θ)⁻¹ * γ ^ n := add_le_add hinit hsum_le
    _ = C' * γ ^ n := by dsimp only [C']; ring

end ConvexConvergence

end Papers.arxiv_2509_20511
