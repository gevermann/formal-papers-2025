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
public import Papers.arxiv_2509_20511.GeneralConvergence
public import Papers.arxiv_2509_20511.ConvexUniform
public import PaperLib.Optimization.VariationalAnalysis.RestrictedLipschitz
public import PaperLib.Geometry.Convex.IntrinsicBallVolume
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Convex-Case Errata Counterexamples for arXiv:2509.20511

Genuine-carrier counterexamples refuting the literal compiled statements of:
- `claim:convex-projection` and `prop:uniform-convex` (`erratum_claim_convex_projection_sigma_one`,
  `erratum_prop_uniform_convex`, `erratum_claim_convex_projection_small_radius`),
- `lem:technical-volume-est` (`erratum_technical_volume_est`), and
- `cor:convex-convergence` (`erratum_convex_convergence`),
in `arXiv:2509.20511v1`. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20511

open Convexity MeasureTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## Shared 1D Euclidean, Interval, and Integration Helpers -/

section OneDimHelpers

private theorem norm_single_one {d : ℕ} (k : Fin d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [PiLp.single_apply]

private theorem norm_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private theorem single_fin_one_norm (t : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) t‖ = |t| := by
  rw [norm_fin_one, PiLp.single_apply]; simp

private theorem single_fin_one_apply (t : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) t) 0 = t := by
  simp

private def symmInterval (r : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) := {x | -r ≤ x 0 ∧ x 0 ≤ r}

private theorem symmInterval_eq_closedBall (r : ℝ) :
    symmInterval r = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r := by
  ext x; rw [Metric.mem_closedBall, dist_zero_right, norm_fin_one, abs_le]; rfl

private theorem isCompact_symmInterval (r : ℝ) : IsCompact (symmInterval r) := by
  rw [symmInterval_eq_closedBall]; exact isCompact_closedBall 0 r

private theorem convex_symmInterval (r : ℝ) : Convex ℝ (symmInterval r) := by
  rw [symmInterval_eq_closedBall]; exact convex_closedBall 0 r

private theorem zero_mem_intrinsicInterior_symmInterval {r : ℝ} (hr : 0 < r) :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ intrinsicInterior ℝ (symmInterval r) :=
  interior_subset_intrinsicInterior (mem_interior.mpr ⟨Metric.ball 0 r, fun _ hz ↦ by
    rw [symmInterval_eq_closedBall]; exact Metric.ball_subset_closedBall hz,
    Metric.isOpen_ball, Metric.mem_ball_self hr⟩)

private theorem affineSpan_eq_top_of_mem_zero_single {S : Set (EuclideanSpace ℝ (Fin 1))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ S) {r : ℝ} (hr : r ≠ 0)
    (hr_mem : EuclideanSpace.single (0 : Fin 1) r ∈ S) : affineSpan ℝ S = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hx : x = ((x 0 / r) •
      (EuclideanSpace.single (0 : Fin 1) r -ᵥ (0 : EuclideanSpace ℝ (Fin 1)))) +ᵥ
      (0 : EuclideanSpace ℝ (Fin 1)) := by
    ext i; fin_cases i; simp [vsub_eq_sub, div_mul_cancel₀ _ hr]
  rw [hx]; exact AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ S).direction.smul_mem _
    (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hr_mem) (subset_affineSpan ℝ _ h0)))
    (subset_affineSpan ℝ _ h0)

private theorem affineSpan_symmInterval_eq_top {r : ℝ} (hr : 0 < r) :
    affineSpan ℝ (symmInterval r) = ⊤ :=
  affineSpan_eq_top_of_mem_zero_single ⟨by simp [hr.le], by simp [hr.le]⟩ hr.ne'
    ⟨by rw [single_fin_one_apply]; linarith, by rw [single_fin_one_apply]⟩

private theorem finrank_affineSpan_symmInterval {r : ℝ} (hr : 0 < r) :
    Module.finrank ℝ (affineSpan ℝ (symmInterval r)).direction = 1 := by
  rw [affineSpan_symmInterval_eq_top hr, AffineSubspace.direction_top, finrank_top,
    finrank_euclideanSpace_fin]

private theorem sSup_norm_symmInterval {r : ℝ} (hr : 0 ≤ r) :
    sSup ((fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖) '' symmInterval r) = r := by
  refine le_antisymm (Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; rw [symmInterval_eq_closedBall,
    Metric.mem_closedBall, dist_zero_right] at hz; exact hz) hr) ?_
  have hmem : EuclideanSpace.single (0 : Fin 1) r ∈ symmInterval r :=
    ⟨by rw [single_fin_one_apply]; linarith, by rw [single_fin_one_apply]⟩
  exact (by rw [single_fin_one_norm, abs_of_nonneg hr] :
    r = ‖EuclideanSpace.single (0 : Fin 1) r‖).trans_le
    (le_csSup ((isCompact_symmInterval r).image continuous_norm).bddAbove ⟨_, hmem, rfl⟩)

private theorem affineInradius_symmInterval {r : ℝ} (hr : 0 < r) :
    Convex.affineInradius (symmInterval r) 0 = r := by
  rw [Convex.affineInradius_def]
  have hle : ∀ t, 0 < t → Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) t ∩
      (affineSpan ℝ (symmInterval r) : Set _) ⊆ symmInterval r → t ≤ r := by
    intro t _ hsub; by_contra hlt; push Not at hlt
    have hδ : 0 < min (t - r) 1 := lt_min (sub_pos.mpr hlt) zero_lt_one
    set z := EuclideanSpace.single (0 : Fin 1) (r + min (t - r) 1 / 2)
    have hzb : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) t := by
      rw [Metric.mem_ball, dist_zero_right, single_fin_one_norm, abs_of_pos (by linarith)]
      linarith [min_le_left (t - r) 1]
    have hzS := hsub ⟨hzb, by rw [affineSpan_symmInterval_eq_top hr]; trivial⟩
    change -r ≤ z 0 ∧ z 0 ≤ r at hzS; rw [single_fin_one_apply] at hzS; linarith
  exact le_antisymm (Real.sSup_le (fun t ht ↦ hle t ht.1 ht.2) hr.le)
    (le_csSup ⟨r, fun t ht ↦ hle t ht.1 ht.2⟩ ⟨hr, fun _ hz ↦ by
      rw [symmInterval_eq_closedBall]; exact Metric.ball_subset_closedBall hz.1⟩)

private theorem affineOutradius_symmInterval {r : ℝ} (hr : 0 < r) :
    Convex.affineOutradius (symmInterval r) 0 = r := by
  rw [Convex.affineOutradius_def]
  have hmem : ∀ ε > (0 : ℝ), r + ε ∈ {t : ℝ | 0 < t ∧ symmInterval r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) t ∩
        (affineSpan ℝ (symmInterval r) : Set _)} := fun ε hε ↦ ⟨by linarith, fun z hz ↦ ⟨by
    rw [symmInterval_eq_closedBall, Metric.mem_closedBall] at hz
    exact Metric.mem_ball.mpr (hz.trans_lt (by linarith)),
    by rw [affineSpan_symmInterval_eq_top hr]; trivial⟩⟩
  have hbdd : BddBelow {t : ℝ | 0 < t ∧ symmInterval r ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) t ∩ (affineSpan ℝ (symmInterval r) : Set _)} :=
    ⟨0, fun _ ht ↦ ht.1.le⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦
    (csInf_le hbdd (hmem (ε / 2) (half_pos hε))).trans_lt (by linarith))
    (le_csInf ⟨r + 1, hmem 1 one_pos⟩ ?_)
  rintro t ⟨_, hsub⟩
  have hr_mem : EuclideanSpace.single (0 : Fin 1) r ∈ symmInterval r :=
    ⟨by rw [single_fin_one_apply]; linarith, by rw [single_fin_one_apply]⟩
  have hb := (hsub hr_mem).1
  rw [Metric.mem_ball, dist_zero_right, single_fin_one_norm, abs_of_nonneg hr.le] at hb
  exact hb.le

private theorem hausdorffMeasure_symmInterval_toReal {r : ℝ} (hr : 0 < r) :
    (μHE[1] (symmInterval r)).toReal = 2 * r := by
  have hs := finrank_affineSpan_symmInterval hr
  have hset : symmInterval r = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r ∩
      (affineSpan ℝ (symmInterval r) : Set _) := by
    rw [affineSpan_symmInterval_eq_top hr, symmInterval_eq_closedBall, AffineSubspace.top_coe,
      Set.inter_univ]
  have hvol := Convex.euclideanHausdorffMeasure_closedBall_inter_affineSubspace
    (affineSpan ℝ (symmInterval r)) (y := (0 : EuclideanSpace ℝ (Fin 1)))
    (by rw [affineSpan_symmInterval_eq_top hr]; trivial) hr.le
  rw [hs, pow_one, EuclideanSpace.unitBallVolume_one] at hvol
  have hvol' : μHE[1] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r ∩
      (affineSpan ℝ (symmInterval r) : Set _)) = ENNReal.ofReal (r * 2) := by
    simpa [hs] using hvol
  rw [hset, hvol', ENNReal.toReal_ofReal (by positivity), mul_comm]

private noncomputable def clampInterval (r : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (max (-r) (min (x 0) r))

private theorem clampInterval_apply (r : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    (clampInterval r x) 0 = max (-r) (min (x 0) r) := by
  simp [clampInterval]

private theorem isMetricProj_clampInterval {r : ℝ} (hr : 0 ≤ r) :
    VariationalAnalysis.IsMetricProj (symmInterval r) (clampInterval r) := by
  have hc := VariationalAnalysis.isMetricProj_clamp_Icc (a := -r) (b := r) (by linarith)
  rw [VariationalAnalysis.isMetricProj_iff] at hc ⊢; intro x
  rw [VariationalAnalysis.mem_nearestPts_iff]
  have hxc := VariationalAnalysis.mem_nearestPts_iff.mp (hc (x 0))
  refine ⟨?_, fun z hz ↦ ?_⟩
  · change -r ≤ (clampInterval r x) 0 ∧ (clampInterval r x) 0 ≤ r
    rw [clampInterval_apply]; exact hxc.1
  · rw [dist_eq_norm, dist_eq_norm, norm_fin_one, norm_fin_one, PiLp.sub_apply, PiLp.sub_apply,
      clampInterval_apply]
    simpa [Real.dist_eq] using hxc.2 (z 0) hz

private theorem restrictedLipschitzConst_clampInterval {r : ℝ} (hr : 0 < r) :
    VariationalAnalysis.restrictedLipschitzConst (symmInterval r) (clampInterval r) = 1 := by
  refine (isMetricProj_clampInterval hr.le).restrictedLipschitzConst_eq_one_of_convex
    (convex_symmInterval r) ⟨EuclideanSpace.single 0 (-r), ⟨by simp, by simp; linarith⟩,
    EuclideanSpace.single 0 r, ⟨by simp; linarith, by simp⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h; simp at h0; linarith

private theorem integrableOn_symmInterval {F : Type*} [NormedAddCommGroup F] {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin 1) → F} (hf : Continuous f) :
    IntegrableOn f (symmInterval r) μHE[1] := by
  have hcomp := isCompact_symmInterval r
  have hlt : μHE[1] (symmInterval r) < ⊤ := by
    simpa [finrank_affineSpan_symmInterval hr] using
      Convex.euclideanHausdorffMeasure_lt_top_of_isCompact hcomp
  have : IsFiniteMeasure (μHE[1].restrict (symmInterval r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hlt⟩
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hcomp.measurableSet).mpr (Filter.Eventually.of_forall hC))

private theorem continuous_gauss1D (a σ : ℝ) :
    Continuous (fun t : ℝ ↦ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2))) :=
  Real.continuous_exp.comp (((continuous_const.sub continuous_id).pow 2).neg.div_const _)

private theorem convexUniformDenoiser_symmInterval_sub_coord {r : ℝ} (hr : 0 < r) (σ : ℝ)
    (y xStar : EuclideanSpace ℝ (Fin 1)) :
    xStar 0 - convexUniformDenoiser (symmInterval r) 1 σ y 0 =
      (∫ t in Set.Icc (-r) r, Real.exp (-(y 0 - t) ^ 2 / (2 * σ ^ 2)))⁻¹ *
        ∫ t in Set.Icc (-r) r, Real.exp (-(y 0 - t) ^ 2 / (2 * σ ^ 2)) * (xStar 0 - t) := by
  set S := symmInterval r
  have hw : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))) :=
    Real.continuous_exp.comp (((continuous_const.sub continuous_id).norm.pow 2).neg.div_const _)
  have hvol : μHE[1] = (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 1
  have h0S : (0 : EuclideanSpace ℝ (Fin 1)) ∈ S := ⟨by simp [hr.le], by simp [hr.le]⟩
  have hden_pos : 0 < ∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) ∂μHE[1] := by
    simpa [finrank_affineSpan_symmInterval hr] using convexUniformDenoiser_partition_pos
      (isCompact_symmInterval r) (convex_symmInterval r) ⟨0, h0S⟩ σ y
  have hsub := convexUniformDenoiser_sub_eq xStar hden_pos.ne'
    (integrableOn_symmInterval hr (hw.smul continuous_id)) (integrableOn_symmInterval hr hw)
  rw [show xStar 0 - convexUniformDenoiser S 1 σ y 0 =
      (xStar - convexUniformDenoiser S 1 σ y) 0 from rfl,
    ← neg_sub (convexUniformDenoiser S 1 σ y) xStar, PiLp.neg_apply, hsub, hvol]
  have hproj : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • (x - xStar)) S volume := by
    rw [← hvol]; exact integrableOn_symmInterval hr (hw.smul (continuous_id.sub continuous_const))
  change -((∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) ∂volume)⁻¹ *
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        (∫ x in S, Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • (x - xStar) ∂volume)) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hproj]
  have h1 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2))) =
      fun x ↦ Real.exp (-(y 0 - x 0) ^ 2 / (2 * σ ^ 2)) := funext fun x ↦ by
    congr 2; rw [show -‖y - x‖ ^ 2 = -(‖y - x‖ ^ 2) by ring, norm_fin_one, sq_abs]; rfl
  have h2 : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
        (Real.exp (-‖y - x‖ ^ 2 / (2 * σ ^ 2)) • (x - xStar))) =
      fun x ↦ Real.exp (-(y 0 - x 0) ^ 2 / (2 * σ ^ 2)) * (x 0 - xStar 0) := funext fun x ↦ by
    simp only [map_smul, smul_eq_mul]; change _ * (x - xStar) 0 = _; rw [PiLp.sub_apply]
    congr 2; rw [show -‖y - x‖ ^ 2 = -(‖y - x‖ ^ 2) by ring, norm_fin_one, sq_abs]; rfl
  rw [h1, h2, show S = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Set.Icc (-r) r from rfl,
    TauCeti.setIntegral_comp_euclideanSpace_proj_preimage
      (fun t ↦ Real.exp (-(y 0 - t) ^ 2 / (2 * σ ^ 2))) (Set.Icc (-r) r) 0,
    TauCeti.setIntegral_comp_euclideanSpace_proj_preimage
      (fun t ↦ Real.exp (-(y 0 - t) ^ 2 / (2 * σ ^ 2)) * (t - xStar 0)) (Set.Icc (-r) r) 0,
    ← mul_neg, ← integral_neg]
  congr 2; funext t; ring

private theorem setIntegral_Icc_le_length_mul (f : ℝ → ℝ) (a b C : ℝ) (hab : a ≤ b)
    (hf : Continuous f) (hc : ∀ t ∈ Set.Icc a b, f t ≤ C) :
    ∫ t in Set.Icc a b, f t ≤ (b - a) * C := by
  have h1 := setIntegral_mono_on hf.continuousOn.integrableOn_Icc
    (integrableOn_const (μ := volume) (C := C) (by simp)) measurableSet_Icc hc
  rwa [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h1

private theorem setIntegral_Icc_subinterval_ge (f : ℝ → ℝ) (a b u v c : ℝ) (huv : u ≤ v)
    (hf : Continuous f) (hnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (hsub : Set.Icc u v ⊆ Set.Icc a b) (hc : ∀ t ∈ Set.Icc u v, c ≤ f t) :
    c * (v - u) ≤ ∫ t in Set.Icc a b, f t := by
  have hint : IntegrableOn f (Set.Icc a b) volume :=
    hf.continuousOn.integrableOn_Icc (μ := volume)
  have hmono := setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Icc hnonneg)
    hsub.eventuallySubset
  have hlow := setIntegral_mono_on (integrableOn_const (μ := volume) (C := c) (by simp))
    (hint.mono_set hsub) measurableSet_Icc hc
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv), mul_comm] at hlow
  exact hlow.trans hmono

private theorem symmInterval_denoiser_lower {r : ℝ} (hr : 0 < r) (σ : ℝ)
    {y xStar : EuclideanSpace ℝ (Fin 1)} {D N : ℝ} (hD : 0 < D) (hN : 0 ≤ N)
    (hden_pos : 0 < ∫ t in Set.Icc (-r) r, Real.exp (-(y 0 - t) ^ 2 / (2 * σ ^ 2)))
    (hden_le : ∫ t in Set.Icc (-r) r, Real.exp (-(y 0 - t) ^ 2 / (2 * σ ^ 2)) ≤ D)
    (hnum_ge : N ≤
      ∫ t in Set.Icc (-r) r, Real.exp (-(y 0 - t) ^ 2 / (2 * σ ^ 2)) * (xStar 0 - t)) :
    N / D ≤ ‖convexUniformDenoiser (symmInterval r) 1 σ y - xStar‖ := by
  have hsub := convexUniformDenoiser_symmInterval_sub_coord hr σ y xStar
  have hcoord : N / D ≤ xStar 0 - convexUniformDenoiser (symmInterval r) 1 σ y 0 := by
    rw [hsub, div_eq_inv_mul]
    exact mul_le_mul ((inv_le_inv₀ hD hden_pos).mpr hden_le) hnum_ge hN (inv_nonneg.mpr hden_pos.le)
  rw [norm_fin_one, PiLp.sub_apply]
  exact hcoord.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))

private theorem gaussian_integral_Icc_le {r σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ t in Set.Icc (-r) r, Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) ≤ 3 * σ := by
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hrew : (fun t : ℝ ↦ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2))) =
      fun t ↦ Real.exp (-(1 / (2 * σ ^ 2)) * (t - a) ^ 2) := funext fun t ↦ by congr 1; ring
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2))) volume := by
    rw [hrew]; exact (integrable_exp_neg_mul_sq hb).comp_sub_right a
  have hle : ∫ t in Set.Icc (-r) r, Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) ≤
      ∫ t : ℝ, Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have heq : ∫ t : ℝ, Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) = Real.sqrt (2 * Real.pi) * σ := by
    rw [hrew, integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-(1 / (2 * σ ^ 2)) * u ^ 2)) a,
      integral_gaussian (1 / (2 * σ ^ 2)),
      show Real.pi / (1 / (2 * σ ^ 2)) = (2 * Real.pi) * σ ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hsqrt : Real.sqrt (2 * Real.pi) ≤ 3 :=
    (Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four] : 2 * Real.pi ≤ (3 : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  exact (hle.trans_eq heq).trans (mul_le_mul_of_nonneg_right hsqrt hσ.le)

private theorem dist_convexUniformDenoiser_Icc_neg_one_one_lower {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) :
    Real.exp (-2) / 8 ≤ ‖convexUniformDenoiser (symmInterval 1) 1 σ (EuclideanSpace.single 0 1) -
        clampInterval 1 (EuclideanSpace.single 0 1)‖ := by
  set y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hy0 : y 0 = 1 := single_fin_one_apply 1
  have hclamp : clampInterval 1 y = y := by
    ext i; fin_cases i; change (clampInterval 1 y) 0 = y 0
    rw [clampInterval_apply, hy0]; norm_num
  have hw := continuous_gauss1D 1 σ
  have hden_le : ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) ≤ 2 :=
    (setIntegral_Icc_le_length_mul _ (-1) 1 1 (by norm_num) hw fun _ _ ↦ Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))).trans_eq
      (by norm_num)
  have hden_pos : 0 < ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) := by
    have h1 := setIntegral_Icc_subinterval_ge (fun t ↦ Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)))
      (-1) 1 (-1) 1 (Real.exp (-8)) (by norm_num) hw (fun _ _ ↦ (Real.exp_pos _).le)
      Set.Subset.rfl fun t ht ↦ Real.exp_le_exp.mpr <| by
        have h1t : (1 - t) ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
        have hσ2 : 1 / 2 ≤ 2 * σ ^ 2 := by nlinarith
        have hdiv : (1 - t) ^ 2 / (2 * σ ^ 2) ≤ 8 :=
          (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        rw [neg_div]; linarith
    linarith [Real.exp_pos (-8)]
  have hnum_ge : Real.exp (-2) / 4 ≤
      ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) * (1 - t) := by
    have h1 := setIntegral_Icc_subinterval_ge
      (fun t ↦ Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) * (1 - t)) (-1) 1 0 (1 / 2)
      (Real.exp (-2) / 2) (by norm_num) (hw.mul (continuous_const.sub continuous_id))
      (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (by linarith [ht.2]))
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun t ht ↦ by
        have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        have hσ2 : 1 / 2 ≤ 2 * σ ^ 2 := by nlinarith
        have hdiv : (1 - t) ^ 2 / (2 * σ ^ 2) ≤ 2 :=
          (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        have hexp : Real.exp (-2) ≤ Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) :=
          Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
        linarith [mul_le_mul hexp (by linarith [ht.2] : (1 / 2 : ℝ) ≤ 1 - t)
          (by norm_num) (Real.exp_pos _).le]
    linarith
  rw [hclamp]
  have hs := symmInterval_denoiser_lower zero_lt_one σ (y := y) (xStar := y)
    (D := 2) (N := Real.exp (-2) / 4) (by norm_num) (by positivity)
  rw [hy0] at hs
  exact (show Real.exp (-2) / 8 = (Real.exp (-2) / 4) / 2 by ring).trans_le
    (hs hden_pos hden_le hnum_ge)

private theorem dist_convexUniformDenoiser_small_radius_lower {r σ : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1 / 2) (hσ : 0 < σ) : (r / 2) * Real.exp (-2 * r / σ ^ 2) ≤
      ‖convexUniformDenoiser (symmInterval r) 1 σ (EuclideanSpace.single 0 1) -
        clampInterval r (EuclideanSpace.single 0 1)‖ := by
  set y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1; set xStar := clampInterval r y
  have hy0 : y 0 = 1 := single_fin_one_apply 1
  have hx0 : xStar 0 = r := by
    dsimp [xStar]; rw [clampInterval_apply, hy0, min_eq_right (by linarith),
      max_eq_right (by linarith)]
  have hw := continuous_gauss1D 1 σ
  have hden_le : ∫ t in Set.Icc (-r) r, Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) ≤
      (2 * r) * Real.exp (-(1 - r) ^ 2 / (2 * σ ^ 2)) := by
    have h1 := setIntegral_Icc_le_length_mul _ (-r) r (Real.exp (-(1 - r) ^ 2 / (2 * σ ^ 2)))
      (by linarith) hw fun t ht ↦ Real.exp_le_exp.mpr <|
        div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ (by linarith)
          (by linarith [ht.2]) 2)) (by positivity)
    linarith
  have hden_pos : 0 < ∫ t in Set.Icc (-r) r, Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) := by
    have h1 := setIntegral_Icc_subinterval_ge (fun t ↦ Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)))
      (-r) r (-r) r (Real.exp (-(1 + r) ^ 2 / (2 * σ ^ 2))) (by linarith) hw
      (fun _ _ ↦ (Real.exp_pos _).le) Set.Subset.rfl fun t ht ↦ Real.exp_le_exp.mpr <|
        div_le_div_of_nonneg_right (neg_le_neg
          (pow_le_pow_left₀ (by linarith [ht.2]) (by linarith [ht.1]) 2)) (by positivity)
    linarith [mul_pos (Real.exp_pos (-(1 + r) ^ 2 / (2 * σ ^ 2))) (by linarith : 0 < r - -r)]
  have hnum_ge : r ^ 2 * Real.exp (-(1 + r) ^ 2 / (2 * σ ^ 2)) ≤
      ∫ t in Set.Icc (-r) r, Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) * (r - t) := by
    have h1 := setIntegral_Icc_subinterval_ge
      (fun t ↦ Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) * (r - t)) (-r) r (-r) 0
      (Real.exp (-(1 + r) ^ 2 / (2 * σ ^ 2)) * r) (by linarith)
      (hw.mul (continuous_const.sub continuous_id))
      (fun t ht ↦ mul_nonneg (Real.exp_pos _).le (by linarith [ht.2]))
      (fun t ht ↦ ⟨ht.1, ht.2.trans hr0.le⟩) fun t ht ↦ by
        have hexp : Real.exp (-(1 + r) ^ 2 / (2 * σ ^ 2)) ≤
            Real.exp (-(1 - t) ^ 2 / (2 * σ ^ 2)) :=
          Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right (neg_le_neg
            (pow_le_pow_left₀ (by linarith [ht.2]) (by linarith [ht.1]) 2)) (by positivity)
        exact mul_le_mul hexp (by linarith [ht.2]) hr0.le (Real.exp_pos _).le
    linarith [show Real.exp (-(1 + r) ^ 2 / (2 * σ ^ 2)) * r * (0 - -r) =
      r ^ 2 * Real.exp (-(1 + r) ^ 2 / (2 * σ ^ 2)) by ring]
  have hs := symmInterval_denoiser_lower hr0 σ (y := y) (xStar := xStar)
    (D := (2 * r) * Real.exp (-(1 - r) ^ 2 / (2 * σ ^ 2)))
    (N := r ^ 2 * Real.exp (-(1 + r) ^ 2 / (2 * σ ^ 2))) (by positivity) (by positivity)
  rw [hy0, hx0] at hs; refine (le_of_eq ?_).trans (hs hden_pos hden_le hnum_ge)
  rw [eq_div_iff (by positivity)]
  calc (r / 2) * Real.exp (-2 * r / σ ^ 2) * (2 * r * Real.exp (-(1 - r) ^ 2 / (2 * σ ^ 2)))
      = r ^ 2 * (Real.exp (-2 * r / σ ^ 2) * Real.exp (-(1 - r) ^ 2 / (2 * σ ^ 2))) := by ring
    _ = r ^ 2 * Real.exp (-(1 + r) ^ 2 / (2 * σ ^ 2)) := by
        rw [← Real.exp_add]; congr 2; field_simp [hσ.ne']; ring

private theorem dist_convexUniformDenoiser_Icc_uniform_lower (z : EuclideanSpace ℝ (Fin 1))
    (hz : z ∈ symmInterval 1) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    (Real.exp (-1 / 2) / 12) * σ ≤
      ‖convexUniformDenoiser (symmInterval 1) 1 σ z - EuclideanSpace.single 0 1‖ := by
  set a : ℝ := z 0; have ha1 : -1 ≤ a := hz.1; have ha2 : a ≤ 1 := hz.2
  set xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hx0 : xStar 0 = 1 := single_fin_one_apply 1; have hw := continuous_gauss1D a σ
  have hden_pos : 0 < ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) := by
    have h1 := setIntegral_Icc_subinterval_ge (fun t ↦ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)))
      (-1) 1 (-1) 1 (Real.exp (-4 / (2 * σ ^ 2))) (by norm_num) hw
      (fun _ _ ↦ (Real.exp_pos _).le) Set.Subset.rfl fun t ht ↦ Real.exp_le_exp.mpr <| by
        have habs : |a - t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
        have h_ab : (a - t) ^ 2 ≤ 4 := by
          rw [← sq_abs (a - t)]
          exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by norm_num)
        exact div_le_div_of_nonneg_right (neg_le_neg h_ab) (by positivity)
    linarith [Real.exp_pos (-4 / (2 * σ ^ 2))]
  have hnum_ge : (Real.exp (-1 / 2) / 4) * σ ^ 2 ≤
      ∫ t in Set.Icc (-1 : ℝ) 1, Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) * (1 - t) := by
    have hpt : ∀ u v, (∀ t ∈ Set.Icc u v, (a - t) ^ 2 ≤ σ ^ 2 ∧ σ / 2 ≤ 1 - t) →
        ∀ t ∈ Set.Icc u v,
          Real.exp (-1 / 2) * (σ / 2) ≤ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) * (1 - t) := by
      intro u v huv t ht
      have hexp : Real.exp (-1 / 2) ≤ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) :=
        Real.exp_le_exp.mpr <| by
          rw [show (-1 : ℝ) / 2 = -(σ ^ 2) / (2 * σ ^ 2) by field_simp [hσ0.ne']]
          exact div_le_div_of_nonneg_right (neg_le_neg (huv t ht).1) (by positivity)
      exact mul_le_mul hexp (huv t ht).2 (by positivity) (Real.exp_pos _).le
    have hf : Continuous fun t : ℝ ↦ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) * (1 - t) :=
      hw.mul (continuous_const.sub continuous_id)
    have hnn : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) * (1 - t) :=
      fun t ht ↦ mul_nonneg (Real.exp_pos _).le (by linarith [ht.2])
    rcases le_or_gt 0 a with ha0 | ha0
    · have h1 := setIntegral_Icc_subinterval_ge
        (fun t ↦ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) * (1 - t)) (-1) 1 (a - σ) (a - σ / 2)
        (Real.exp (-1 / 2) * (σ / 2)) (by linarith) hf hnn
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (hpt _ _ fun t ht ↦ ⟨by nlinarith [ht.1, ht.2], by linarith [ht.2]⟩)
      linarith [show Real.exp (-1 / 2) * (σ / 2) * (a - σ / 2 - (a - σ)) =
        (Real.exp (-1 / 2) / 4) * σ ^ 2 by ring]
    · have h1 := setIntegral_Icc_subinterval_ge
        (fun t ↦ Real.exp (-(a - t) ^ 2 / (2 * σ ^ 2)) * (1 - t)) (-1) 1 a (a + σ / 2)
        (Real.exp (-1 / 2) * (σ / 2)) (by linarith) hf hnn
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (hpt _ _ fun t ht ↦ ⟨by nlinarith [ht.1, ht.2], by linarith [ht.2]⟩)
      linarith [show Real.exp (-1 / 2) * (σ / 2) * (a + σ / 2 - a) =
        (Real.exp (-1 / 2) / 4) * σ ^ 2 by ring]
  have hs := symmInterval_denoiser_lower zero_lt_one σ (y := z) (xStar := xStar)
    (D := 3 * σ) (N := (Real.exp (-1 / 2) / 4) * σ ^ 2) (by positivity) (by positivity)
  rw [hx0] at hs
  exact (show (Real.exp (-1 / 2) / 12) * σ = ((Real.exp (-1 / 2) / 4) * σ ^ 2) / (3 * σ) by
    field_simp [hσ0.ne']; ring).trans_le (hs hden_pos (gaussian_integral_Icc_le hσ0 a) hnum_ge)

end OneDimHelpers

/-! ## Erratum 2: `claim:convex-projection` and `prop:uniform-convex` -/

section ErratumConvexProjection

private theorem erratum_convex_projection_sigma_one_aux (a b : ℕ) :
    ¬ (∃ C > (0 : ℝ), ∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
        (P_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsCompact S → Convex ℝ S → (0 : EuclideanSpace ℝ (Fin d)) ∈ intrinsicInterior ℝ S →
        1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction →
        VariationalAnalysis.IsMetricProj S P_S →
        ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
          let s := Module.finrank ℝ (affineSpan ℝ S).direction
          let R_S := sSup ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) '' S)
          let κ := Convex.intrinsicBallVolumeConst s
            (Convex.affineInradius S 0) (Convex.affineOutradius S 0)
          unitSphereOpNorm (fun x ↦ convexUniformDenoiser S s σ x - P_S x) ≤
            C * Real.sqrt (((s : ℝ) ^ a * R_S ^ b * (μHE[s] S).toReal / κ) *
              (σ ^ 2 * Real.log (1 / σ)))) := by
  rintro ⟨C, hC_pos, h⟩; set S := symmInterval 1; set P_S := clampInterval 1
  have hcomp := isCompact_symmInterval 1; have hconv := convex_symmInterval 1
  have h0 := zero_mem_intrinsicInterior_symmInterval zero_lt_one
  have hs_eq := finrank_affineSpan_symmInterval zero_lt_one
  have hP := isMetricProj_clampInterval zero_le_one
  have hκ : Convex.intrinsicBallVolumeConst 1 1 1 = 1 / 2 := by
    rw [Convex.intrinsicBallVolumeConst_def, EuclideanSpace.unitBallVolume_one, pow_one]; norm_num
  set Q : ℝ := 2 * C; have hQ0 : 0 ≤ Q := by positivity
  set δ₀ : ℝ := min (1 / 4 : ℝ) ((Real.exp (-2) / 16) ^ 2 / max (Q ^ 2) 1)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_left _ _
  set σ : ℝ := 1 - δ₀; have hσ_mem : σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbound := h 1 S P_S hcomp hconv h0 hs_eq.ge hP σ hσ_mem; dsimp only at hbound
  have hrad : ((Module.finrank ℝ (affineSpan ℝ S).direction : ℝ) ^ a *
      (sSup ((fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖) '' S)) ^ b *
      (μHE[Module.finrank ℝ (affineSpan ℝ S).direction] S).toReal /
      Convex.intrinsicBallVolumeConst (Module.finrank ℝ (affineSpan ℝ S).direction)
        (Convex.affineInradius S 0) (Convex.affineOutradius S 0)) = 4 := by
    rw [hs_eq, sSup_norm_symmInterval zero_le_one, hausdorffMeasure_symmInterval_toReal zero_lt_one,
      affineInradius_symmInterval zero_lt_one, affineOutradius_symmInterval zero_lt_one, hκ]
    simp; norm_num
  have hbound' : unitSphereOpNorm (fun x ↦ convexUniformDenoiser S 1 σ x - P_S x) ≤
      Q * Real.sqrt (σ ^ 2 * Real.log (1 / σ)) := by
    rw [hs_eq] at hbound hrad
    rw [hrad, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      show C * (2 * Real.sqrt (σ ^ 2 * Real.log (1 / σ))) =
        Q * Real.sqrt (σ ^ 2 * Real.log (1 / σ)) by dsimp only [Q]; ring] at hbound
    exact hbound
  have hlog : σ ^ 2 * Real.log (1 / σ) ≤ δ₀ := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hσ_mem.1)
    have h2 : σ ^ 2 * (1 / σ - 1) = σ * (1 - σ) := by field_simp [hσ_mem.1.ne']
    calc σ ^ 2 * Real.log (1 / σ) ≤ σ ^ 2 * (1 / σ - 1) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = σ * (1 - σ) := h2
      _ ≤ 1 - σ := mul_le_of_le_one_left (by linarith) hσ_mem.2.le
      _ = δ₀ := by simp [σ]
  have hrhs_le : Q * Real.sqrt (σ ^ 2 * Real.log (1 / σ)) ≤ Real.exp (-2) / 16 := by
    have hmax_pos : 0 < max (Q ^ 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hq2 : Q ^ 2 * (σ ^ 2 * Real.log (1 / σ)) ≤ (Real.exp (-2) / 16) ^ 2 :=
      (mul_le_mul_of_nonneg_left hlog (sq_nonneg _)).trans <|
        (mul_le_mul (le_max_left _ _) (min_le_right _ _) hδ₀_pos.le hmax_pos.le).trans_eq
          (mul_div_cancel₀ _ hmax_pos.ne')
    calc Q * Real.sqrt (σ ^ 2 * Real.log (1 / σ))
        = Real.sqrt (Q ^ 2) * Real.sqrt (σ ^ 2 * Real.log (1 / σ)) := by
          rw [Real.sqrt_sq hQ0]
      _ = Real.sqrt (Q ^ 2 * (σ ^ 2 * Real.log (1 / σ))) :=
          (Real.sqrt_mul (sq_nonneg Q) _).symm
      _ ≤ Real.sqrt ((Real.exp (-2) / 16) ^ 2) := Real.sqrt_le_sqrt hq2
      _ = Real.exp (-2) / 16 := Real.sqrt_sq (by positivity)
  have hbdd : BddAbove ((fun z : EuclideanSpace ℝ (Fin 1) ↦
      ‖convexUniformDenoiser S 1 σ z - P_S z‖) ''
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    refine ⟨2, ?_⟩; rintro _ ⟨z, -, rfl⟩
    have hD : convexUniformDenoiser S 1 σ z ∈ S := by
      simpa [hs_eq] using convexUniformDenoiser_mem hcomp hconv ⟨0, intrinsicInterior_subset h0⟩ σ z
    have hD_ball :
        convexUniformDenoiser S 1 σ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rwa [← symmInterval_eq_closedBall]
    have hPz_ball : P_S z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [← symmInterval_eq_closedBall]; exact hP.apply_mem z
    rw [Metric.mem_closedBall, dist_zero_right] at hD_ball hPz_ball
    exact (norm_sub_le _ _).trans (by linarith)
  have hlhs_raw : Real.exp (-2) / 8 ≤
      ‖convexUniformDenoiser S 1 σ (EuclideanSpace.single 0 1) -
        P_S (EuclideanSpace.single 0 1)‖ :=
    dist_convexUniformDenoiser_Icc_neg_one_one_lower (by dsimp only [σ]; linarith)
  have hlhs_ge : Real.exp (-2) / 8 ≤
      unitSphereOpNorm (fun x ↦ convexUniformDenoiser S 1 σ x - P_S x) :=
    hlhs_raw.trans (norm_le_unitSphereOpNorm
      (f := fun x ↦ convexUniformDenoiser S 1 σ x - P_S x) (norm_single_one 0) hbdd)
  exact absurd (hlhs_ge.trans (hbound'.trans hrhs_le)) (by have := Real.exp_pos (-2); linarith)

/-- Counterexample refuting `claim:convex-projection` (`aistats-version-supp.tex`) near `σ = 1⁻`:
`unitSphereOpNorm (D_σ - P_S)` stays bounded away from `0` while `σ ^ 2 * log (1 / σ) → 0`. -/
theorem erratum_claim_convex_projection_sigma_one :
    ¬ (∃ C > (0 : ℝ), ∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
        (P_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsCompact S → Convex ℝ S → (0 : EuclideanSpace ℝ (Fin d)) ∈ intrinsicInterior ℝ S →
        1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction →
        VariationalAnalysis.IsMetricProj S P_S →
        ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
          let s := Module.finrank ℝ (affineSpan ℝ S).direction
          let R_S := sSup ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) '' S)
          let κ := Convex.intrinsicBallVolumeConst s
            (Convex.affineInradius S 0) (Convex.affineOutradius S 0)
          unitSphereOpNorm (fun x ↦ convexUniformDenoiser S s σ x - P_S x) ≤
            C * Real.sqrt (((s : ℝ) * R_S ^ 2 * (μHE[s] S).toReal / κ) *
              (σ ^ 2 * Real.log (1 / σ)))) := by
  simpa only [pow_one] using erratum_convex_projection_sigma_one_aux 1 2

/-- Counterexample refuting `prop:uniform-convex` (`sec-theory.tex`) near `σ = 1⁻`
(and at `σ = 1`, where `log (1 / σ) = 0`). -/
theorem erratum_prop_uniform_convex :
    ¬ (∃ C > (0 : ℝ), ∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
        (P_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsCompact S → Convex ℝ S → (0 : EuclideanSpace ℝ (Fin d)) ∈ intrinsicInterior ℝ S →
        1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction →
        VariationalAnalysis.IsMetricProj S P_S →
        ∀ σ ∈ Set.Ioo (0 : ℝ) 1,
          let s := Module.finrank ℝ (affineSpan ℝ S).direction
          let R_S := sSup ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) '' S)
          let κ := Convex.intrinsicBallVolumeConst s
            (Convex.affineInradius S 0) (Convex.affineOutradius S 0)
          unitSphereOpNorm (fun x ↦ convexUniformDenoiser S s σ x - P_S x) ≤
            C * Real.sqrt (((s : ℝ) ^ 2 * R_S * (μHE[s] S).toReal / κ) *
              (σ ^ 2 * Real.log (1 / σ)))) := by
  simpa only [pow_one] using erratum_convex_projection_sigma_one_aux 2 1

/-- Counterexample refuting `claim:convex-projection` (`aistats-version-supp.tex`) for small radii
`R_S < 1` even when `σ` is restricted to arbitrarily small `(0, σ₀]`: omitting `max 1 (R_S ^ 2)`
yields RHS scaling as `r ^ 2 * σ ^ 2 * log (1 / σ)` while the true error scales as `r ^ 2`. -/
theorem erratum_claim_convex_projection_small_radius :
    ¬ (∃ C > (0 : ℝ), ∃ σ₀ > (0 : ℝ), ∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
        (P_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsCompact S → Convex ℝ S → (0 : EuclideanSpace ℝ (Fin d)) ∈ intrinsicInterior ℝ S →
        1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction →
        VariationalAnalysis.IsMetricProj S P_S →
        ∀ σ ∈ Set.Ioc (0 : ℝ) σ₀, ∀ y : EuclideanSpace ℝ (Fin d),
          let s := Module.finrank ℝ (affineSpan ℝ S).direction
          let R_S := sSup ((fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖) '' S)
          let κ := Convex.intrinsicBallVolumeConst s
            (Convex.affineInradius S 0) (Convex.affineOutradius S 0)
          ‖convexUniformDenoiser S s σ y - P_S y‖ ^ 2 ≤
            C * ((s : ℝ) * R_S ^ 2 * (max 1 (Metric.infDist y S)) ^ s *
              (μHE[s] S).toReal / κ) * (σ ^ 2 * Real.log (1 / σ))) := by
  rintro ⟨C, _, σ₀, hσ₀_pos, h⟩
  set σ : ℝ := min (min σ₀ (1 / 2)) (Real.exp (-2) / (16 * max C 1))
  have hσ_pos : 0 < σ := by positivity
  have hσ_le_half : σ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  set r : ℝ := σ ^ 3; have hr_pos : 0 < r := pow_pos hσ_pos 3
  have hr_le : r ≤ 1 / 8 := by nlinarith [sq_nonneg σ]
  set S := symmInterval r; set P_S := clampInterval r
  set y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have h0 := zero_mem_intrinsicInterior_symmInterval hr_pos
  have hs := finrank_affineSpan_symmInterval hr_pos
  have hbound := h 1 S P_S (isCompact_symmInterval r) (convex_symmInterval r) h0 hs.ge
    (isMetricProj_clampInterval hr_pos.le) σ ⟨hσ_pos, (min_le_left _ _).trans (min_le_left _ _)⟩ y
  dsimp only at hbound
  have hκ : Convex.intrinsicBallVolumeConst 1 r r = r := by
    rw [Convex.intrinsicBallVolumeConst_def, EuclideanSpace.unitBallVolume_one, pow_one,
      min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have hinf : Metric.infDist y S ≤ 1 := by
    simpa [y, dist_zero_right, single_fin_one_norm] using
      Metric.infDist_le_dist_of_mem (x := y) (intrinsicInterior_subset h0)
  rw [hs, sSup_norm_symmInterval hr_pos.le, affineInradius_symmInterval hr_pos,
    affineOutradius_symmInterval hr_pos, hκ, hausdorffMeasure_symmInterval_toReal hr_pos,
    max_eq_left hinf] at hbound
  simp only [Nat.cast_one, pow_one, one_mul, mul_one] at hbound
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-2 * r / σ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have h1 : 2 * r / σ ^ 2 = 2 * σ := by dsimp [r]; field_simp [hσ_pos.ne']
    rw [show -2 * r / σ ^ 2 = -(2 * r / σ ^ 2) by ring, h1]; linarith
  have hlhs_ge : (Real.exp (-2) / 4) * r ^ 2 ≤ ‖convexUniformDenoiser S 1 σ y - P_S y‖ ^ 2 := by
    have h1 := (mul_le_mul_of_nonneg_left hexp_ge (by positivity)).trans
      (dist_convexUniformDenoiser_small_radius_lower hr_pos (by linarith) hσ_pos)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, div_pow, ← Real.exp_nat_mul] at h2
    exact (le_of_eq (by rw [show ((2 : ℕ) : ℝ) * -1 = -2 by norm_num]; ring)).trans h2
  have hlog_le : σ ^ 2 * Real.log (1 / σ) ≤ σ := by
    have h1 := (Real.log_le_sub_one_of_pos (one_div_pos.mpr hσ_pos)).trans
      (sub_le_self _ zero_le_one)
    calc σ ^ 2 * Real.log (1 / σ) ≤ σ ^ 2 * (1 / σ) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = σ := by field_simp [hσ_pos.ne']
  have hrhs_le : C * (r ^ 2 * (2 * r) / r) * (σ ^ 2 * Real.log (1 / σ)) ≤
      (Real.exp (-2) / 8) * r ^ 2 := by
    rw [show r ^ 2 * (2 * r) / r = 2 * r ^ 2 by field_simp [hr_pos.ne']]
    have hmax_pos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hCσ : 2 * C * σ ≤ Real.exp (-2) / 8 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
        (min_le_right _ _) hσ_pos.le (by positivity)).trans_eq (by
          field_simp [hmax_pos.ne']; ring)
    calc C * (2 * r ^ 2) * (σ ^ 2 * Real.log (1 / σ))
        ≤ C * (2 * r ^ 2) * σ := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (2 * C * σ) * r ^ 2 := by ring
      _ ≤ (Real.exp (-2) / 8) * r ^ 2 := mul_le_mul_of_nonneg_right hCσ (sq_nonneg _)
  nlinarith [Real.exp_pos (-2), sq_pos_of_pos hr_pos]

end ErratumConvexProjection

/-! ## Erratum 3: `lem:technical-volume-est` -/

section ErratumTechnicalVolumeEst

/-- Counterexample refuting `lem:technical-volume-est` (`aistats-version-supp.tex`): assuming only
`(0 : E) ∈ S` and `(intrinsicInterior ℝ S).Nonempty` (rather than `0 ∈ intrinsicInterior ℝ S`)
allows `Convex.affineInradius S 0 = 0`, making `Convex.intrinsicBallVolumeConst s r R = 0`. -/
theorem erratum_technical_volume_est :
    ¬ (∀ (d : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))),
        IsCompact S → Convex ℝ S → (0 : EuclideanSpace ℝ (Fin d)) ∈ S →
        (intrinsicInterior ℝ S).Nonempty →
        1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction →
        0 < Convex.intrinsicBallVolumeConst
          (Module.finrank ℝ (affineSpan ℝ S).direction)
          (Convex.affineInradius S 0) (Convex.affineOutradius S 0)) := by
  intro h; let E := EuclideanSpace ℝ (Fin 1); let c : E := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let S : Set E := Metric.closedBall c (1 / 2)
  have hmem : ∀ x : E, x ∈ S ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := fun x ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_fin_one, PiLp.sub_apply,
      single_fin_one_apply, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h0 : (0 : E) ∈ S := (hmem 0).mpr ⟨le_rfl, zero_le_one⟩
  have h1 : EuclideanSpace.single (0 : Fin 1) 1 ∈ S :=
    (hmem _).mpr (by rw [single_fin_one_apply]; exact ⟨zero_le_one, le_rfl⟩)
  have haff : affineSpan ℝ S = ⊤ := affineSpan_eq_top_of_mem_zero_single h0 one_ne_zero h1
  have hri : (intrinsicInterior ℝ S).Nonempty :=
    ⟨c, interior_subset_intrinsicInterior (mem_interior.mpr ⟨Metric.ball c (1 / 2),
      fun _ hz ↦ Metric.ball_subset_closedBall hz, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩)⟩
  have hs : Module.finrank ℝ (affineSpan ℝ S).direction = 1 := by
    rw [haff, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  have hr0 : Convex.affineInradius S 0 = 0 := by
    rw [Convex.affineInradius_def]
    have hemp : {t : ℝ | 0 < t ∧ Metric.ball (0 : E) t ∩ (affineSpan ℝ S : Set E) ⊆ S} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]; rintro t ⟨ht, hsub⟩
      set z : E := EuclideanSpace.single (0 : Fin 1) (-(t / 2))
      have hz_ball : z ∈ Metric.ball (0 : E) t := by
        rw [Metric.mem_ball, dist_zero_right, single_fin_one_norm, abs_neg,
          abs_of_pos (by linarith)]; linarith
      have hz_S := (hmem z).mp (hsub ⟨hz_ball, by rw [haff]; trivial⟩)
      rw [single_fin_one_apply] at hz_S; linarith [hz_S.1]
    rw [hemp, Real.sSup_empty]
  have hpos := h 1 S (isCompact_closedBall c (1 / 2)) (convex_closedBall c (1 / 2)) h0 hri hs.ge
  rw [hs, hr0, Convex.intrinsicBallVolumeConst_def] at hpos; norm_num at hpos

end ErratumTechnicalVolumeEst

/-! ## Erratum 4: `cor:convex-convergence` -/

section ErratumConvexConvergence

private noncomputable def badScale : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => Real.exp (-4 / (badScale k) ^ 2)

private theorem badScale_pos (k : ℕ) : 0 < badScale k := by
  induction k with | zero => simp [badScale] | succ _ _ => exact Real.exp_pos _

private theorem badScale_succ_le_pow_four (k : ℕ) : badScale (k + 1) ≤ (badScale k) ^ 4 / 4 := by
  have hk := badScale_pos k
  have h1 : 1 + (4 / (badScale k) ^ 2) / 2 ≤ Real.exp ((4 / (badScale k) ^ 2) / 2) := by
    linarith [Real.add_one_le_exp ((4 / (badScale k) ^ 2) / 2)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((4 / (badScale k) ^ 2) / 2) =
    4 / (badScale k) ^ 2 by norm_num; ring] at h2
  have hx : 0 ≤ 4 / (badScale k) ^ 2 := by positivity
  have hexp : (4 / (badScale k) ^ 2) ^ 2 / 4 ≤ Real.exp (4 / (badScale k) ^ 2) :=
    (by nlinarith : (4 / (badScale k) ^ 2) ^ 2 / 4 ≤ (1 + (4 / (badScale k) ^ 2) / 2) ^ 2).trans h2
  rw [badScale, show -4 / (badScale k) ^ 2 = -(4 / (badScale k) ^ 2) by ring, Real.exp_neg]
  have hinv := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr hexp
  rwa [show ((4 / (badScale k) ^ 2) ^ 2 / 4)⁻¹ = (badScale k) ^ 4 / 4 by
    field_simp [hk.ne']] at hinv

private theorem badScale_le_half_pow (k : ℕ) : badScale k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => simp [badScale]
  | succ k ih =>
    have hk := badScale_pos k
    have hk_half : badScale k ≤ 1 / 2 :=
      ih.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k + 1)).trans_eq
        (pow_one _))
    calc badScale (k + 1) ≤ (badScale k) ^ 4 / 4 := badScale_succ_le_pow_four k
      _ ≤ (1 / 2 : ℝ) * badScale k := by
          have : (badScale k) ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg (badScale k)]
          nlinarith [sq_nonneg (badScale k)]
      _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1 + 1) := by rw [pow_succ]; ring

private theorem badScale_succ_lt_half (k : ℕ) : badScale (k + 1) < badScale k / 2 := by
  have hk := badScale_pos k
  have hk_half : badScale k ≤ 1 / 2 := (badScale_le_half_pow k).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k + 1)).trans_eq (pow_one _))
  have : (badScale k) ^ 2 ≤ badScale k / 2 := by nlinarith
  have : (badScale k) ^ 4 ≤ (badScale k) ^ 2 / 4 := by nlinarith [sq_nonneg (badScale k)]
  exact (badScale_succ_le_pow_four k).trans_lt (by linarith)

private noncomputable def badBreak : ℕ → ℕ
  | 0 => 0
  | k + 1 => badBreak k + 2 * Nat.ceil (1 / (badScale k) ^ 2) + 2

private theorem badBreak_strictMono : StrictMono badBreak :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [badBreak]; omega

private noncomputable def badBlockIdx : ℕ → ℕ
  | 0 => 0
  | n + 1 => let k := badBlockIdx n; if n + 1 < badBreak (k + 1) then k else k + 1

private theorem badBlockIdx_bounds (n : ℕ) :
    badBreak (badBlockIdx n) ≤ n ∧ n < badBreak (badBlockIdx n + 1) := by
  induction n with
  | zero => simp only [badBlockIdx, badBreak, le_rfl, true_and]; omega
  | succ n ih =>
    dsimp only [badBlockIdx]; split_ifs with h
    · exact ⟨by omega, h⟩
    · have heq : n + 1 = badBreak (badBlockIdx n + 1) := by omega
      rw [heq]; exact ⟨le_rfl, badBreak_strictMono (Nat.lt_add_one _)⟩

private theorem badBlockIdx_eq_of_mem {k n : ℕ} (h1 : badBreak k ≤ n) (h2 : n < badBreak (k + 1)) :
    badBlockIdx n = k := by
  obtain ⟨hlo, hhi⟩ := badBlockIdx_bounds n; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := badBreak_strictMono.monotone (show badBlockIdx n + 1 ≤ k from hlt); omega
  · have := badBreak_strictMono.monotone (show k + 1 ≤ badBlockIdx n from hgt); omega

private noncomputable def badConvexSchedule (n : ℕ) : ℝ :=
  let k := badBlockIdx n; badScale k * (1 / 2 + 1 / (2 * (((n - badBreak k : ℕ) : ℝ) + 1)))

private theorem badConvexSchedule_pos (n : ℕ) : 0 < badConvexSchedule n := by
  have hk := badScale_pos (badBlockIdx n); dsimp only [badConvexSchedule]; positivity

private theorem badConvexSchedule_le_badScale (n : ℕ) :
    badConvexSchedule n ≤ badScale (badBlockIdx n) := by
  have hk := badScale_pos (badBlockIdx n)
  have hden : (2 : ℝ) ≤ 2 * (((n - badBreak (badBlockIdx n) : ℕ) : ℝ) + 1) := by
    have : (0 : ℝ) ≤ (n - badBreak (badBlockIdx n) : ℕ) := Nat.cast_nonneg _; linarith
  have hinv := one_div_le_one_div_of_le (by norm_num) hden
  dsimp only [badConvexSchedule]; nlinarith

private theorem badConvexSchedule_strictAnti : StrictAnti badConvexSchedule := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  simp only [badConvexSchedule]; rw [badBlockIdx]; obtain ⟨hlo, _⟩ := badBlockIdx_bounds n
  split_ifs with h
  · have hkpos := badScale_pos (badBlockIdx n)
    rw [show n + 1 - badBreak (badBlockIdx n) = (n - badBreak (badBlockIdx n)) + 1 by omega]
    have hlt : 2 * (((n - badBreak (badBlockIdx n) : ℕ) : ℝ) + 1) <
        2 * (((n - badBreak (badBlockIdx n) + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
    have h1 := one_div_lt_one_div_of_lt (by positivity) hlt; nlinarith
  · have heq : n + 1 = badBreak (badBlockIdx n + 1) := by omega
    rw [heq, Nat.sub_self, Nat.cast_zero, zero_add, mul_one,
      show badScale (badBlockIdx n + 1) * (1 / 2 + 1 / 2) = badScale (badBlockIdx n + 1) by ring]
    have hpos : 0 < 1 / (2 * (((n - badBreak (badBlockIdx n) : ℕ) : ℝ) + 1)) := by positivity
    exact (badScale_succ_lt_half (badBlockIdx n)).trans
      (by nlinarith [badScale_pos (badBlockIdx n)])

private theorem badConvexSchedule_tendsto : Tendsto badConvexSchedule atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) ε hε; refine ⟨badBreak K, fun n hn ↦ ?_⟩
  have hblock : K ≤ badBlockIdx n := by
    by_contra hlt; push Not at hlt; have := (badBlockIdx_bounds n).2
    have := badBreak_strictMono.monotone (show badBlockIdx n + 1 ≤ K from hlt); omega
  have hle : badConvexSchedule n ≤ (1 / 2 : ℝ) ^ (K + 1) :=
    (badConvexSchedule_le_badScale n).trans ((badScale_le_half_pow (badBlockIdx n)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
  have hK1 := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hK1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (badConvexSchedule_pos n).le]; exact hle.trans_lt hK1

private theorem half_rpow_break_le (k : ℕ) :
    (1 / 2 : ℝ) ^ ((badBreak (k + 1) : ℝ) / 2) ≤ (badScale k) ^ 2 := by
  have hk := badScale_pos k; set m := badBreak (k + 1) / 2
  have hm_le : (m : ℝ) ≤ (badBreak (k + 1) : ℝ) / 2 := by
    have : 2 * (m : ℝ) ≤ (badBreak (k + 1) : ℝ) := by
      exact_mod_cast (by omega : 2 * m ≤ badBreak (k + 1))
    linarith
  have hm_ge : 1 / (badScale k) ^ 2 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [m, badBreak]; omega))
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
  have hpow : (1 / 2 : ℝ) ^ ((badBreak (k + 1) : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ m := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_ge' (by norm_num) (by norm_num) (by positivity) hm_le
  have hnat_le : ∀ j : ℕ, (j : ℝ) ≤ (2 : ℝ) ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j)]
  have h2m : (1 / 2 : ℝ) ^ m ≤ (m : ℝ)⁻¹ := by
    rw [one_div, inv_pow, inv_le_inv₀ (by positivity) hm_pos]; exact hnat_le m
  have hinv : (m : ℝ)⁻¹ ≤ (badScale k) ^ 2 := by
    rw [inv_le_comm₀ hm_pos (sq_pos_of_pos hk)]; simpa [one_div] using hm_ge
  exact hpow.trans (h2m.trans hinv)

private theorem badScale_succ_sqrt_log_le (k : ℕ) :
    Real.sqrt (badScale (k + 1) ^ 2 * Real.log (1 / badScale (k + 1))) ≤ (badScale k) ^ 2 := by
  have hk := badScale_pos k; have hk1 := badScale_pos (k + 1)
  have hlog : Real.log (1 / badScale (k + 1)) = 4 / (badScale k) ^ 2 := by
    rw [badScale, one_div, show -4 / (badScale k) ^ 2 = -(4 / (badScale k) ^ 2) by ring,
      Real.exp_neg, inv_inv, Real.log_exp]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk1.le, hlog,
    show 4 / (badScale k) ^ 2 = (2 / badScale k) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hk_half : badScale k ≤ 1 / 2 := (badScale_le_half_pow k).trans
    ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ k + 1)).trans_eq (pow_one _))
  calc badScale (k + 1) * (2 / badScale k)
      ≤ ((badScale k) ^ 4 / 4) * (2 / badScale k) :=
        mul_le_mul_of_nonneg_right (badScale_succ_le_pow_four k) (by positivity)
    _ = (badScale k) ^ 3 / 2 := by field_simp [hk.ne']; ring
    _ ≤ (badScale k) ^ 2 := by nlinarith [sq_nonneg (badScale k)]

private theorem gpgdOperator_sqrt_smul_id_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : 0 ≤ c) :
    gpgdOperator (Real.sqrt c • ContinuousLinearMap.id ℝ E) 1 =
      c • ContinuousLinearMap.id ℝ E := by
  ext1 v; apply ext_inner_right ℝ; intro w
  rw [gpgdOperator_apply, one_smul, ContinuousLinearMap.adjoint_inner_left]
  simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [← mul_assoc, Real.mul_self_sqrt hc]

/-- Counterexample refuting `cor:convex-convergence` (`sec-theory.tex`, `aistats-version-supp.tex`):
replacing `max_{l ∈ [⌊n/2⌋, n]} σ_l √(log (1 / σ_l))` by `σ_n √(log (1 / σ_n))` fails even on
`[-1, 1] ⊆ EuclideanSpace ℝ (Fin 1)` for a strictly positive, strictly decreasing schedule
`σ n → 0` and initialization `x₀ = xHat`. -/
theorem erratum_convex_convergence :
    ¬ (∀ (d m : ℕ) (S : Set (EuclideanSpace ℝ (Fin d)))
        (P_S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ : ℝ)
        (x₀ xHat : EuclideanSpace ℝ (Fin d)) (β δ : ℝ) (σ : ℕ → ℝ),
        0 < d → 0 < m → IsCompact S → Convex ℝ S →
        (0 : EuclideanSpace ℝ (Fin d)) ∈ intrinsicInterior ℝ S →
        1 ≤ Module.finrank ℝ (affineSpan ℝ S).direction →
        VariationalAnalysis.IsMetricProj S P_S →
        β = VariationalAnalysis.restrictedLipschitzConst S P_S →
        VariationalAnalysis.IsRestrictedLipschitz S P_S β →
        δ = VariationalAnalysis.secantRIC (gpgdOperator A μ) S →
        VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S δ →
        0 < μ → xHat ∈ S → xHat ≠ 0 → x₀ ∈ S → δ < 1 → δ * β < 1 →
        (∀ n, 0 < σ n) → StrictAnti σ → Tendsto σ atTop (𝓝 0) →
        ∃ C ≥ 0, ∀ n ≥ 1,
          ‖gpgdVPIterates
              (fun k ↦ convexUniformDenoiser S
                (Module.finrank ℝ (affineSpan ℝ S).direction) (σ k))
              A μ (A xHat) x₀ n - xHat‖ ≤
            C * (δ ^ ((n : ℝ) / 2) + Real.sqrt (σ n ^ 2 * Real.log (1 / σ n)))) := by
  intro h; let E := EuclideanSpace ℝ (Fin 1); let S : Set E := symmInterval 1
  let P_S : E → E := clampInterval 1
  let A : E →L[ℝ] E := Real.sqrt (1 / 2) • ContinuousLinearMap.id ℝ E
  let μ : ℝ := 1; let xHat : E := EuclideanSpace.single 0 1
  have hcomp := isCompact_symmInterval 1; have hconv := convex_symmInterval 1
  have h0 := zero_mem_intrinsicInterior_symmInterval zero_lt_one
  have hs := finrank_affineSpan_symmInterval zero_lt_one
  have hP := isMetricProj_clampInterval zero_le_one
  have hβ : (1 : ℝ) = VariationalAnalysis.restrictedLipschitzConst S P_S :=
    (restrictedLipschitzConst_clampInterval zero_lt_one).symm
  have hgpgd : gpgdOperator A μ = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E :=
    gpgdOperator_sqrt_smul_id_convex (by norm_num)
  have hxHat_mem : xHat ∈ S := ⟨by simp [xHat], by simp [xHat]⟩
  have hxHat_ne : xHat ≠ 0 := fun heq ↦ by
    have := congrArg (fun u : E ↦ u 0) heq; simp [xHat] at this
  have hδ : (1 / 2 : ℝ) = VariationalAnalysis.secantRIC (gpgdOperator A μ) S := by
    rw [hgpgd, VariationalAnalysis.secantRIC_smul_id (1 / 2)
      ⟨0, intrinsicInterior_subset h0, xHat, hxHat_mem, hxHat_ne.symm⟩]; norm_num
  have hRIC : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) S (1 / 2) := by
    rw [hδ]; exact VariationalAnalysis.hasSecantRIC_secantRIC _ _
  obtain ⟨C, _, hbound⟩ := h 1 1 S P_S A μ xHat xHat 1 (1 / 2) badConvexSchedule
    one_pos one_pos hcomp hconv h0 hs.ge hP hβ (hP.isRestrictedLipschitz_one_of_convex hconv)
    hδ hRIC one_pos hxHat_mem hxHat_ne hxHat_mem (by norm_num) (by norm_num)
    badConvexSchedule_pos badConvexSchedule_strictAnti badConvexSchedule_tendsto
  set s := Module.finrank ℝ (affineSpan ℝ S).direction
  set x := gpgdVPIterates (fun k ↦ convexUniformDenoiser S s (badConvexSchedule k))
    A μ (A xHat) xHat
  have hD_eq : ∀ u v, convexUniformDenoiser S s u v = convexUniformDenoiser S 1 u v :=
    fun _ _ ↦ by rw [hs]
  have hx_step : ∀ n : ℕ, x (n + 1) - xHat = (1 / 2 : ℝ) •
      (convexUniformDenoiser S 1 (badConvexSchedule n) (x n) - xHat) := fun n ↦ by
    have hrec := gpgdVPIterates_succ_sub_op
      (fun k ↦ convexUniformDenoiser S s (badConvexSchedule k)) A μ (xHat := xHat) rfl xHat n
    rw [hgpgd, hD_eq] at hrec
    rw [hrec]; simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply]; module
  have hx_mem : ∀ n : ℕ, x n ∈ S := fun n ↦ by
    induction n with
    | zero => simpa [x] using hxHat_mem
    | succ n _ =>
      have hD : convexUniformDenoiser S 1 (badConvexSchedule n) (x n) ∈ S := by
        rw [← hD_eq]
        exact convexUniformDenoiser_mem hcomp hconv ⟨0, intrinsicInterior_subset h0⟩ _ _
      rw [show x (n + 1) = (1 / 2 : ℝ) •
          convexUniformDenoiser S 1 (badConvexSchedule n) (x n) + (1 / 2 : ℝ) • xHat by
        rw [eq_add_of_sub_eq (hx_step n)]; module]
      exact hconv hD hxHat_mem (by norm_num) (by norm_num) (by norm_num)
  have hx_lower : ∀ n : ℕ,
      (Real.exp (-1 / 2) / 24) * badConvexSchedule n ≤ ‖x (n + 1) - xHat‖ := fun n ↦ by
    rw [hx_step n, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hσ_le := (badConvexSchedule_le_badScale n).trans
      ((badScale_le_half_pow (badBlockIdx n)).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_eq (pow_one _)))
    linarith [dist_convexUniformDenoiser_Icc_uniform_lower (x n) (hx_mem n)
      (badConvexSchedule_pos n) (hσ_le.trans (by norm_num))]
  set c₀ : ℝ := Real.exp (-1 / 2) / 48; have hc₀_pos : 0 < c₀ := by positivity
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp
    ((tendsto_const_nhds (x := 2 * C)).mul hpow)) c₀ hc₀_pos
  have hk_spec := hk k le_rfl
  rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by positivity)] at hk_spec
  have h2Ck : 2 * C * badScale k < c₀ := by nlinarith [badScale_le_half_pow k]
  set n := badBreak (k + 1); have hn1 : 1 ≤ n := by dsimp [n, badBreak]; omega
  have hbef : badScale k / 2 < badConvexSchedule (n - 1) := by
    have h2 : badBreak k ≤ n - 1 := by
      have := badBreak_strictMono (Nat.lt_add_one k); dsimp [n] at *; omega
    have hidx := badBlockIdx_eq_of_mem h2 (by omega : n - 1 < badBreak (k + 1))
    dsimp only [badConvexSchedule]; rw [hidx]
    have hpos : 0 < 1 / (2 * (((n - 1 - badBreak k : ℕ) : ℝ) + 1)) := by positivity
    nlinarith [badScale_pos k]
  have hlhs : c₀ * badScale k < ‖x n - xHat‖ := by
    have h1 := hx_lower (n - 1); rw [Nat.sub_add_cancel hn1] at h1
    exact (by dsimp only [c₀]; nlinarith [Real.exp_pos (-1 / 2)] :
      c₀ * badScale k < (Real.exp (-1 / 2) / 24) * badConvexSchedule (n - 1)).trans_le h1
  have hrhs : C * ((1 / 2 : ℝ) ^ ((n : ℝ) / 2) +
      Real.sqrt (badConvexSchedule n ^ 2 * Real.log (1 / badConvexSchedule n))) ≤
      2 * C * (badScale k) ^ 2 := by
    have hidx := badBlockIdx_eq_of_mem (k := k + 1) (n := n) le_rfl
      (badBreak_strictMono (Nat.lt_add_one (k + 1)))
    have h_at : badConvexSchedule n = badScale (k + 1) := by
      dsimp only [badConvexSchedule]; rw [hidx, Nat.sub_self]; norm_num
    rw [h_at]; nlinarith [half_rpow_break_le k, badScale_succ_sqrt_log_le k]
  have hgap : 2 * C * (badScale k) ^ 2 < c₀ * badScale k :=
    (by ring : 2 * C * (badScale k) ^ 2 = (2 * C * badScale k) * badScale k).trans_lt
      (mul_lt_mul_of_pos_right h2Ck (badScale_pos k))
  linarith [hbound n hn1]

end ErratumConvexConvergence

end Papers.arxiv_2509_20511
