module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Glücksam, Leticia Pardo-Simón,
   "Simply Connected Wandering Domains of Small Order Entire Functions", arXiv:2511.23343v1,
   https://arxiv.org/abs/2511.23343. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ExteriorConformal
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_23343.Parameters
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.Complex.SubharmonicGluing.Radial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Collar Domain Geometry and Analytic Estimates (`arXiv:2511.23343v1`, Section 4.2)

Jordan domain verification for `midCollarDomain U τ k`, uniform exterior conformal map estimates
on the boundary of `collarDomain U τ 0`, collar thickening inclusions, and elementary Laplacian,
Cauchy derivative, and exponential-threshold inequalities used in the base-step construction
of Adi Glücksam and Leticia Pardo-Simón, *"Simply Connected Wandering Domains of Small Order
Entire Functions"* (`arXiv:2511.23343v1`), proved under standard Lean axioms.

## Main declarations

* `isJordanDomain_midCollarDomain_stage`, `isJordanDomain_midCollarDomain`: Jordan domain
  verification for `midCollarDomain U τ k` and `V₁ = midCollarDomain U τ 0`.
* `exterior_log_norm_collar_bounds`: uniform exterior conformal map growth and collar lower
  bounds on `frontier (collarDomain U τ 0)`.
* `rpow_sub_laplacian_eq`, `laplacian_congr_nhds`: radial `‖z‖ - A_U` Laplacian formula and
  local congruence.
* `expThresh`, `mul_pow_le_exp_mul_rpow`, `glued_C₁_C₂_bounds`: explicit exponential domination
  thresholds and gluing constant estimates.
* `norm_deriv_le_div_of_norm_le_sphere`, `thickening_image_closedBall_subset`: Cauchy derivative
  estimate and bi-Lipschitz thickening inclusion for conformal collars.
* `isNormalizedAnalyticDomain_unitBall`, `unitBall_domainOuterRadius_ge_three`: unit-disc
  witness domain and outer radius lower bound.
-/

public section

namespace Papers.arxiv_2511_23343

open Bornology Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian Real

private lemma ite_true_of {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]
private lemma ite_false_of {P : Prop} [Decidable P] {α : Sort*} {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by simp [h]

/-! ### 1. Jordan Domains and Exterior Conformal Map Estimates -/

private lemma isJordanDomain_image_riemannMapExt_ball {U : Set ℂ}
    (hU : IsNormalizedAnalyticDomain U) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) (1 + 2 * riemannExtRadius U)) :
    TauCeti.IsJordanDomain (riemannMapExt U '' Metric.ball (0 : ℂ) r) := by
  let S := riemannMapExt U '' Metric.ball (0 : ℂ) r
  have hS_cl : closure S = riemannMapExt U '' Metric.closedBall (0 : ℂ) r :=
    closure_image_riemannMapExt_ball hU hr
  have h_sub :
      closure S ⊆ riemannMapExt U '' Metric.ball (0 : ℂ) (1 + 2 * riemannExtRadius U) :=
    hS_cl ▸ image_mono (closedBall_subset_ball hr.2)
  have hS_cpt : IsCompact (closure S) := hS_cl ▸
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      ((differentiableOn_riemannMapExt hU).continuousOn.mono (closedBall_subset_ball hr.2))
  have h_inj : InjOn (riemannMapInv U) (closure S) := by
    rw [hS_cl]; rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ heq
    rw [riemannMapInv_leftInv hU (closedBall_subset_ball hr.2 hw₁),
      riemannMapInv_leftInv hU (closedBall_subset_ball hr.2 hw₂)] at heq
    exact congrArg (riemannMapExt U) heq
  have h_img : riemannMapInv U '' S = Metric.ball (0 : ℂ) r := by
    ext w; simp only [S, mem_image]
    exact ⟨fun ⟨_, ⟨ξ, hξ, rfl⟩, h⟩ ↦ by
        have heq := riemannMapInv_leftInv hU (ball_subset_ball hr.2.le hξ)
        rw [← h, heq]; exact hξ,
      fun hw ↦ ⟨riemannMapExt U w, ⟨w, hw, rfl⟩,
        riemannMapInv_leftInv hU (ball_subset_ball hr.2.le hw)⟩⟩
  exact TauCeti.isJordanDomain_of_image_eq_ball (isOpen_image_riemannMapExt_ball hU hr)
    (hS_cpt.isBounded.subset subset_closure)
    ((differentiableOn_riemannMapInv hU).mono (subset_closure.trans h_sub))
    ((differentiableOn_riemannMapInv hU).continuousOn.mono h_sub) (eqOn_refl _ S) h_inj hr.1 h_img

/-- For every stage `k : ℕ`, `midCollarDomain U τ k` (`V_{k+1}`) is a Jordan domain whenever
`collarRadius τ 0 < riemannExtRadius U`. -/
theorem isJordanDomain_midCollarDomain_stage {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) (k : ℕ) :
    TauCeti.IsJordanDomain (midCollarDomain U τ k) :=
  midCollarDomain_apply U τ k ▸ isJordanDomain_image_riemannMapExt_ball hU
    ⟨by linarith [(midRadius_bounds hτ k).1, collarRadius_pos hτ (k + 1)],
     by linarith [(midRadius_bounds hτ k).2, collarRadius_anti hτ (Nat.zero_le k),
       riemannExtRadius_pos hU]⟩

/-- The first intermediate collar domain `V₁ = midCollarDomain U τ 0` is a Jordan domain whenever
`collarRadius τ 0 < riemannExtRadius U`. -/
theorem isJordanDomain_midCollarDomain {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {α : ℝ} {τ : ℕ → ℝ} (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius U) :
    TauCeti.IsJordanDomain (midCollarDomain U τ 0) :=
  isJordanDomain_midCollarDomain_stage hU hτ hρ 0

private lemma isNormalizedExteriorConformal_div_const {r : ℝ} (hr : 0 < r) :
    Complex.IsNormalizedExteriorConformal (Metric.ball (0 : ℂ) r) (fun z ↦ z / (r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hnd : ∀ z : ℂ, ‖z / (r : ℂ)‖ = ‖z‖ / r := fun z ↦ by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hinj : Function.Injective (fun z : ℂ ↦ z / (r : ℂ)) :=
    fun z₁ z₂ heq ↦ by simpa [hrC] using congrArg (· * (r : ℂ)) heq
  refine ⟨(differentiable_id.div_const (r : ℂ)).differentiableOn,
    (continuous_id.div_const (r : ℂ)).continuousOn, ?_, ?_, 1 / r, one_div_pos.mpr hr, ?_⟩
  · rw [closure_ball (0 : ℂ) hr.ne']
    refine ⟨fun z hz ↦ ?_, hinj.injOn, fun w hw ↦ ⟨(r : ℂ) * w, ?_, by field_simp [hrC]⟩⟩
    · simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz ⊢
      rw [hnd]; exact (one_lt_div hr).mpr hz
    · simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]; nlinarith only [hr, hw]
  · rw [frontier_ball (0 : ℂ) hr.ne']
    refine ⟨fun z hz ↦ ?_, hinj.injOn, fun w hw ↦ ⟨(r : ℂ) * w, ?_, by field_simp [hrC]⟩⟩
    · simp only [mem_sphere_zero_iff_norm] at hz ⊢; rw [hnd, hz, div_self hr.ne']
    · simp only [mem_sphere_zero_iff_norm] at hw ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hw, mul_one]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz0
    simp only [Complex.ofReal_div, Complex.ofReal_one]; field_simp [hz0, hrC]

private lemma tendsto_cobounded_of_tendsto_div_id {φ : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun z ↦ φ z / z) (cobounded ℂ) (𝓝 (c : ℂ))) :
    Tendsto φ (cobounded ℂ) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have hn : Tendsto (fun z ↦ ‖φ z / z‖) (cobounded ℂ) (𝓝 c) := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hc.le] using hlim.norm
  have hev : ∀ᶠ z in cobounded ℂ, (c / 2) * ‖z‖ ≤ ‖φ z‖ := by
    filter_upwards [hn.eventually (Ioi_mem_nhds (half_lt_self hc)),
      eventually_ne_cobounded (0 : ℂ)] with z hzc hz0
    exact ((lt_div_iff₀ (norm_pos_iff.mpr hz0)).1 (by rwa [norm_div] at hzc)).le
  exact tendsto_atTop_mono' _ hev
    ((tendsto_norm_atTop_iff_cobounded.mpr tendsto_id).const_mul_atTop (half_pos hc))

private lemma exteriorConformalMap_norm_mono {D₁ D₂ : Set ℂ} (hD₁ : TauCeti.IsJordanDomain D₁)
    (hD₂ : TauCeti.IsJordanDomain D₂) (hsub : D₁ ⊆ D₂) {z : ℂ} (hz : z ∈ (closure D₂)ᶜ) :
    ‖Complex.exteriorConformalMap D₂ z‖ ≤ ‖Complex.exteriorConformalMap D₁ z‖ := by
  let φ₁ := Complex.exteriorConformalMap D₁; let φ₂ := Complex.exteriorConformalMap D₂
  let ψ₂ := Complex.exteriorConformalInv D₂
  let f : ℂ → ℂ := fun w ↦ if w = 0 then 0 else (φ₁ (ψ₂ w⁻¹))⁻¹
  have hmap : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)},
      w⁻¹ ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ ∧ ψ₂ w⁻¹ ∈ (closure D₁)ᶜ ∧
        1 < ‖φ₁ (ψ₂ w⁻¹)‖ := fun w hw ↦ by
    have hwinv : w⁻¹ ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, norm_inv, not_le]
      exact (one_lt_inv₀ (norm_pos_iff.mpr (by simpa using hw.2))).mpr (mem_ball_zero_iff.mp hw.1)
    have hD1 : ψ₂ w⁻¹ ∈ (closure D₁)ᶜ := fun hm ↦
      (Complex.exteriorConformalInv_bijOn_compl_closedBall hD₂).mapsTo hwinv
        (closure_mono hsub hm)
    exact ⟨hwinv, hD1, by simpa [mem_closedBall_zero_iff] using
      (Complex.exteriorConformalMap_bijOn_compl_closure hD₁).mapsTo hD1⟩
  have hf_sdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}) := fun w hw ↦ by
    have hw0 : w ≠ 0 := by simpa using hw.2
    obtain ⟨hwinv, hD1, hφ1_gt⟩ := hmap w hw
    have hne : φ₁ (ψ₂ w⁻¹) ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hφ1_gt])
    have hc : DifferentiableWithinAt ℂ (fun y ↦ (φ₁ (ψ₂ y⁻¹))⁻¹)
        (Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}) w :=
      ((((Complex.exteriorConformalMap_differentiableOn hD₁).differentiableAt
          (isClosed_closure.isOpen_compl.mem_nhds hD1)).comp _
        ((Complex.exteriorConformalInv_differentiableOn hD₂).differentiableAt
          (isClosed_closedBall.isOpen_compl.mem_nhds hwinv))).comp w
        (differentiableAt_inv hw0)).inv hne |>.differentiableWithinAt
    exact hc.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (isClosed_singleton.isOpen_compl.mem_nhds hw0)]
        with y hy using ite_false_of (by simpa using hy)) (ite_false_of hw0)
  have hf_cont0 : ContinuousAt f 0 := by
    obtain ⟨a, ha_pos, ha_lim⟩ := Complex.exteriorConformalInv_tendsto_div_id hD₂
    obtain ⟨c, hc_pos, hc_lim⟩ := Complex.exteriorConformalMap_tendsto_div_id hD₁
    have hc : Tendsto (fun w : ℂ ↦ (φ₁ (ψ₂ w⁻¹))⁻¹) (𝓝[≠] 0) (𝓝 0) :=
      Filter.tendsto_inv₀_cobounded.comp ((tendsto_cobounded_of_tendsto_div_id hc_pos hc_lim).comp
        ((tendsto_cobounded_of_tendsto_div_id ha_pos ha_lim).comp Filter.tendsto_inv₀_nhdsNE_zero))
    refine continuousWithinAt_compl_self.mp ?_
    rw [ContinuousWithinAt, show f 0 = 0 by simp [f]]
    exact hc.congr'
      (by filter_upwards [self_mem_nhdsWithin] with w hw; exact (ite_false_of hw).symm)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mp ⟨hf_sdiff, hf_cont0⟩
  have hf_maps : Set.MapsTo f (Metric.ball (0 : ℂ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    fun w hw ↦ by
      rw [mem_closedBall_zero_iff]; by_cases hw0 : w = 0
      · simp [f, hw0]
      · obtain ⟨_, _, hφ1_gt⟩ := hmap w ⟨hw, by simpa using hw0⟩
        rw [show f w = (φ₁ (ψ₂ w⁻¹))⁻¹ from ite_false_of hw0, norm_inv]
        exact inv_le_one_iff₀.mpr (Or.inr hφ1_gt.le)
  have hφ2_mem : 1 < ‖φ₂ z‖ := by
    simpa [mem_closedBall_zero_iff] using
      (Complex.exteriorConformalMap_bijOn_compl_closure hD₂).mapsTo hz
  have hφ2_ne : φ₂ z ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hφ2_mem])
  have hsch := Complex.norm_le_norm_of_mapsTo_ball hf_diff hf_maps (by simp [f])
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hφ2_mem : ‖(φ₂ z)⁻¹‖ < 1)
  have hfeq : f (φ₂ z)⁻¹ = (φ₁ z)⁻¹ := by
    dsimp [f, φ₂, ψ₂]; rw [ite_false_of (inv_ne_zero hφ2_ne), inv_inv,
      (Complex.exteriorConformalInv_leftInvOn hD₂) (compl_subset_compl.mpr subset_closure hz)]
  rw [hfeq, norm_inv, norm_inv] at hsch
  have hφ1_gt : 1 < ‖φ₁ z‖ := by
    simpa [mem_closedBall_zero_iff] using
      (Complex.exteriorConformalMap_bijOn_compl_closure hD₁).mapsTo
        (fun hm ↦ hz (closure_mono hsub hm))
  exact (inv_le_inv₀ (by linarith only [hφ1_gt]) (by linarith only [hφ2_mem])).mp hsch

private lemma harmonicOnNhd_log_norm_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ U, f z ≠ 0) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖f z‖) U := fun z hz ↦
  ((hf.analyticOnNhd hU) z hz).harmonicAt_log_norm (hne z hz)

/-- Uniform domain-dependent radii and exterior conformal bounds for `midCollarDomain U τ 0`
and `collarDomain U τ 0` when `collarRadius τ 0 < riemannExtRadius U / 2`. -/
theorem exterior_log_norm_collar_bounds {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U) :
    ∃ (r_in R_out c₀ A_max : ℝ),
      0 < r_in ∧ 1 < R_out ∧ 0 < c₀ ∧ 1 ≤ A_max ∧
      (∀ (α : ℝ) (τ : ℕ → ℝ), IsAdmissibleScaleSeq α τ →
        collarRadius τ 0 < riemannExtRadius U / 2 →
        Metric.ball (0 : ℂ) r_in ⊆ U ∧
        closure (collarDomain U τ 0) ⊆ Metric.ball (0 : ℂ) R_out ∧
        domainOuterRadius U τ ≤ A_max ∧
        (∀ z ∈ (closure (midCollarDomain U τ 0))ᶜ,
          ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) z‖ ≤ ‖z‖ / r_in) ∧
        (∀ z : ℂ, R_out ≤ ‖z‖ → z ∈ (closure (midCollarDomain U τ 0))ᶜ ∧
          ‖z‖ / R_out ≤ ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) z‖) ∧
        (∀ z ∈ frontier (collarDomain U τ 0),
          c₀ * collarRadius τ 0 ≤
            Real.log ‖Complex.exteriorConformalMap (midCollarDomain U τ 0) z‖)) := by
  have hUs := (isNormalizedAnalyticDomain_iff U).1 hU
  obtain ⟨r_in, hr_in_pos, hr_in_sub⟩ := Metric.isOpen_iff.mp hUs.1 (0 : ℂ) hUs.2.2.2.2
  let ρ_ext := riemannExtRadius U; have hρ_pos : 0 < ρ_ext := riemannExtRadius_pos hU
  let U_mid := riemannMapExt U '' Metric.ball (0 : ℂ) (1 + ρ_ext / 2)
  let W_ext := riemannMapExt U '' Metric.ball (0 : ℂ) (1 + ρ_ext)
  have hU_mid_jd := isJordanDomain_image_riemannMapExt_ball hU (r := 1 + ρ_ext / 2)
    ⟨by linarith, by linarith⟩
  have hW_open := isOpen_image_riemannMapExt_ball hU (r := 1 + ρ_ext) ⟨by linarith, by linarith⟩
  have hW_cl : closure W_ext = riemannMapExt U '' Metric.closedBall (0 : ℂ) (1 + ρ_ext) :=
    closure_image_riemannMapExt_ball hU ⟨by linarith, by linarith⟩
  have hW_fr : frontier W_ext = riemannMapExt U '' Metric.sphere (0 : ℂ) (1 + ρ_ext) :=
    frontier_image_riemannMapExt_ball hU ⟨by linarith, by linarith⟩
  have hW_cpt : IsCompact (closure W_ext) := hW_cl ▸
    (isCompact_closedBall (0 : ℂ) (1 + ρ_ext)).image_of_continuousOn
      ((differentiableOn_riemannMapExt hU).continuousOn.mono (closedBall_subset_ball (by linarith)))
  have hW_fr_ne : (frontier W_ext).Nonempty := by
    rw [hW_fr]; refine ⟨riemannMapExt U (1 + ρ_ext : ℝ), mem_image_of_mem _ ?_⟩
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hW_fr_compl : frontier W_ext ⊆ (closure U_mid)ᶜ := by
    rw [hW_fr, closure_image_riemannMapExt_ball hU ⟨by linarith, by linarith⟩]
    rintro _ ⟨w, hw, rfl⟩ ⟨ξ, hξ, heq⟩
    have hweq := injOn_riemannMapExt hU (closedBall_subset_ball (by linarith) hξ)
      (mem_ball_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp hw]; linarith)) heq
    rw [hweq, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp hw] at hξ; linarith
  let φ_mid := Complex.exteriorConformalMap U_mid
  have hφ_mid_gt : ∀ z ∈ frontier W_ext, 1 < ‖φ_mid z‖ := fun z hz ↦ by
    simpa [mem_closedBall_zero_iff] using
      (Complex.exteriorConformalMap_bijOn_compl_closure hU_mid_jd).mapsTo (hW_fr_compl hz)
  obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
    (hW_cpt.of_isClosed_subset isClosed_frontier frontier_subset_closure).exists_isMinOn hW_fr_ne
      (ContinuousOn.log ((Complex.exteriorConformalMap_continuousOn hU_mid_jd).mono
        (hW_fr_compl.trans (compl_subset_compl.mpr subset_closure))).norm
        fun z hz ↦ by linarith [hφ_mid_gt z hz])
  let m₀ := Real.log ‖φ_mid z_min‖
  have hm₀_pos : 0 < m₀ := Real.log_pos (hφ_mid_gt z_min hz_min_mem)
  obtain ⟨R₀, hR₀⟩ := hW_cpt.isBounded.subset_ball (0 : ℂ)
  let R₁ := max 1 R₀; have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  let R_out := max 2 (R₁ + 1); let A_max := Metric.diam (closure W_ext) + 1
  let c₀ := m₀ / (8 * Real.log (1 + ρ_ext))
  refine ⟨r_in, R_out, c₀, A_max, hr_in_pos, by dsimp [R_out]; linarith [le_max_left 2 (R₁ + 1)],
    div_pos hm₀_pos (mul_pos (by norm_num) (Real.log_pos (by linarith))),
    by dsimp [A_max]; linarith [Metric.diam_nonneg (s := closure W_ext)], ?_⟩
  intro α τ hτ hρ₀; have hρ_ext : collarRadius τ 0 < ρ_ext := hρ₀.trans (half_lt_self hρ_pos)
  let V₁ := midCollarDomain U τ 0; let U₀ := collarDomain U τ 0
  have hV₁_jd := isJordanDomain_midCollarDomain hU hτ hρ_ext
  have hV₁_sub_U_mid : V₁ ⊆ U_mid := by
    dsimp [V₁]; rw [midCollarDomain_apply]
    exact image_mono (ball_subset_ball (by linarith [(midRadius_bounds hτ 0).2]))
  have hU₀_cl_sub_W : closure U₀ ⊆ W_ext :=
    closure_collarDomain hU hτ hρ_ext 0 ▸ image_mono (closedBall_subset_ball (by linarith))
  have hV₁_cl_sub_W : closure V₁ ⊆ W_ext :=
    (closure_mono (midCollarDomain_subset_collarDomain hτ 0)).trans hU₀_cl_sub_W
  have hW_ball1 : closure W_ext ⊆ Metric.ball (0 : ℂ) R₁ :=
    hR₀.trans (ball_subset_ball (le_max_right 1 R₀))
  have hW_ball : closure W_ext ⊆ Metric.ball (0 : ℂ) R_out :=
    hW_ball1.trans (ball_subset_ball (by dsimp [R_out]; linarith [le_max_right 2 (R₁ + 1)]))
  refine ⟨hr_in_sub, hU₀_cl_sub_W.trans (subset_closure.trans hW_ball), ?_, ?_, ?_, ?_⟩
  · rw [domainOuterRadius_apply]
    linarith [Metric.diam_mono (subset_closure.trans (hU₀_cl_sub_W.trans subset_closure))
      hW_cpt.isBounded]
  · intro z hz
    have hball_jd := TauCeti.isJordanDomain_ball (0 : ℂ) hr_in_pos
    have hball_sub : Metric.ball (0 : ℂ) r_in ⊆ V₁ := hr_in_sub.trans
      ((subset_collarDomain hU hτ 1).trans (collarDomain_succ_subset_midCollarDomain hτ 0))
    have hmono := exteriorConformalMap_norm_mono hball_jd hV₁_jd hball_sub hz
    rwa [← Complex.eqOn_exteriorConformalMap hball_jd (isNormalizedExteriorConformal_div_const
      hr_in_pos) (fun hm ↦ hz (closure_mono hball_sub (subset_closure hm))),
      norm_div, Complex.norm_real, Real.norm_of_nonneg hr_in_pos.le] at hmono
  · intro z hz
    have hR₁_lt : R₁ < ‖z‖ := by linarith [show R₁ + 1 ≤ R_out from le_max_right 2 (R₁ + 1)]
    refine ⟨fun hm ↦
      by linarith [mem_ball_zero_iff.mp (hW_ball1 (subset_closure (hV₁_cl_sub_W hm)))], ?_⟩
    have hR₁_jd := TauCeti.isJordanDomain_ball (0 : ℂ) hR₁_pos
    have hz_compl_R₁ : z ∈ (closure (Metric.ball (0 : ℂ) R₁))ᶜ := by
      rw [closure_ball (0 : ℂ) hR₁_pos.ne']; simpa [mem_closedBall_zero_iff, not_le] using hR₁_lt
    have hmono := exteriorConformalMap_norm_mono hV₁_jd hR₁_jd
      ((subset_closure.trans hV₁_cl_sub_W).trans (subset_closure.trans hW_ball1)) hz_compl_R₁
    rw [← Complex.eqOn_exteriorConformalMap hR₁_jd (isNormalizedExteriorConformal_div_const
      hR₁_pos) (fun hm ↦ hz_compl_R₁ (subset_closure hm)),
      norm_div, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le] at hmono
    exact (div_le_div_of_nonneg_left (norm_nonneg z) hR₁_pos
      (by dsimp [R_out]; linarith [le_max_right 2 (R₁ + 1)])).trans hmono
  · intro z hz
    let G₀ := W_ext \ closure V₁; have hG₀_open : IsOpen G₀ := hW_open.sdiff isClosed_closure
    have hG₀_cl_sub : closure G₀ ⊆ closure W_ext \ V₁ :=
      subset_sdiff.mpr ⟨closure_mono sdiff_subset, disjoint_right.mpr fun w hwV hwG ↦ by
        obtain ⟨_, hy1, hyG⟩ := mem_closure_iff_nhds.mp hwG V₁
          ((isOpen_midCollarDomain hU hτ hρ_ext 0).mem_nhds hwV)
        exact hyG.2 (subset_closure hy1)⟩
    have hG₀_fr_sub : frontier G₀ ⊆ frontier W_ext ∪ frontier V₁ := fun ζ hζ ↦ by
      by_cases hζW : ζ ∈ W_ext
      · exact Or.inr ⟨by_contra fun hnc ↦ hζ.2 (by rw [hG₀_open.interior_eq]; exact ⟨hζW, hnc⟩),
          fun hm ↦ (hG₀_cl_sub hζ.1).2 (interior_subset hm)⟩
      · exact Or.inl ⟨(hG₀_cl_sub hζ.1).1, fun hm ↦ hζW (by rwa [hW_open.interior_eq] at hm)⟩
    let r₀ := midRadius τ 0
    have hr₀_gt1 : 1 < r₀ := by
      dsimp [r₀]; linarith [(midRadius_bounds hτ 0).1, collarRadius_pos hτ 1]
    have hr₀_lt_ext : r₀ < 1 + ρ_ext := by
      dsimp [r₀]; linarith [(midRadius_bounds hτ 0).2, hρ₀, hρ_ext]
    have hden_pos : 0 < Real.log ((1 + ρ_ext) / r₀) :=
      Real.log_pos ((one_lt_div (by linarith)).mpr hr₀_lt_ext)
    let φ₂ := Complex.exteriorConformalMap V₁
    let u_bar : ℂ → ℝ := fun ζ ↦
      m₀ * ((Real.log ‖riemannMapInv U ζ‖ - Real.log r₀) / Real.log ((1 + ρ_ext) / r₀))
    have hG₀_sub_ext : closure G₀ ⊆ riemannMapExt U '' Metric.ball (0 : ℂ) (1 + 2 * ρ_ext) :=
      (hG₀_cl_sub.trans sdiff_subset).trans
        (hW_cl ▸ image_mono (closedBall_subset_ball (by linarith)))
    have hinv_ne : ∀ ζ ∈ closure G₀, riemannMapInv U ζ ≠ 0 := fun ζ hζ ↦ by
      obtain ⟨ξ, hξ, rfl⟩ := hW_cl ▸ (hG₀_cl_sub hζ).1
      have hge : r₀ ≤ ‖ξ‖ := by
        by_contra! hlt
        refine (hG₀_cl_sub hζ).2 ?_
        dsimp [V₁]; rw [midCollarDomain_apply]
        exact mem_image_of_mem _ (mem_ball_zero_iff.mpr hlt)
      rw [riemannMapInv_leftInv hU (closedBall_subset_ball (by linarith) hξ)]
      exact norm_ne_zero_iff.mp (by linarith)
    have hφ₂_ne_cl : ∀ ζ ∈ closure G₀, φ₂ ζ ≠ 0 := fun ζ hζ ↦ by
      have h1 := (Complex.exteriorConformalMap_bijOn_compl hV₁_jd).mapsTo (hG₀_cl_sub hζ).2
      simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at h1
      exact norm_ne_zero_iff.mp (by linarith)
    have h_u_harm : InnerProductSpace.HarmonicOnNhd u_bar G₀ := by
      have hsm := ((harmonicOnNhd_log_norm_of_differentiableOn hG₀_open
        ((differentiableOn_riemannMapInv hU).mono (subset_closure.trans hG₀_sub_ext))
        fun ζ hζ ↦ hinv_ne ζ (subset_closure hζ)).sub
          (InnerProductSpace.harmonicOnNhd_const (Real.log r₀))).const_smul
            (c := (m₀ / Real.log ((1 + ρ_ext) / r₀) : ℝ))
      convert hsm using 1; ext ζ; simp [u_bar, smul_eq_mul]; ring
    have h_u_cont : ContinuousOn u_bar (closure G₀) := continuousOn_const.mul
      (((ContinuousOn.log ((differentiableOn_riemannMapInv hU).continuousOn.mono
          hG₀_sub_ext).norm fun ζ hζ ↦ norm_ne_zero_iff.mpr (hinv_ne ζ hζ)).sub
        continuousOn_const).div_const _)
    have h_h_harm : InnerProductSpace.HarmonicOnNhd (fun ζ ↦ Real.log ‖φ₂ ζ‖) G₀ :=
      harmonicOnNhd_log_norm_of_differentiableOn hG₀_open
        ((Complex.exteriorConformalMap_differentiableOn hV₁_jd).mono fun _ h ↦ h.2)
        fun ζ hζ ↦ hφ₂_ne_cl ζ (subset_closure hζ)
    have h_h_cont : ContinuousOn (fun ζ ↦ Real.log ‖φ₂ ζ‖) (closure G₀) :=
      ContinuousOn.log ((Complex.exteriorConformalMap_continuousOn hV₁_jd).mono
        fun ζ hζ ↦ (hG₀_cl_sub hζ).2).norm fun ζ hζ ↦ norm_ne_zero_iff.mpr (hφ₂_ne_cl ζ hζ)
    have hle_fr : ∀ ζ ∈ frontier G₀, u_bar ζ ≤ Real.log ‖φ₂ ζ‖ := fun ζ hζ ↦ by
      rcases hG₀_fr_sub hζ with hW_mem | hV_mem
      · obtain ⟨ξ, hξ, rfl⟩ := hW_fr ▸ hW_mem
        have hinv_eq : ‖riemannMapInv U (riemannMapExt U ξ)‖ = 1 + ρ_ext := by
          rw [riemannMapInv_leftInv hU (mem_ball_zero_iff.mpr
            (by rw [mem_sphere_zero_iff_norm.mp hξ]; linarith)), mem_sphere_zero_iff_norm.mp hξ]
        have hu_eq : u_bar (riemannMapExt U ξ) = m₀ := by
          dsimp [u_bar]; rw [hinv_eq, ← Real.log_div (by linarith) (by linarith),
            div_self hden_pos.ne', mul_one]
        exact hu_eq ▸ (hz_min hW_mem).trans (Real.log_le_log (by linarith [hφ_mid_gt _ hW_mem])
          (exteriorConformalMap_norm_mono hV₁_jd hU_mid_jd hV₁_sub_U_mid (hW_fr_compl hW_mem)))
      · obtain ⟨ξ, hξ, rfl⟩ := frontier_midCollarDomain hU hτ hρ_ext 0 ▸ hV_mem
        have hinv_eq : ‖riemannMapInv U (riemannMapExt U ξ)‖ = r₀ := by
          rw [riemannMapInv_leftInv hU (mem_ball_zero_iff.mpr (by
            rw [mem_sphere_zero_iff_norm.mp hξ]; linarith [(midRadius_bounds hτ 0).2, hρ_ext])),
            mem_sphere_zero_iff_norm.mp hξ]
        have hφ2_norm : ‖φ₂ (riemannMapExt U ξ)‖ = 1 := mem_sphere_zero_iff_norm.mp
          ((Complex.exteriorConformalMap_bijOn_frontier hV₁_jd).mapsTo hV_mem)
        dsimp [u_bar]; rw [hinv_eq, hφ2_norm]; simp
    have hle_cl := h_u_harm.subharmonicOn.le_of_le_frontier hG₀_open
      (hW_cpt.isBounded.subset (sdiff_subset.trans subset_closure))
      h_u_cont h_h_harm h_h_cont hle_fr
    obtain ⟨ξ, hξ, rfl⟩ := frontier_collarDomain hU hτ hρ_ext 0 ▸ hz
    have hξ_norm : ‖ξ‖ = 1 + collarRadius τ 0 := mem_sphere_zero_iff_norm.mp hξ
    have hξ_b : ξ ∈ Metric.ball (0 : ℂ) (1 + 2 * ρ_ext) :=
      mem_ball_zero_iff.mpr (by linarith [hρ_ext])
    have hz_G₀ : riemannMapExt U ξ ∈ G₀ := by
      refine ⟨mem_image_of_mem _ (mem_ball_zero_iff.mpr (by linarith)), ?_⟩
      dsimp [V₁]; rw [closure_midCollarDomain hU hτ hρ_ext 0]; rintro ⟨η, hη, heq⟩
      have heq_w := injOn_riemannMapExt hU
        (closedBall_subset_ball (by linarith [(midRadius_bounds hτ 0).2, hρ_ext]) hη) hξ_b heq
      rw [heq_w, mem_closedBall_zero_iff, hξ_norm] at hη; linarith [(midRadius_bounds hτ 0).2]
    have hρ₀_pos := collarRadius_pos hτ 0; have h1ρ₀_pos : 0 < 1 + collarRadius τ 0 := by linarith
    have hlog_num : collarRadius τ 0 / 8 ≤ Real.log ((1 + collarRadius τ 0) / r₀) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h1ρ₀_pos (by linarith : 0 < r₀))
      rw [inv_div, show 1 - r₀ / (1 + collarRadius τ 0) =
        (1 + collarRadius τ 0 - r₀) / (1 + collarRadius τ 0) by field_simp [h1ρ₀_pos.ne']] at h1
      have hdiff : collarRadius τ 0 / 4 ≤ 1 + collarRadius τ 0 - r₀ := by
        dsimp [r₀]; rw [midRadius_apply]; linarith [collarRadius_succ_le_half hτ 0]
      exact le_trans ((div_le_div_iff₀ (by norm_num) h1ρ₀_pos).mpr
        (by nlinarith only [hdiff, collarRadius_lt_one hτ 0, hρ₀_pos])) h1
    have hden_le : Real.log ((1 + ρ_ext) / r₀) ≤ Real.log (1 + ρ_ext) := by
      rw [Real.log_div (by linarith) (by linarith)]; linarith [Real.log_pos hr₀_gt1]
    have hinv_z : ‖riemannMapInv U (riemannMapExt U ξ)‖ = 1 + collarRadius τ 0 := by
      rw [riemannMapInv_leftInv hU hξ_b]; exact hξ_norm
    have hfrac : collarRadius τ 0 / (8 * Real.log (1 + ρ_ext)) ≤
        Real.log ((1 + collarRadius τ 0) / r₀) / Real.log ((1 + ρ_ext) / r₀) :=
      calc collarRadius τ 0 / (8 * Real.log (1 + ρ_ext))
          = (collarRadius τ 0 / 8) / Real.log (1 + ρ_ext) := by ring
        _ ≤ Real.log ((1 + collarRadius τ 0) / r₀) / Real.log (1 + ρ_ext) :=
            div_le_div_of_nonneg_right hlog_num (Real.log_pos (by linarith)).le
        _ ≤ Real.log ((1 + collarRadius τ 0) / r₀) / Real.log ((1 + ρ_ext) / r₀) :=
            div_le_div_of_nonneg_left (by linarith) hden_pos hden_le
    have hu_eq : u_bar (riemannMapExt U ξ) =
        m₀ * (Real.log ((1 + collarRadius τ 0) / r₀) / Real.log ((1 + ρ_ext) / r₀)) := by
      dsimp [u_bar]; rw [hinv_z, ← Real.log_div h1ρ₀_pos.ne' (by linarith)]
    exact ((mul_le_mul_of_nonneg_left hfrac hm₀_pos.le).trans_eq' (by dsimp [c₀]; ring)).trans
      (hu_eq ▸ hle_cl _ (subset_closure hz_G₀))

/-! ### 2. Elementary Analytic, Laplacian, and Collar Thickening Helpers -/

/-- If `x : EReal` is not `⊥` and `x ≤ (M : EReal)`, then `x.toReal ≤ M`. -/
theorem ereal_toReal_le_of_le_coe {x : EReal} {M : ℝ} (hbot : x ≠ ⊥)
    (hle : x ≤ (M : EReal)) : x.toReal ≤ M := by
  have htop : x ≠ ⊤ := (hle.trans_lt (EReal.coe_lt_top M)).ne
  rwa [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]

/-- Elementary real logarithm power bound `Real.log x ≤ x ^ p / p` for `0 < x` and `0 < p`. -/
theorem real_log_le_rpow_div {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    Real.log x ≤ x ^ p / p := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)
  rw [Real.log_rpow hx] at h; exact (le_div_iff₀' hp).mpr (by linarith)

/-- Polynomial-to-exponential bound `x ^ n ≤ n! * Real.exp x` for `0 ≤ x`. -/
theorem real_pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n ≤ (Nat.factorial n : ℝ) * Real.exp x := by
  have hterm : x ^ n / (Nat.factorial n : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), x ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ x ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp
    (hterm.trans (Real.sum_le_exp_of_nonneg hx (n + 1)))

/-- Local congruence for the planar Laplacian under `f =ᶠ[𝓝 z] g`. -/
theorem laplacian_congr_nhds {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) : Δ f z = Δ g z := by
  have hfd : fderiv ℝ f =ᶠ[𝓝 z] fderiv ℝ g :=
    h.eventuallyEq_nhds.mono fun _ hw ↦ Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hw
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, hfd.fderiv_eq]

/-- `C²` regularity and explicit Laplacian formula for `w ↦ τ₁ * (‖w‖ - A_U) ^ α` on
`{w | A_U < ‖w‖}`. -/
theorem rpow_sub_laplacian_eq {α A_U τ₁ : ℝ} (hA : 0 < A_U) {z : ℂ} (hz : A_U < ‖z‖) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ τ₁ * (‖w‖ - A_U) ^ α) z ∧
      Δ (fun w : ℂ ↦ τ₁ * (‖w‖ - A_U) ^ α) z =
        τ₁ * α * (‖z‖ - A_U) ^ (α - 2) * (α - A_U / ‖z‖) := by
  let h : ℝ → ℝ := fun r ↦ τ₁ * (r - A_U) ^ α
  have hh_c2 : ∀ r : ℝ, A_U < r → ContDiffAt ℝ 2 h r := fun r hr ↦
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne (by linarith : r - A_U ≠ 0)).comp r
      (contDiffAt_id.sub contDiffAt_const))
  have hh_d1 : ∀ r : ℝ, A_U < r → deriv h r = τ₁ * α * (r - A_U) ^ (α - 1) := fun r hr ↦ by
    have hd := ((hasDerivAt_id' r).sub_const A_U).rpow_const (p := α) (Or.inl (by linarith))
    change deriv (fun t : ℝ ↦ τ₁ * (t - A_U) ^ α) r = _; rw [(hd.const_mul τ₁).deriv]; ring
  have hh_d2 : ∀ r : ℝ, A_U < r →
      deriv (deriv h) r = τ₁ * α * (α - 1) * (r - A_U) ^ (α - 2) := fun r hr ↦ by
    have hev : deriv h =ᶠ[𝓝 r] fun t : ℝ ↦ τ₁ * α * (t - A_U) ^ (α - 1) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr) fun t ht ↦ hh_d1 t ht
    rw [hev.deriv_eq, (((hasDerivAt_id' r).sub_const A_U).rpow_const (p := α - 1)
      (Or.inl (by linarith)) |>.const_mul (τ₁ * α)).deriv, show α - 1 - 1 = α - 2 by ring]; ring
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  refine ⟨(hh_c2 ‖z‖ hz).comp z (contDiffAt_norm ℝ hz_ne), ?_⟩
  rw [Complex.laplacian_comp_norm_complex_eq (hh_c2 ‖z‖ hz) hz_ne, hh_d2 ‖z‖ hz, hh_d1 ‖z‖ hz,
    show (‖z‖ - A_U) ^ (α - 1) = (‖z‖ - A_U) ^ (α - 2) * (‖z‖ - A_U) by
      rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add (sub_pos.mpr hz), Real.rpow_one]]
  have hzn : ‖z‖ ≠ 0 := by linarith
  field_simp [hzn]; ring

/-- Explicit threshold `expThresh M c p k` guaranteeing `M * τ ^ k ≤ Real.exp (c * τ ^ p)` for
all `τ ≥ 1` above `expThresh M c p k`. -/
noncomputable def expThresh (M c p : ℝ) (k : ℕ) : ℝ :=
  ((2 / c) * max 0 (Real.log (M * (Nat.factorial (Nat.ceil ((k : ℝ) / p) + 1) : ℝ) /
    (c / 2) ^ (Nat.ceil ((k : ℝ) / p) + 1)))) ^ (1 / p)

/-- Unapplied definitional equation for `expThresh`. -/
theorem expThresh_def :
    expThresh = fun (M c p : ℝ) (k : ℕ) ↦
      ((2 / c) * max 0 (Real.log (M * (Nat.factorial (Nat.ceil ((k : ℝ) / p) + 1) : ℝ) /
        (c / 2) ^ (Nat.ceil ((k : ℝ) / p) + 1)))) ^ (1 / p) := by rfl

/-- Applied definitional equation for `expThresh`. -/
@[simp]
theorem expThresh_apply (M c p : ℝ) (k : ℕ) :
    expThresh M c p k =
      ((2 / c) * max 0 (Real.log (M * (Nat.factorial (Nat.ceil ((k : ℝ) / p) + 1) : ℝ) /
        (c / 2) ^ (Nat.ceil ((k : ℝ) / p) + 1)))) ^ (1 / p) := by rfl

/-- Exponential domination `M * τ ^ k ≤ Real.exp (c * τ ^ p)` whenever `1 ≤ τ` and
`expThresh M c p k ≤ τ`. -/
theorem mul_pow_le_exp_mul_rpow {M c p τ : ℝ} {k : ℕ}
    (hM : 0 < M) (hc : 0 < c) (hp : 0 < p) (hτ1 : 1 ≤ τ) (hT : expThresh M c p k ≤ τ) :
    M * τ ^ k ≤ Real.exp (c * τ ^ p) := by
  let n : ℕ := Nat.ceil ((k : ℝ) / p) + 1
  have hkn : (k : ℝ) ≤ p * (n : ℝ) := (div_le_iff₀' hp).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hτ_le : τ ^ k ≤ (τ ^ p) ^ n := by
    calc τ ^ k = τ ^ (k : ℝ) := (Real.rpow_natCast τ k).symm
      _ ≤ τ ^ (p * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le hτ1 hkn
      _ = (τ ^ p) ^ n := by rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
  have hfact := real_pow_le_factorial_mul_exp (show 0 ≤ (c / 2) * τ ^ p by positivity) n
  have hpow_le : (τ ^ p) ^ n ≤
      ((Nat.factorial n : ℝ) / (c / 2) ^ n) * Real.exp ((c / 2) * τ ^ p) := by
    rw [mul_pow] at hfact; rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; linarith
  let A : ℝ := M * (Nat.factorial n : ℝ) / (c / 2) ^ n
  have hA_pos : 0 < A := by positivity
  have hbase_nn : 0 ≤ (2 / c) * max 0 (Real.log A) := mul_nonneg (by positivity) (le_max_left _ _)
  rw [expThresh_apply] at hT
  have hT_pow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hT hp.le
  rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hp.ne', Real.rpow_one] at hT_pow
  have hA_le : A ≤ Real.exp ((c / 2) * τ ^ p) := by
    have h2c : (2 / c) * Real.log A ≤ τ ^ p :=
      (mul_le_mul_of_nonneg_left (le_max_right 0 (Real.log A)) (by positivity)).trans hT_pow
    exact (Real.exp_log hA_pos) ▸ Real.exp_le_exp.mpr
      (((le_div_iff₀' (by positivity : 0 < 2 / c)).mpr h2c).trans_eq (by field_simp [hc.ne']))
  calc M * τ ^ k ≤ M * (τ ^ p) ^ n := mul_le_mul_of_nonneg_left hτ_le hM.le
    _ ≤ A * Real.exp ((c / 2) * τ ^ p) := by
        simpa [A, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hpow_le hM.le
    _ ≤ Real.exp ((c / 2) * τ ^ p) * Real.exp ((c / 2) * τ ^ p) :=
        mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le
    _ = Real.exp (c * τ ^ p) := by rw [← Real.exp_add]; congr 1; ring

/-- Quantitative bounds on the harmonic gluing weights `C₁` and `C₂` and on
`C₂ * Real.log (τ 1 / (2 * r_in))`. -/
theorem glued_C₁_C₂_bounds {α : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1) {τ : ℕ → ℝ}
    (hτ : IsAdmissibleScaleSeq α τ) {r_in c₀ B p τ_pow : ℝ}
    (hr_in : 0 < r_in) (hc₀ : 0 < c₀) (hB : 0 ≤ B) (hτ_pow : 0 ≤ τ_pow)
    (hτ1_in : 2 * r_in ≤ τ 1) (_hp_val : τ_pow = τ 1 ^ p) :
    let r_tilde := 1 + (3 * collarRadius τ 1 + collarRadius τ 0) / 4
    let C₁ := 3 * τ_pow / Real.log (r_tilde / (1 + collarRadius τ 1))
    let C₂ := max ((3 / (2 * c₀)) * C₁) B
    0 < Real.log (r_tilde / (1 + collarRadius τ 1)) ∧ C₁ ≤ 48 * τ_pow * Real.log (τ 1) ∧
    C₂ * Real.log (τ 1 / (2 * r_in)) ≤
      ((72 / c₀) * Real.log (τ 1) ^ 2 +
        (72 / c₀) * |Real.log (2 * r_in)| * Real.log (τ 1)) * τ_pow +
        B * (Real.log (τ 1) + |Real.log (2 * r_in)|) := by
  intro r_tilde C₁ C₂
  have h1_lt_rt : 1 + collarRadius τ 1 < r_tilde := by
    dsimp [r_tilde]; linarith [collarRadius_succ_le_half hτ 0, collarRadius_pos hτ 0]
  have hr_pos : 0 < r_tilde := by
    dsimp [r_tilde]; linarith [collarRadius_pos hτ 0, collarRadius_pos hτ 1]
  have hden1_pos : 0 < 1 + collarRadius τ 1 := by linarith [collarRadius_pos hτ 1]
  have hden_pos : 0 < Real.log (r_tilde / (1 + collarRadius τ 1)) :=
    Real.log_pos ((one_lt_div hden1_pos).mpr h1_lt_rt)
  have hlog_den_lb : collarRadius τ 0 / 16 ≤ Real.log (r_tilde / (1 + collarRadius τ 1)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hr_pos hden1_pos)
    have hr_lt2 : r_tilde < 2 := by
      dsimp [r_tilde]; linarith [collarRadius_lt_one hτ 0, collarRadius_lt_one hτ 1]
    have hdiff : collarRadius τ 0 / 8 ≤ r_tilde - (1 + collarRadius τ 1) := by
      dsimp [r_tilde]; linarith [collarRadius_succ_le_half hτ 0]
    rw [inv_div, show 1 - (1 + collarRadius τ 1) / r_tilde =
      (r_tilde - (1 + collarRadius τ 1)) / r_tilde by field_simp [hr_pos.ne']] at h1
    exact ((div_le_div_iff₀ (by norm_num) hr_pos).mpr
      (by nlinarith only [hdiff, hr_lt2, collarRadius_pos hτ 0])).trans h1
  have hρ₀_inv : 1 / collarRadius τ 0 ≤ Real.log (τ 1) := by
    rw [collarRadius_apply, one_div_one_div]
    exact (Real.log_le_sub_one_of_pos (Real.log_pos (one_lt_tau hτ le_rfl))).trans (by linarith)
  have hC₁_ub : C₁ ≤ 48 * τ_pow * Real.log (τ 1) :=
    ((div_le_div_of_nonneg_left (by positivity) (div_pos (collarRadius_pos hτ 0) (by norm_num))
      hlog_den_lb).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hρ₀_inv (by positivity))
  have hlogτ1_nn : 0 ≤ Real.log (τ 1) := Real.log_nonneg (one_lt_tau hτ le_rfl).le
  have hC₂_ub : C₂ ≤ (72 / c₀) * Real.log (τ 1) * τ_pow + B := by
    have h1 : (3 / (2 * c₀)) * C₁ ≤ (72 / c₀) * Real.log (τ 1) * τ_pow :=
      (mul_le_mul_of_nonneg_left hC₁_ub (by positivity)).trans_eq (by ring)
    exact max_le (by linarith [show 0 ≤ (72 / c₀) * Real.log (τ 1) * τ_pow by positivity])
      (by linarith [show 0 ≤ (72 / c₀) * Real.log (τ 1) * τ_pow by positivity])
  have hlog_split : Real.log (τ 1 / (2 * r_in)) ≤ Real.log (τ 1) + |Real.log (2 * r_in)| := by
    rw [Real.log_div (by linarith) (by positivity)]; linarith [neg_le_abs (Real.log (2 * r_in))]
  refine ⟨hden_pos, hC₁_ub, ?_⟩
  calc C₂ * Real.log (τ 1 / (2 * r_in))
      ≤ ((72 / c₀) * Real.log (τ 1) * τ_pow + B) * (Real.log (τ 1) + |Real.log (2 * r_in)|) :=
        mul_le_mul hC₂_ub hlog_split (Real.log_nonneg ((one_le_div (by positivity)).mpr hτ1_in))
          (by positivity)
    _ = ((72 / c₀) * Real.log (τ 1) ^ 2 +
          (72 / c₀) * |Real.log (2 * r_in)| * Real.log (τ 1)) * τ_pow +
          B * (Real.log (τ 1) + |Real.log (2 * r_in)|) := by ring

/-- Cauchy derivative estimate: if `g` is holomorphic on `closedBall w r` (`0 < r`) and bounded
by `M` on `sphere w r`, then `‖deriv g w‖ ≤ M / r`. -/
theorem norm_deriv_le_div_of_norm_le_sphere {g : ℂ → ℂ} {w : ℂ} {r M : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (Metric.closedBall w r))
    (hbound : ∀ ζ ∈ Metric.sphere w r, ‖g ζ‖ ≤ M) : ‖deriv g w‖ ≤ M / r := by
  have hnorm_int : ‖∮ ζ in C(w, r), (1 / (ζ - w) ^ 2) • g ζ‖ ≤
      2 * Real.pi * r * (M / r ^ 2) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun ζ hζ ↦ ?_
    rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, mem_sphere_iff_norm.mp hζ,
      ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hbound ζ hζ) (sq_nonneg r)
  rw [hg.deriv_eq_smul_circleIntegral hr, smul_eq_mul, norm_mul, norm_mul, Complex.norm_I,
    mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le] at hnorm_int
  exact le_of_mul_le_mul_left (hnorm_int.trans_eq (by field_simp [hr.ne'])) Real.two_pi_pos

/-- Bi-Lipschitz collar thickening inclusion: the `((r₂ - r₁) / domainLipConst U)`-thickening of
`riemannMapExt U '' closedBall 0 r₁` is contained in `riemannMapExt U '' ball 0 r₂`. -/
theorem thickening_image_closedBall_subset {U : Set ℂ} (hU : IsNormalizedAnalyticDomain U)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (hr₂ : r₂ < 1 + riemannExtRadius U) :
    Metric.thickening ((r₂ - r₁) / domainLipConst U)
        (riemannMapExt U '' Metric.closedBall (0 : ℂ) r₁) ⊆
      riemannMapExt U '' Metric.ball (0 : ℂ) r₂ := by
  let δ := (r₂ - r₁) / domainLipConst U; let U_big := riemannMapExt U '' Metric.ball (0 : ℂ) r₂
  have hC_pos : 0 < domainLipConst U := by linarith [two_le_domainLipConst hU]
  have hr₂_mem : r₂ ∈ Set.Ioo (0 : ℝ) (1 + 2 * riemannExtRadius U) :=
    ⟨hr₁.trans h12, by linarith [riemannExtRadius_pos hU]⟩
  have hU_big_open : IsOpen U_big := isOpen_image_riemannMapExt_ball hU hr₂_mem
  intro z hz; obtain ⟨_, ⟨η, hη, rfl⟩, hzy⟩ := Metric.mem_thickening_iff.mp hz; by_contra hz_not
  let line : ℝ → ℂ := fun t ↦ (1 - t) • riemannMapExt U η + t • z
  let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | line t ∉ U_big}
  have hline_cont : Continuous line :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S :=
    (isClosed_Icc.inter (hU_big_open.isClosed_compl.preimage hline_cont)).csInf_mem
      ⟨1, ⟨zero_le_one, le_rfl⟩, fun hm ↦ hz_not (by
        simp only [line, sub_self, zero_smul, one_smul, zero_add] at hm; exact hm)⟩
      ⟨0, fun t ht ↦ ht.1.1⟩
  have ht₀_pos : 0 < t₀ := lt_of_not_ge fun hle ↦
    ((le_antisymm hle ht₀_mem.1.1) ▸ ht₀_mem.2) ⟨η, closedBall_subset_ball h12 hη, by simp [line]⟩
  have hw_cl : line t₀ ∈ closure U_big := by
    have ht_seq : Tendsto (fun n : ℕ ↦ t₀ * ((n : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 t₀) := by
      simpa using tendsto_const_nhds.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
    refine mem_closure_of_tendsto (hline_cont.continuousAt.tendsto.comp ht_seq) ?_
    filter_upwards with n; by_contra hnot
    have hn_lt : t₀ * ((n : ℝ) / ((n : ℝ) + 1)) < t₀ :=
      mul_lt_of_lt_one_right ht₀_pos ((div_lt_one (by positivity)).mpr (by linarith))
    exact hn_lt.not_ge (csInf_le ⟨0, fun t ht ↦ ht.1.1⟩
      ⟨⟨by positivity, hn_lt.le.trans ht₀_mem.1.2⟩, hnot⟩)
  have h_mem_fr : line t₀ ∈ frontier U_big :=
    ⟨hw_cl, fun hm ↦ ht₀_mem.2 (hU_big_open.interior_eq ▸ hm)⟩
  rw [frontier_image_riemannMapExt_ball hU hr₂_mem] at h_mem_fr; obtain ⟨ξ, hξ, hw_eq⟩ := h_mem_fr
  have hbilip := norm_sub_le_domainLipConst_mul_norm_riemannMapExt_sub hU
    (show ξ ∈ Metric.closedBall (0 : ℂ) (1 + riemannExtRadius U) by
      rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp hξ]; exact hr₂.le)
    (closedBall_subset_closedBall (by linarith) hη)
  rw [hw_eq] at hbilip
  have hw_dist : ‖line t₀ - riemannMapExt U η‖ < δ := by
    have hline_eq : line t₀ - riemannMapExt U η = (t₀ : ℂ) * (z - riemannMapExt U η) := by
      simp only [line, Complex.real_smul]; push_cast; ring
    rw [hline_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
    exact (mul_le_mul_of_nonneg_right ht₀_mem.1.2 (norm_nonneg _)).trans_lt
      (by rwa [one_mul, ← dist_eq_norm])
  have hξ_sub : r₂ - r₁ ≤ ‖ξ - η‖ := by
    have htri := norm_sub_norm_le ξ η; rw [mem_sphere_zero_iff_norm.mp hξ] at htri
    linarith [mem_closedBall_zero_iff.mp hη]
  linarith [(mul_lt_mul_of_pos_left hw_dist hC_pos).trans_eq (mul_div_cancel₀ _ hC_pos.ne')]

/-! ### 3. Unit-Disc Domain Witness -/

/-- The unit disc `Metric.ball (0 : ℂ) 1` is a normalized analytic-boundary domain. -/
theorem isNormalizedAnalyticDomain_unitBall :
    IsNormalizedAnalyticDomain (Metric.ball (0 : ℂ) 1) := by
  refine (isNormalizedAnalyticDomain_iff _).2 ⟨isOpen_ball, isBounded_ball,
    (TauCeti.isJordanDomain_ball (0 : ℂ) one_pos).isSimplyConnected, ?_, mem_ball_self one_pos⟩
  rw [frontier_ball (0 : ℂ) one_ne_zero, ← image_id (Metric.sphere (0 : ℂ) 1)]
  exact Complex.isRegularAnalyticCurve_of_circle_image isOpen_univ (subset_univ _)
    differentiableOn_id (fun _ _ _ _ h ↦ h) fun _ _ ↦ by simp

/-- For `U = Metric.ball (0 : ℂ) 1`, the outer enclosure radius satisfies `3 ≤ A_U`. -/
theorem unitBall_domainOuterRadius_ge_three {α : ℝ} {τ : ℕ → ℝ}
    (hτ : IsAdmissibleScaleSeq α τ)
    (hρ : collarRadius τ 0 < riemannExtRadius (Metric.ball (0 : ℂ) 1)) :
    3 ≤ domainOuterRadius (Metric.ball (0 : ℂ) 1) τ := by
  have hU := isNormalizedAnalyticDomain_unitBall
  have hcl : IsCompact (closure (collarDomain (Metric.ball (0 : ℂ) 1) τ 0)) := by
    rw [closure_collarDomain hU hτ hρ 0]
    exact (isCompact_closedBall (0 : ℂ) (1 + collarRadius τ 0)).image_of_continuousOn
      ((differentiableOn_riemannMapExt hU).continuousOn.mono
        (closedBall_subset_ball (by linarith [riemannExtRadius_pos hU])))
  have hdiam : 2 ≤ Metric.diam (collarDomain (Metric.ball (0 : ℂ) 1) τ 0) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ := min (1 / 2) (ε / 2); have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    let z₁ : ℂ := ((1 - δ : ℝ) : ℂ); let z₂ : ℂ := ((-(1 - δ) : ℝ) : ℂ)
    have hz1 : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hz2 : z₂ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith)]
      linarith
    have hd := Metric.dist_le_diam_of_mem (hcl.isBounded.subset subset_closure)
      (subset_collarDomain hU hτ 0 hz1) (subset_collarDomain hU hτ 0 hz2)
    rw [dist_eq_norm, show z₁ - z₂ = ((2 * (1 - δ) : ℝ) : ℂ) by dsimp [z₁, z₂]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hd
    linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  rw [domainOuterRadius_apply]; linarith

end Papers.arxiv_2511_23343
