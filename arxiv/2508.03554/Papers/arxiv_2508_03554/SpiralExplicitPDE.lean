module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cieślak, Piotr Kokocki,
   Przemysław Kosewski, "Uniqueness problem for Prandtl spirals", arXiv:2508.03554,
   https://arxiv.org/abs/2508.03554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03554.SpiralJumpExtraction

import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Converse Distributional PDE Verification and Antiholomorphic Perturbations

This module verifies that strip-holomorphic Prandtl velocity branches satisfying boundary jump
and normal-velocity matching conditions solve the weak divergence-free, weak `μH[1]` spiral curl,
one-sided limit, and `O(|z|)` origin decay conditions on `ℂ`, and proves antiholomorphic
perturbation invariance alongside holomorphic counterexamples under standard Lean axioms.

## Main declarations

* `converse_multi_spiral_pde`, `converse_multi_spiral_velocity_matching`,
  `converse_single_spiral_pde`, `converse_single_spiral_velocity_matching`: converse
  distributional PDE and velocity-matching verification from strip branches.
* `isWeakDivergenceFree_and_curl_zero_of_antiholomorphic`,
  `antiholomorphic_add_preserves_multi_spiral`, `antiholomorphic_add_preserves_single_spiral`:
  perturbation invariance for entire antiholomorphic fields vanishing at `0`.
* `differentiable_conj_starRingEnd_and_map_zero`, `not_isWeakDivergenceFreeOn_add_id`,
  `isWeakDivergenceFreeOn_I_mul_id`, `not_isWeakMultiSpiralCurl_add_I_mul_id`,
  `not_isWeakSingleSpiralCurl_add_I_mul_id`: witnesses separating antiholomorphic perturbations
  from holomorphic (`z ↦ z`, `z ↦ i z`) counterexamples.

## Source correspondence

In `Prandtl_conformal_508.tex` (arXiv:2508.03554v1):

* Section 1: `antiholomorphic_add_preserves_single_spiral`,
  `differentiable_conj_starRingEnd_and_map_zero`, `not_isWeakDivergenceFreeOn_add_id`,
  `isWeakDivergenceFreeOn_I_mul_id`, `not_isWeakSingleSpiralCurl_add_I_mul_id`.
* Sections 3.1, 4–5, 6, 7–8 (`\eqref{curl-form}`, `\eqref{vel_match-m}`):
  `converse_single_spiral_pde`, `converse_single_spiral_velocity_matching`,
  `converse_multi_spiral_pde`, `converse_multi_spiral_velocity_matching`,
  `antiholomorphic_add_preserves_multi_spiral`, `not_isWeakMultiSpiralCurl_add_I_mul_id`.

## Formalization Notes

Remark `\label{poglowne}` (line 215) requires `f` antiholomorphic (`starRingEnd ℂ ∘ f`
holomorphic), not holomorphic; `not_isWeakDivergenceFreeOn_add_id` and
`not_isWeakSingleSpiralCurl_add_I_mul_id` provide compiling counterexamples (`z ↦ z` and
`z ↦ i z`) and `antiholomorphic_add_preserves_single_spiral` proves the repaired statement.
See `README.md#formalization-notes`.
-/

@[expose] public section

open Asymptotics Complex.HadamardThreeLines Filter InnerProductSpace MeasureTheory Metric Set
  TauCeti.Complex.HadamardThreeLines TopologicalSpace Topology
open scoped ContDiff Distributions Gradient InnerProductSpace Interval ENNReal

namespace Papers.arxiv_2508_03554

noncomputable section

/-! ### Converse distributional PDE verification for explicit strip/CKO velocity fields -/

private lemma integrableOn_stripToSpiralMap_grad (a : ℝ) {U : Set ℂ} (hU : MeasurableSet U)
    (hinj : InjOn (stripToSpiralMap a) U) {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) {V : ℂ → ℂ}
    (hint : IntegrableOn (fun z ↦ ⟪∇ φ z, V z⟫_ℝ) (stripToSpiralMap a '' U) volume) :
    IntegrableOn (fun ζ ↦ ⟪∇ (φ ∘ stripToSpiralMap a) ζ,
      V (stripToSpiralMap a ζ) * starRingEnd ℂ (deriv (stripToSpiralMap a) ζ)⟫_ℝ) U volume := by
  let f := stripToSpiralMap a
  let f' : ℂ → ℂ →L[ℝ] ℂ := fun ζ ↦ ((1 : ℂ →L[ℂ] ℂ).smulRight (deriv f ζ)).restrictScalars ℝ
  have hf' : ∀ ζ ∈ U, HasFDerivWithinAt f (f' ζ) U ζ := fun ζ _ ↦
    ((differentiable_stripToSpiralMap a ζ).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  refine ((MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hU hf'
    hinj (fun z ↦ ⟪∇ φ z, V z⟫_ℝ)).mp hint).congr_fun (fun ζ _ ↦ ?_) hU
  have hdet : |(f' ζ).det| = ‖deriv f ζ‖ ^ 2 := by
    rw [ContinuousLinearMap.det_restrictScalars_smulRight_one (deriv f ζ),
      abs_of_nonneg (sq_nonneg _)]
  change |(f' ζ).det| • ⟪∇ φ (f ζ), V (f ζ)⟫_ℝ = _
  rw [hdet, smul_eq_mul]
  have hd_φ := (hφ.differentiable one_ne_zero (f ζ)).hasFDerivAt
  have hd_f : HasFDerivAt f (f' ζ) ζ :=
    (differentiable_stripToSpiralMap a ζ).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hu : f' ζ (V (f ζ) * starRingEnd ℂ (deriv f ζ)) = (‖deriv f ζ‖ ^ 2 : ℝ) • V (f ζ) := by
    change V (f ζ) * starRingEnd ℂ (deriv f ζ) * deriv f ζ = _
    rw [Complex.real_smul, mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, mul_comm]
  have hgr : ∀ (ψ : ℂ → ℝ) (x u : ℂ), ⟪∇ ψ x, u⟫_ℝ = fderiv ℝ ψ x u := fun ψ x u ↦ by
    simp [gradient]
  rw [hgr, hgr, (hd_φ.comp ζ hd_f).fderiv, ContinuousLinearMap.comp_apply, hu, map_smul,
    smul_eq_mul]

private lemma substrip_green_limit {a x_L x_R C : ℝ} (ha : 0 < a) (hx : x_L < x_R)
    {φ : 𝓓((⊤ : Opens ℂ), ℝ)} {B : ℂ → ℂ}
    (hB_cont : ContinuousOn B (verticalClosedStrip x_L x_R))
    (hB_holo : DifferentiableOn ℂ (starRingEnd ℂ ∘ B) (verticalStrip x_L x_R))
    (hB_bound : ∀ x ∈ Icc x_L x_R, ∀ y : ℝ,
      ‖B ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (2 * a * y))
    {c : ℂ} (hG_int : IntegrableOn
      (fun ζ ↦ ⟪∇ ((φ : ℂ → ℝ) ∘ stripToSpiralMap a) ζ, c * B ζ⟫_ℝ)
      (verticalStrip x_L x_R) volume) :
    let Φ : ℂ → ℝ := (φ : ℂ → ℝ) ∘ stripToSpiralMap a
    (∀ x₀ ∈ Icc x_L x_R, ∀ proj : ℂ →L[ℝ] ℝ, ‖proj‖ ≤ 1 →
      Integrable (fun y : ℝ ↦ Φ ((x₀ : ℂ) + (y : ℂ) * Complex.I) *
        proj (B ((x₀ : ℂ) + (y : ℂ) * Complex.I))) volume) ∧
    (c = 1 → ∫ ζ in verticalStrip x_L x_R, ⟪∇ Φ ζ, c * B ζ⟫_ℝ ∂volume =
      (∫ y : ℝ, Φ ((x_R : ℂ) + (y : ℂ) * Complex.I) *
          (B ((x_R : ℂ) + (y : ℂ) * Complex.I)).re ∂volume) -
        (∫ y : ℝ, Φ ((x_L : ℂ) + (y : ℂ) * Complex.I) *
          (B ((x_L : ℂ) + (y : ℂ) * Complex.I)).re ∂volume)) ∧
    (c = Complex.I → ∫ ζ in verticalStrip x_L x_R, ⟪∇ Φ ζ, c * B ζ⟫_ℝ ∂volume =
      (∫ y : ℝ, Φ ((x_L : ℂ) + (y : ℂ) * Complex.I) *
          (B ((x_L : ℂ) + (y : ℂ) * Complex.I)).im ∂volume) -
        (∫ y : ℝ, Φ ((x_R : ℂ) + (y : ℂ) * Complex.I) *
          (B ((x_R : ℂ) + (y : ℂ) * Complex.I)).im ∂volume)) := by
  classical
  intro Φ
  have hst_cd : ContDiff ℝ 1 (stripToSpiralMap a) := by
    rw [show stripToSpiralMap a = fun ζ ↦ Complex.exp ((1 - (a : ℂ) * Complex.I) * ζ) from
      funext (stripToSpiralMap_def a)]
    exact ((Complex.contDiff_exp (n := 1)).comp
      ((contDiff_const (c := 1 - (a : ℂ) * Complex.I)).mul
        (contDiff_id : ContDiff ℂ 1 id))).restrict_scalars ℝ
  have hΦ_cd : ContDiff ℝ 1 Φ := (φ.contDiff.of_le (by simp)).comp hst_cd
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : ℂ)
  set R_max : ℝ := max 1 R₀
  have hR_pos : 0 < R_max := lt_max_of_lt_left zero_lt_one
  set Y_top : ℝ := max 1 ((Real.log R_max - x_L + 1) / a)
  have hY_pos : 0 < Y_top := lt_max_of_lt_left zero_lt_one
  have hΦ_vanish : ∀ ζ : ℂ, x_L ≤ ζ.re → Y_top ≤ ζ.im → Φ ζ = 0 ∧ ∇ Φ ζ = 0 :=
    fun ζ hre him ↦ by
      have h_out : ∀ w : ℂ, x_L - 1 / 2 < w.re → Y_top - 1 / (2 * a) < w.im → Φ w = 0 :=
        fun w hw_re hw_im ↦ by
          change (φ : ℂ → ℝ) (stripToSpiralMap a w) = 0
          refine image_eq_zero_of_notMem_tsupport fun hm ↦ ?_
          have hnorm_lt : ‖stripToSpiralMap a w‖ < R_max :=
            (mem_ball_zero_iff.mp (hR₀ hm)).trans_le (le_max_right 1 R₀)
          have ha_mul := mul_le_mul_of_nonneg_left
            (le_max_right 1 ((Real.log R_max - x_L + 1) / a)) ha.le
          rw [mul_div_cancel₀ _ ha.ne'] at ha_mul
          have ha_im := mul_lt_mul_of_pos_left hw_im ha
          have ha_12 : a * (1 / (2 * a)) = 1 / 2 := by field_simp [ha.ne']
          rw [mul_sub, ha_12] at ha_im
          have hge : R_max < ‖stripToSpiralMap a w‖ := by
            rw [norm_stripToSpiralMap, ← Real.exp_log hR_pos]
            exact Real.exp_lt_exp.mpr (by linarith)
          linarith
      have h12a : 0 < 1 / (2 * a) := div_pos one_pos (mul_pos two_pos ha)
      have hev : Φ =ᶠ[𝓝 ζ] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi (x_L - 1 / 2) ×ℂ Ioi (Y_top - 1 / (2 * a)),
          (isOpen_Ioi.reProdIm isOpen_Ioi).mem_nhds
            ⟨show x_L - 1 / 2 < ζ.re by linarith,
              show Y_top - 1 / (2 * a) < ζ.im by linarith⟩,
          fun w hw ↦ h_out w hw.1 hw.2⟩
      exact ⟨h_out ζ (by linarith) (by linarith), by simp [gradient, hev.fderiv_eq]⟩
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.bddAbove_image φ.contDiff.continuous.norm.continuousOn
  set M_φ : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M_φ := le_max_left 0 M₀
  have hΦ_le : ∀ ζ : ℂ, ‖Φ ζ‖ ≤ M_φ := fun ζ ↦ by
    by_cases hm : stripToSpiralMap a ζ ∈ tsupport (φ : ℂ → ℝ)
    · exact (hM₀ ⟨_, hm, rfl⟩).trans (le_max_right 0 M₀)
    · simp [Φ, image_eq_zero_of_notMem_tsupport hm, hM_nn]
  have hpt_bound : ∀ x₀ ∈ Icc x_L x_R, ∀ (proj : ℂ →L[ℝ] ℝ), ‖proj‖ ≤ 1 → ∀ y : ℝ,
      ‖Φ ((x₀ : ℂ) + (y : ℂ) * Complex.I) * proj (B ((x₀ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        (M_φ * C) * Real.exp (2 * a * y) := fun x₀ hx₀ proj hproj y ↦ by
    rw [norm_mul]
    calc ‖Φ ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖ * ‖proj (B ((x₀ : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ M_φ * (1 * ‖B ((x₀ : ℂ) + (y : ℂ) * Complex.I)‖) :=
          mul_le_mul (hΦ_le _) ((proj.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hproj (norm_nonneg _))) (norm_nonneg _) hM_nn
      _ ≤ M_φ * (C * Real.exp (2 * a * y)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (hB_bound x₀ hx₀ y) hM_nn
      _ = (M_φ * C) * Real.exp (2 * a * y) := (mul_assoc _ _ _).symm
  have hline : ∀ x₀ ∈ Icc x_L x_R, ∀ (proj : ℂ →L[ℝ] ℝ), ‖proj‖ ≤ 1 →
      Integrable (fun y : ℝ ↦
        Φ ((x₀ : ℂ) + (y : ℂ) * Complex.I) * proj (B ((x₀ : ℂ) + (y : ℂ) * Complex.I))) volume ∧
      Tendsto (fun n : ℕ ↦ ∫ y in (-(n : ℝ))..Y_top,
        Φ ((x₀ : ℂ) + (y : ℂ) * Complex.I) * proj (B ((x₀ : ℂ) + (y : ℂ) * Complex.I)))
        atTop (𝓝 (∫ y : ℝ, Φ ((x₀ : ℂ) + (y : ℂ) * Complex.I) *
          proj (B ((x₀ : ℂ) + (y : ℂ) * Complex.I)) ∂volume)) := fun x₀ hx₀ proj hproj ↦ by
    set fn : ℝ → ℝ := fun y ↦
      Φ ((x₀ : ℂ) + (y : ℂ) * Complex.I) * proj (B ((x₀ : ℂ) + (y : ℂ) * Complex.I))
    have hfn_cont : Continuous fn :=
      (hΦ_cd.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul
        (proj.continuous.comp_continuousOn hB_cont |>.comp_continuous
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
          fun y ↦ ⟨by simp [hx₀.1], by simp [hx₀.2]⟩)
    have hfn_on : IntegrableOn fn (Iic Y_top) volume :=
      Integrable.mono' ((integrableOn_exp_mul_Iic (mul_pos two_pos ha) Y_top).const_mul (M_φ * C))
        hfn_cont.aestronglyMeasurable (Filter.Eventually.of_forall (hpt_bound x₀ hx₀ proj hproj))
    have hfn_zero : ∀ y : ℝ, ¬ y ≤ Y_top → fn y = 0 := fun y hy ↦ by
      have h0 := (hΦ_vanish ((x₀ : ℂ) + (y : ℂ) * Complex.I) (by simp [hx₀.1])
        (by simpa using le_of_not_ge hy)).1
      simp [fn, h0]
    have hfn_int : Integrable fn volume := hfn_on.integrable_of_forall_notMem_eq_zero hfn_zero
    refine ⟨hfn_int, ?_⟩
    have h_eq_n : ∀ n : ℕ, ∫ y in (-(n : ℝ))..Y_top, fn y =
        ∫ y : ℝ, (Ioc (-(n : ℝ)) Y_top).indicator fn y ∂volume := fun n ↦ by
      rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n, hY_pos.le]),
        integral_indicator measurableSet_Ioc]
    simp_rw [h_eq_n]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun y ↦ ‖fn y‖)
      (fun _ ↦ hfn_cont.aestronglyMeasurable.indicator measurableSet_Ioc) hfn_int.norm
      (fun _ ↦ Filter.Eventually.of_forall fun y ↦ norm_indicator_le_norm_self fn y)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    change Tendsto (fun n : ℕ ↦ (Ioc (-(n : ℝ)) Y_top).indicator fn y) atTop (𝓝 (fn y))
    by_cases hy : y ≤ Y_top
    · obtain ⟨N, hN⟩ := exists_nat_gt (-y)
      refine (tendsto_const_nhds (x := fn y)).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      have hmem : y ∈ Ioc (-(n : ℝ)) Y_top :=
        ⟨by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn], hy⟩
      rw [Set.indicator_of_mem hmem]
    · have hind : ∀ n : ℕ, (Ioc (-(n : ℝ)) Y_top).indicator fn y = 0 := fun n ↦
        Set.indicator_of_notMem (fun (h : y ∈ Ioc (-(n : ℝ)) Y_top) ↦ hy h.2) fn
      simp_rw [hind, hfn_zero y hy]; exact tendsto_const_nhds
  have hbot_lim : ∀ (proj : ℂ →L[ℝ] ℝ), ‖proj‖ ≤ 1 →
      Tendsto (fun n : ℕ ↦ ∫ x in x_L..x_R,
        Φ ((x : ℂ) + -((n : ℝ) : ℂ) * Complex.I) *
          proj (B ((x : ℂ) + -((n : ℝ) : ℂ) * Complex.I))) atTop (𝓝 0) := fun proj hproj ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ ((M_φ * C) * Real.exp (-(2 * a * (n : ℝ)))) * (x_R - x_L))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := x_L) (b := x_R)
        (C := (M_φ * C) * Real.exp (-(2 * a * (n : ℝ)))) fun x hx_u ↦ by
          rw [uIoc_of_le hx.le] at hx_u
          simpa only [Complex.ofReal_neg, mul_neg] using
            hpt_bound x ⟨hx_u.1.le, hx_u.2⟩ proj hproj (-(n : ℝ))
      rwa [abs_of_pos (sub_pos.mpr hx)] at hle
    · simpa [mul_zero] using ((Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
          (mul_pos two_pos ha)))).const_mul (M_φ * C)).mul_const (x_R - x_L)
  set G : ℂ → ℝ := fun ζ ↦ ⟪∇ Φ ζ, c * B ζ⟫_ℝ
  have h2D_lim : Tendsto (fun n : ℕ ↦
      ∫ ζ in Ioo x_L x_R ×ℂ Ioo (-(n : ℝ)) Y_top, G ζ ∂volume) atTop
      (𝓝 (∫ ζ in verticalStrip x_L x_R, G ζ ∂volume)) := by
    let S_sub := verticalStrip x_L x_R
    have hS_meas : MeasurableSet S_sub := (isOpen_verticalStrip x_L x_R).measurableSet
    have hR_meas : ∀ n : ℕ, MeasurableSet (Ioo x_L x_R ×ℂ Ioo (-(n : ℝ)) Y_top) :=
      fun _ ↦ (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
    have hR_ind : ∀ n : ℕ, ∫ ζ in Ioo x_L x_R ×ℂ Ioo (-(n : ℝ)) Y_top, G ζ ∂volume =
        ∫ ζ : ℂ, (Ioo x_L x_R ×ℂ Ioo (-(n : ℝ)) Y_top).indicator G ζ ∂volume :=
      fun n ↦ (integral_indicator (hR_meas n)).symm
    rw [← integral_indicator hS_meas]
    simp_rw [hR_ind]
    have hG_ind := (integrable_indicator_iff hS_meas).mpr hG_int
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ζ ↦ ‖S_sub.indicator G ζ‖)
      (fun n ↦ (hG_ind.aestronglyMeasurable.indicator (hR_meas n)).congr (ae_of_all _ fun ζ ↦ by
        by_cases h : ζ ∈ Ioo x_L x_R ×ℂ Ioo (-(n : ℝ)) Y_top
        · have hS : ζ ∈ S_sub := h.1
          rw [Set.indicator_of_mem h, Set.indicator_of_mem h, Set.indicator_of_mem hS]
        · simp [Set.indicator_of_notMem h]))
      hG_ind.norm
      (fun n ↦ Filter.Eventually.of_forall fun ζ ↦ by
        by_cases h : ζ ∈ Ioo x_L x_R ×ℂ Ioo (-(n : ℝ)) Y_top
        · have hS : ζ ∈ S_sub := h.1
          rw [Set.indicator_of_mem h, Set.indicator_of_mem hS]
        · simp [Set.indicator_of_notMem h])
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    by_cases hS : ζ ∈ S_sub
    · rw [Set.indicator_of_mem hS]
      by_cases hy : ζ.im < Y_top
      · obtain ⟨N, hN⟩ := exists_nat_gt (-ζ.im)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hmem : ζ ∈ Ioo x_L x_R ×ℂ Ioo (-(n : ℝ)) Y_top :=
          ⟨hS, ⟨by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn], hy⟩⟩
        rw [Set.indicator_of_mem hmem]
      · have hG0 : G ζ = 0 := by
          change ⟪∇ Φ ζ, c * B ζ⟫_ℝ = 0
          rw [(hΦ_vanish ζ hS.1.le (not_lt.mp hy)).2]
          simp
        rw [hG0]
        simp [Set.indicator_of_notMem fun h : ζ ∈ _ ×ℂ Ioo _ Y_top ↦ hy h.2.2]
    · simp [Set.indicator_of_notMem hS,
        Set.indicator_of_notMem fun h : ζ ∈ Ioo x_L x_R ×ℂ _ ↦ hS h.1]
  have htop_zero : ∀ (proj : ℂ → ℝ),
      ∫ x in x_L..x_R, Φ ((x : ℂ) + (Y_top : ℂ) * Complex.I) *
        proj (B ((x : ℂ) + (Y_top : ℂ) * Complex.I)) = 0 := fun proj ↦
    intervalIntegral.integral_zero_ae (ae_of_all _ fun x hx_u ↦ by
      rw [uIoc_of_le hx.le] at hx_u; rw [(hΦ_vanish _ (by simp [hx_u.1.le]) (by simp)).1, zero_mul])
  have hre_n : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM_norm.le
  have him_n : ‖Complex.imCLM‖ ≤ 1 := Complex.imCLM_norm.le
  refine ⟨fun x₀ hx₀ proj hp ↦ (hline x₀ hx₀ proj hp).1, fun hc1 ↦ ?_, fun hcI ↦ ?_⟩
  · subst hc1
    have hrhs := (((hline x_R ⟨hx.le, le_rfl⟩ Complex.reCLM hre_n).2.sub
      (hline x_L ⟨le_rfl, hx.le⟩ Complex.reCLM hre_n).2).sub (hbot_lim Complex.imCLM him_n))
    rw [sub_zero] at hrhs
    exact tendsto_nhds_unique h2D_lim (hrhs.congr fun n ↦ by
      simpa [G, one_mul, htop_zero Complex.im] using (integral_rect_grad_antiholomorphic hx.le
        (by linarith [Nat.cast_nonneg (α := ℝ) n, hY_pos.le] : -(n : ℝ) ≤ Y_top) hΦ_cd
        (hB_cont.mono fun _ hζ ↦ hζ.1) (hB_holo.mono fun _ hζ ↦ hζ.1)).1.symm)
  · subst hcI
    have hrhs := (((hline x_L ⟨le_rfl, hx.le⟩ Complex.imCLM him_n).2.sub
      (hline x_R ⟨hx.le, le_rfl⟩ Complex.imCLM him_n).2).sub (hbot_lim Complex.reCLM hre_n))
    rw [sub_zero] at hrhs
    exact tendsto_nhds_unique h2D_lim (hrhs.congr fun n ↦ by
      simpa [G, htop_zero Complex.re] using (integral_rect_grad_antiholomorphic hx.le
        (by linarith [Nat.cast_nonneg (α := ℝ) n, hY_pos.le] : -(n : ℝ) ≤ Y_top) hΦ_cd
        (hB_cont.mono fun _ hζ ↦ hζ.1) (hB_holo.mono fun _ hζ ↦ hζ.1)).2.symm)

private lemma branch_edge_traces {a x₀ x₁ : ℝ} {R : Set ℂ} (hx : x₀ < x₁) {w B : ℂ → ℂ}
    (hBc : ContinuousOn B (closure (verticalStrip x₀ x₁)))
    (hBeq : EqOn B (stripTransformVel a w) (verticalStrip x₀ x₁)) :
    (∀ ζ₀ : ℂ, ζ₀.re = x₁ → (spiralLeftNhds a R (stripToSpiralMap a ζ₀)).NeBot →
      B ζ₀ = spiralLeftLim a R w (stripToSpiralMap a ζ₀) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ζ₀)) ∧
    (∀ ζ₀ : ℂ, ζ₀.re = x₀ → (spiralRightNhds a R (stripToSpiralMap a ζ₀)).NeBot →
      B ζ₀ = spiralRightLim a R w (stripToSpiralMap a ζ₀) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ζ₀)) := by
  set S := verticalStrip x₀ x₁
  have hd_cont : Continuous (fun ζ : ℂ ↦ starRingEnd ℂ (deriv (stripToSpiralMap a) ζ)) := by
    rw [funext (deriv_stripToSpiralMap a)]
    exact Complex.continuous_conj.comp
      (continuous_const.mul (differentiable_stripToSpiralMap a).continuous)
  have hd_ne : ∀ ζ : ℂ, starRingEnd ℂ (deriv (stripToSpiralMap a) ζ) ≠ 0 := fun ζ ↦ by
    rw [deriv_stripToSpiralMap]
    exact (map_ne_zero (starRingEnd ℂ)).mpr (mul_ne_zero (one_sub_a_mul_I_ne_zero a)
      (by rw [stripToSpiralMap_def]; exact Complex.exp_ne_zero _))
  have htrace : ∀ (ζ₀ : ℂ) (T : Set ℂ), ζ₀ ∈ closure S → (𝓝[T] (stripToSpiralMap a ζ₀)).NeBot →
      (∀ z ∈ T, |spiralSideCoord a (stripToSpiralMap a ζ₀) z| < x₁ - x₀ →
        localSpiralChart a ζ₀ z ∈ S) →
      B ζ₀ = limUnder (𝓝[T] (stripToSpiralMap a ζ₀)) w *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ζ₀) := fun ζ₀ T hcl hnb hside ↦ by
    set z₀ := stripToSpiralMap a ζ₀
    have hz₀ : z₀ ≠ 0 := by dsimp [z₀]; rw [stripToSpiralMap_def]; exact Complex.exp_ne_zero _
    have hc_ch : ContinuousAt (localSpiralChart a ζ₀) z₀ :=
      continuousAt_const.add (((continuousAt_id.div_const z₀).clog
        (by rw [id_eq, div_self hz₀]; exact Complex.one_mem_slitPlane)).div_const _)
    have hch0 : localSpiralChart a ζ₀ z₀ = ζ₀ := localSpiralChart_stripToSpiralMap
      (by rw [dist_self]; exact div_pos Real.pi_pos (Real.sqrt_pos.mpr (by positivity)))
    have h1 : Tendsto (localSpiralChart a ζ₀) (𝓝[T] z₀) (𝓝 ζ₀) := by
      simpa [hch0] using hc_ch.tendsto.mono_left (nhdsWithin_le_nhds (s := T))
    have hch_S : Tendsto (localSpiralChart a ζ₀) (𝓝[T] z₀) (𝓝[S] ζ₀) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨h1, ?_⟩
      filter_upwards [h1 (ball_mem_nhds ζ₀ (sub_pos.mpr hx)), self_mem_nhdsWithin] with z hb hzT
      have hre : |spiralSideCoord a z₀ z| < x₁ - x₀ := by
        have h := lt_of_le_of_lt (Complex.abs_re_le_norm (localSpiralChart a ζ₀ z - ζ₀))
          (by rw [← dist_eq_norm]; exact mem_ball.mp hb)
        rwa [Complex.sub_re, re_localSpiralChart, add_sub_cancel_left] at h
      exact hside z hzT hre
    have hquot : Tendsto (fun ζ ↦ B ζ / starRingEnd ℂ (deriv (stripToSpiralMap a) ζ))
        (𝓝[S] ζ₀) (𝓝 (B ζ₀ / starRingEnd ℂ (deriv (stripToSpiralMap a) ζ₀))) :=
      ((hBc.continuousWithinAt hcl).mono subset_closure).tendsto.div
        (hd_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hd_ne ζ₀)
    have hw_lim : Tendsto w (𝓝[T] z₀)
        (𝓝 (B ζ₀ / starRingEnd ℂ (deriv (stripToSpiralMap a) ζ₀))) := by
      refine (hquot.comp hch_S).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz₀),
        (tendsto_nhdsWithin_iff.mp hch_S).2] with z hz hmem
      simp [Function.comp_apply, hBeq hmem, stripTransformVel_def,
        stripToSpiralMap_localSpiralChart a ζ₀ hz, mul_div_cancel_right₀ _ (hd_ne _)]
    rw [hw_lim.limUnder_eq, div_mul_cancel₀ _ (hd_ne ζ₀)]
  refine ⟨fun ζ₀ hζ₀ hnb ↦ ?_, fun ζ₀ hζ₀ hnb ↦ ?_⟩
  · have hcl : ζ₀ ∈ closure S := by
      rw [closure_verticalStrip hx, mem_verticalClosedStrip_iff, hζ₀]; exact ⟨hx.le, le_rfl⟩
    refine htrace ζ₀ _ hcl hnb fun z hzT hre ↦ ?_
    rw [mem_verticalStrip_iff, re_localSpiralChart, hζ₀]
    exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [hzT.2]⟩
  · have hcl : ζ₀ ∈ closure S := by
      rw [closure_verticalStrip hx, mem_verticalClosedStrip_iff, hζ₀]; exact ⟨le_rfl, hx.le⟩
    refine htrace ζ₀ _ hcl hnb fun z hzT hre ↦ ?_
    rw [mem_verticalStrip_iff, re_localSpiralChart, hζ₀]
    exact ⟨by linarith [hzT.2], by linarith [(abs_lt.mp hre).2]⟩

private lemma neg_re_add_im_re' (x y : ℝ) : (-(x : ℂ) + (y : ℂ) * Complex.I).re = -x := by
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

private lemma neg_re_add_im_im' (x y : ℝ) : (-(x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- Converse distributional PDE verification for an `M`-branch Prandtl spiral: any velocity field
`w : ℂ → ℂ` whose strip transform agrees on each `multiSubStrip a θ m` with an antiholomorphic
branch `B m` continuous on `closure (multiSubStrip a θ m)` with exponential bound, normal
continuity, and tangential jumps is locally integrable, `O(|z|)` near `0`, admits one-sided
limits, and solves the weak divergence-free and weak `μH[1]` curl equations on `ℂ`. -/
theorem converse_multi_spiral_pde {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w : ℂ → ℂ} {B : Fin M → ℂ → ℂ}
    (hB_cont : ∀ m : Fin M, ContinuousOn (B m) (closure (multiSubStrip a θ m)))
    (hB_holo : ∀ m : Fin M, DifferentiableOn ℂ (starRingEnd ℂ ∘ B m) (multiSubStrip a θ m))
    (hB_eq : ∀ m : Fin M, EqOn (B m) (stripTransformVel a w) (multiSubStrip a θ m))
    (hB_bound : ∃ C ≥ 0, ∀ (m : Fin M) (x : ℝ),
      x ∈ Icc (stripAxisBound a θ (m.val + 1)) (stripAxisBound a θ m.val) → ∀ y : ℝ,
      ‖B m ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (2 * a * y))
    (hB_int : ∀ (m : Fin M) (hm : 0 < m.val) (y : ℝ),
      let mPrev : Fin M := ⟨m.val - 1, lt_trans (Nat.sub_lt hm zero_lt_one) m.isLt⟩
      let ζ : ℂ := -((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I
      (B mPrev ζ).re = (B m ζ).re ∧
        (B mPrev ζ).im - (B m ζ).im = 2 * a * g m * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))))
    (hB_per : ∀ y : ℝ,
      let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      let ζ_per : ℂ := -(spiralStripWidth a : ℂ) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I
      (B mLast ζ_per).re = (B ⟨0, hM⟩ ((y : ℂ) * Complex.I)).re ∧
        (B mLast ζ_per).im - (B ⟨0, hM⟩ ((y : ℂ) * Complex.I)).im =
          2 * a * g ⟨0, hM⟩ * Real.exp (2 * a * y)) :
    LocallyIntegrable w volume ∧
      w =O[𝓝[multiSpiralComplement a θ] 0] id ∧
      HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakMultiSpiralCurl a θ g w := by
  classical
  have hθ_range : ∀ k : Fin M, 0 ≤ θ k ∧ θ k < 2 * Real.pi := fun k ↦
    ⟨by rw [← hθ₀]; exact hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val)), hθ_lt k⟩
  have hbij := bijOn_stripToSpiralMap_multiStrip ha hM hθ₀ hθ_range
  have hiUnion := multiStrip_eq_iUnion_multiSubStrip ha hM hθ₀ hmono hθ_lt
  have hxlt_k : ∀ k : Fin M, stripAxisBound a θ (k.val + 1) < stripAxisBound a θ k.val := fun k ↦
    stripAxisBound_lt_of_lt ha hmono hθ_lt (Nat.lt_succ_self k.val) k.isLt
  have hBL : ∀ (m : Fin M) (ζ : ℂ), ζ.re = stripAxisBound a θ m.val →
      B m ζ = spiralLeftLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ζ) := fun m ζ hζ ↦ by
    have hz : stripToSpiralMap a ζ ∈ multiSpiral a θ := mem_multiSpiral_iff.mpr ⟨m, by
      rw [← stripToSpiralMap_stripLine]
      exact ⟨ζ, by rw [mem_stripLine_iff, ← stripAxisBound_of_lt a θ m.isLt]; exact hζ, rfl⟩⟩
    exact (branch_edge_traces (hxlt_k m) (hB_cont m) (hB_eq m)).1 ζ hζ
      (spiralLeftNhds_neBot_multi ha hM hθ₀ hmono hθ_lt hz)
  have hBR : ∀ (m : Fin M) (ζ : ℂ), ζ.re = stripAxisBound a θ (m.val + 1) →
      B m ζ = spiralRightLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) *
        starRingEnd ℂ (deriv (stripToSpiralMap a) ζ) := fun m ζ hζ ↦ by
    have hz : stripToSpiralMap a ζ ∈ multiSpiral a θ := by
      rcases eq_or_lt_of_le (show m.val + 1 ≤ M from m.isLt) with heq | hlt
      · rw [heq, stripAxisBound_of_le a θ le_rfl] at hζ
        exact mem_multiSpiral_iff.mpr ⟨⟨0, hM⟩, by
          rw [hθ₀, spiralCurve_zero, ← singleSpiral_def, ← stripToSpiralMap_leftEdge]
          exact ⟨ζ, hζ, rfl⟩⟩
      · rw [stripAxisBound_of_lt a θ hlt] at hζ
        exact mem_multiSpiral_iff.mpr ⟨⟨m.val + 1, hlt⟩,
          by rw [← stripToSpiralMap_stripLine]; exact ⟨ζ, hζ, rfl⟩⟩
    exact (branch_edge_traces (hxlt_k m) (hB_cont m) (hB_eq m)).2 ζ hζ
      (spiralRightNhds_neBot_multi ha hM hθ₀ hmono hθ_lt hz)
  have hlim : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w :=
    (hasSpiralOneSidedLimits_multi_iff ha hM hθ₀ hmono hθ_lt w).mpr ⟨B, hB_cont, hB_eq, hBL, hBR⟩
  obtain ⟨C, hC, hB_le⟩ := hB_bound
  have hsqrt_pos : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  set K_w : ℝ := C * Real.exp (2 * spiralStripWidth a) / Real.sqrt (1 + a ^ 2)
  have hw_le : ∀ z ∈ multiSpiralComplement a θ, ‖w z‖ ≤ K_w * ‖z‖ := fun z hz ↦ by
    rcases hbij.surjOn hz with ⟨ζ, hζ_multi, rfl⟩
    have hζ_re : -spiralStripWidth a < ζ.re := hζ_multi.1.1
    rw [hiUnion, mem_iUnion] at hζ_multi; rcases hζ_multi with ⟨m, hm⟩
    have hB_eq_z : ‖B m ζ‖ = ‖w (stripToSpiralMap a ζ)‖ *
        (Real.sqrt (1 + a ^ 2) * ‖stripToSpiralMap a ζ‖) := by
      have hn1 : ‖1 - (a : ℂ) * Complex.I‖ = Real.sqrt (1 + a ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
      rw [hB_eq m hm, stripTransformVel_def, norm_mul, Complex.norm_conj, deriv_stripToSpiralMap,
        norm_mul, hn1]
    have hB_z_le : ‖B m ζ‖ ≤ C * Real.exp (2 * spiralStripWidth a) *
        (‖stripToSpiralMap a ζ‖ * ‖stripToSpiralMap a ζ‖) := by
      calc ‖B m ζ‖ = ‖B m ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I)‖ := by rw [Complex.re_add_im]
        _ ≤ C * Real.exp (2 * a * ζ.im) := hB_le m ζ.re ⟨hm.1.le, hm.2.le⟩ ζ.im
        _ ≤ C * Real.exp (2 * spiralStripWidth a + 2 * (ζ.re + a * ζ.im)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
        _ = C * Real.exp (2 * spiralStripWidth a) *
              (‖stripToSpiralMap a ζ‖ * ‖stripToSpiralMap a ζ‖) := by
            rw [norm_stripToSpiralMap, mul_assoc C, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    dsimp only [K_w]
    rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
    nlinarith [le_of_eq_of_le hB_eq_z.symm hB_z_le, norm_pos_iff.mpr hz.1]
  have hR_meas : MeasurableSet (multiSpiralComplement a θ) :=
    (isOpen_multiSpiralComplement θ).measurableSet
  have hae_R : ∀ᵐ z ∂volume, z ∈ multiSpiralComplement a θ := by
    rw [ae_iff]; exact volume_compl_multiSpiralComplement (a := a) θ
  have hw_meas : AEStronglyMeasurable w volume :=
    ((aestronglyMeasurable_indicator_iff hR_meas).mpr
      (hlim.1.aestronglyMeasurable hR_meas)).congr
      (hae_R.mono fun z hz ↦ Set.indicator_of_mem hz w)
  have hw_loc : LocallyIntegrable w volume := fun x ↦
    ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, Integrable.mono'
      (((continuous_const (y := K_w)).mul continuous_norm).continuousOn.integrableOn_compact
        (isCompact_closedBall x 1))
      hw_meas.restrict
      (ae_restrict_of_ae (hae_R.mono fun z hz ↦ by
        dsimp only [Pi.mul_apply]
        exact hw_le z hz))⟩
  have hsub_multi : ∀ m : Fin M, multiSubStrip a θ m ⊆ multiStrip a θ := fun m ↦ by
    rw [hiUnion]; exact subset_iUnion _ m
  have hinj_m : ∀ m : Fin M, InjOn (stripToSpiralMap a) (multiSubStrip a θ m) :=
    fun m ↦ hbij.injOn.mono (hsub_multi m)
  have hSm_meas : ∀ m : Fin M, MeasurableSet (multiSubStrip a θ m) :=
    fun m ↦ (isOpen_multiSubStrip a θ m).measurableSet
  have hdisj_U : Pairwise fun m₁ m₂ : Fin M ↦
      Disjoint (stripToSpiralMap a '' multiSubStrip a θ m₁)
        (stripToSpiralMap a '' multiSubStrip a θ m₂) := fun m₁ m₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro _ ⟨ζ₁, h₁, rfl⟩ ⟨ζ₂, h₂, heq⟩
    rcases hbij.injOn (hsub_multi m₁ h₁) (hsub_multi m₂ h₂) heq.symm with rfl
    have hsep : ∀ i j : Fin M, i.val < j.val →
        stripAxisBound a θ j.val ≤ stripAxisBound a θ (i.val + 1) := fun i j hij ↦ by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with he | hl
      · rw [Nat.succ_eq_add_one] at he; rw [he]
      · exact (stripAxisBound_lt_of_lt ha hmono hθ_lt (by simpa [Nat.succ_eq_add_one] using hl)
          j.isLt.le).le
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [h₁.1, h₂.2, hsep m₁ m₂ hlt]
    · linarith [h₂.1, h₁.2, hsep m₂ m₁ hgt]
  have hsum_pull : ∀ (φ : 𝓓((⊤ : Opens ℂ), ℝ)) (c : ℂ),
      (∫ z, ⟪∇ (φ : ℂ → ℝ) z, c * w z⟫_ℝ ∂volume =
        ∑ m : Fin M, ∫ ζ in multiSubStrip a θ m,
          ⟪∇ ((φ : ℂ → ℝ) ∘ stripToSpiralMap a) ζ, c * B m ζ⟫_ℝ ∂volume) ∧
      (∀ m : Fin M, IntegrableOn
        (fun ζ ↦ ⟪∇ ((φ : ℂ → ℝ) ∘ stripToSpiralMap a) ζ, c * B m ζ⟫_ℝ)
        (multiSubStrip a θ m) volume) := fun φ c ↦ by
    have hH_int := integrable_grad_inner φ
      (show LocallyIntegrable (fun z ↦ c * w z) volume from hw_loc.smul c)
    have hφ1 : ContDiff ℝ 1 (φ : ℂ → ℝ) := φ.contDiff.of_le (by simp)
    refine ⟨?_, fun m ↦ (integrableOn_stripToSpiralMap_grad a (hSm_meas m) (hinj_m m) hφ1
      hH_int.integrableOn).congr_fun
      (fun ζ hζ ↦ by dsimp only; rw [mul_assoc, ← stripTransformVel_def, hB_eq m hζ]) (hSm_meas m)⟩
    have hae_ind : (fun z ↦ ⟪∇ (φ : ℂ → ℝ) z, c * w z⟫_ℝ) =ᵐ[volume]
        (multiSpiralComplement a θ).indicator (fun z ↦ ⟪∇ (φ : ℂ → ℝ) z, c * w z⟫_ℝ) :=
      hae_R.mono fun z hz ↦
        (Set.indicator_of_mem hz (fun z ↦ ⟪∇ (φ : ℂ → ℝ) z, c * w z⟫_ℝ)).symm
    have hiU : (⋃ m : Fin M, stripToSpiralMap a '' multiSubStrip a θ m) =
        multiSpiralComplement a θ := by rw [← Set.image_iUnion, ← hiUnion, hbij.image_eq]
    rw [integral_congr_ae hae_ind, integral_indicator hR_meas, ← hiU,
      integral_iUnion_fintype (fun m ↦ measurableSet_image_stripToSpiralMap a (hSm_meas m)
        (hinj_m m)) hdisj_U fun _ ↦ hH_int.integrableOn]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_image_stripToSpiralMap_grad a (hSm_meas m) (hinj_m m) hφ1 (fun z ↦ c * w z)]
    exact setIntegral_congr_fun (hSm_meas m) fun ζ hζ ↦ by
      rw [mul_assoc, ← stripTransformVel_def, hB_eq m hζ]
  have hB_cl : ∀ m : Fin M, ContinuousOn (B m)
      (verticalClosedStrip (stripAxisBound a θ (m.val + 1)) (stripAxisBound a θ m.val)) := fun m ↦
    by have hc := hB_cont m; rwa [multiSubStrip_def, closure_verticalStrip (hxlt_k m)] at hc
  let v_sh : Fin M → ℝ := fun m ↦ if m.val = 0 then 2 * Real.pi / (1 + a ^ 2) else 0
  have hline_jump : ∀ (m : Fin M) (y : ℝ),
      let k := prevFin hM m
      let ζ_k : ℂ := ((stripAxisBound a θ (k.val + 1) : ℝ) : ℂ) +
        ((y + v_sh m : ℝ) : ℂ) * Complex.I
      let ζ_m : ℂ := ((stripAxisBound a θ m.val : ℝ) : ℂ) + (y : ℂ) * Complex.I
      stripToSpiralMap a ζ_k = stripToSpiralMap a ζ_m ∧
        (B k ζ_k).re = (B m ζ_m).re ∧
        (B k ζ_k).im - (B m ζ_m).im =
          2 * a * g m * Real.exp (2 * a * (y - θ m / (1 + a ^ 2))) := fun m y ↦ by
    intro k ζ_k ζ_m
    by_cases hm0 : m.val = 0
    · have hm_eq0 : m = ⟨0, hM⟩ := Fin.ext hm0
      let mLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
      have hk : k = mLast := prevFin_of_val_eq_zero hM hm0
      have hζm : ζ_m = (y : ℂ) * Complex.I := by
        dsimp [ζ_m]; rw [hm_eq0, stripAxisBound_of_lt a θ hM, hθ₀]; push_cast; ring
      have hζk : ζ_k = -(spiralStripWidth a : ℂ) +
          ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I := by
        dsimp [ζ_k, v_sh]; simp only [hm0, ↓reduceIte, hk]
        change ((stripAxisBound a θ (M - 1 + 1) : ℝ) : ℂ) + _ = _
        rw [Nat.sub_add_cancel hM, stripAxisBound_of_le a θ le_rfl]; push_cast; ring
      have hper : ζ_k = ζ_m + spiralPeriod a := by
        rw [hζk, hζm]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, spiralPeriod_re]; ring
        · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, Complex.I_re, Complex.I_im, spiralPeriod_im]; ring
      refine ⟨by rw [hper, stripToSpiralMap_add_period], ?_, ?_⟩
      · rw [hk, hζk, hm_eq0, hζm]; exact (hB_per y).1
      · rw [hk, hζk, hm_eq0, hζm, hθ₀]; simpa using (hB_per y).2
    · have hm_pos : 0 < m.val := Nat.pos_of_ne_zero hm0
      let mPrev : Fin M := ⟨m.val - 1, lt_trans (Nat.sub_lt hm_pos zero_lt_one) m.isLt⟩
      have hk : k = mPrev := prevFin_of_val_ne_zero hM hm0
      have hζm : ζ_m = -((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
        dsimp [ζ_m]; rw [stripAxisBound_of_lt a θ m.isLt]; push_cast; ring
      have hζk : ζ_k = ζ_m := by
        dsimp [ζ_k, ζ_m, v_sh]; simp only [hm0, ↓reduceIte, add_zero, hk]
        change ((stripAxisBound a θ (m.val - 1 + 1) : ℝ) : ℂ) + _ = _
        rw [Nat.sub_add_cancel hm_pos]
      rw [hζk, hk, hζm]
      exact ⟨rfl, (hB_int m hm_pos y).1, (hB_int m hm_pos y).2⟩
  refine ⟨hw_loc, Asymptotics.isBigO_iff.mpr ⟨K_w, eventually_nhdsWithin_of_forall fun z hz ↦ by
    simpa only [id_eq] using hw_le z hz⟩, hlim,
    ⟨locallyIntegrableOn_univ.mpr hw_loc, fun φ ↦ ?_⟩, ⟨hw_loc, fun φ ↦ ?_⟩⟩
  · rcases hsum_pull φ 1 with ⟨hsum, hGm⟩
    rw [show (∫ z, ⟪∇ (φ : ℂ → ℝ) z, w z⟫_ℝ ∂volume) =
        ∫ z, ⟪∇ (φ : ℂ → ℝ) z, (1 : ℂ) * w z⟫_ℝ ∂volume from
      integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [one_mul]), hsum]
    let Φ : ℂ → ℝ := (φ : ℂ → ℝ) ∘ stripToSpiralMap a
    let I_re : Fin M → ℝ → ℝ := fun m x ↦ ∫ y : ℝ,
      Φ ((x : ℂ) + (y : ℂ) * Complex.I) * (B m ((x : ℂ) + (y : ℂ) * Complex.I)).re ∂volume
    have hre_m : ∀ m : Fin M, ∫ ζ in multiSubStrip a θ m,
        ⟪∇ ((φ : ℂ → ℝ) ∘ stripToSpiralMap a) ζ, (1 : ℂ) * B m ζ⟫_ℝ ∂volume =
        I_re m (stripAxisBound a θ m.val) - I_re m (stripAxisBound a θ (m.val + 1)) := fun m ↦ by
      rw [multiSubStrip_def]
      exact (substrip_green_limit ha (hxlt_k m) (hB_cl m) (hB_holo m) (hB_le m)
        (by rw [← multiSubStrip_def]; exact hGm m)).2.1 rfl
    simp_rw [hre_m]
    rw [Finset.sum_sub_distrib,
      ← (cyclicShiftEquiv hM).sum_comp (fun k ↦ I_re k (stripAxisBound a θ (k.val + 1)))]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun m _ ↦ ?_)
    rw [cyclicShiftEquiv_apply]; dsimp [I_re]
    symm
    rw [← MeasureTheory.integral_add_right_eq_self _ (v_sh m)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    rcases hline_jump m y with ⟨hf_eq, hre_eq, -⟩
    dsimp [Φ]; rw [hf_eq, hre_eq]
  · rcases hsum_pull φ Complex.I with ⟨hsum, hGm⟩
    rw [hsum]
    let Φ : ℂ → ℝ := (φ : ℂ → ℝ) ∘ stripToSpiralMap a
    let I_im : Fin M → ℝ → ℝ := fun m x ↦ ∫ y : ℝ,
      Φ ((x : ℂ) + (y : ℂ) * Complex.I) * (B m ((x : ℂ) + (y : ℂ) * Complex.I)).im ∂volume
    have hgr := fun m : Fin M ↦ substrip_green_limit ha (hxlt_k m) (hB_cl m) (hB_holo m)
      (hB_le m) (by rw [← multiSubStrip_def]; exact hGm m)
    have him_m : ∀ m : Fin M, ∫ ζ in multiSubStrip a θ m,
        ⟪∇ ((φ : ℂ → ℝ) ∘ stripToSpiralMap a) ζ, Complex.I * B m ζ⟫_ℝ ∂volume =
        I_im m (stripAxisBound a θ (m.val + 1)) - I_im m (stripAxisBound a θ m.val) := fun m ↦ by
      rw [multiSubStrip_def]; exact (hgr m).2.2 rfl
    simp_rw [him_m]
    rw [Finset.sum_sub_distrib,
      ← (cyclicShiftEquiv hM).sum_comp (fun k ↦ I_im k (stripAxisBound a θ (k.val + 1))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [cyclicShiftEquiv_apply]; dsimp [I_im]
    let k := prevFin hM m
    have hint_k : Integrable (fun t : ℝ ↦
        Φ ((stripAxisBound a θ ((prevFin hM m).val + 1) : ℝ) + ((t + v_sh m : ℝ) : ℂ) * Complex.I) *
          (B (prevFin hM m) ((stripAxisBound a θ ((prevFin hM m).val + 1) : ℝ) +
            ((t + v_sh m : ℝ) : ℂ) * Complex.I)).im) volume := by
      simpa only [Complex.imCLM_apply] using
        ((hgr k).1 (stripAxisBound a θ (k.val + 1)) ⟨le_rfl, (hxlt_k k).le⟩
          Complex.imCLM Complex.imCLM_norm.le).comp_add_right (v_sh m)
    have hint_m : Integrable (fun y : ℝ ↦
        Φ ((stripAxisBound a θ m.val : ℝ) + (y : ℂ) * Complex.I) *
          (B m ((stripAxisBound a θ m.val : ℝ) + (y : ℂ) * Complex.I)).im) volume := by
      simpa only [Complex.imCLM_apply] using
        (hgr m).1 (stripAxisBound a θ m.val) ⟨(hxlt_k m).le, le_rfl⟩
          Complex.imCLM Complex.imCLM_norm.le
    rw [← MeasureTheory.integral_add_right_eq_self _ (v_sh m), ← integral_sub hint_k hint_m,
      setIntegral_spiralCurve_vorticityDensity ha (θ m) (g m) (φ : ℂ → ℝ)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    rcases hline_jump m y with ⟨hf_eq, -, him_eq⟩
    dsimp [Φ, Function.comp_apply]
    rw [hf_eq, ← mul_sub, him_eq, stripAxisBound_of_lt a θ m.isLt]; push_cast; ring_nf

/-- Converse spiral velocity-matching verification across `multiSpiral a θ` from the strip
real-part boundary formula and normal continuity. -/
theorem converse_multi_spiral_velocity_matching {a μ : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w : ℂ → ℂ} {B : Fin M → ℂ → ℂ}
    (hB_cont : ∀ m : Fin M, ContinuousOn (B m) (closure (multiSubStrip a θ m)))
    (hB_eq : ∀ m : Fin M, EqOn (B m) (stripTransformVel a w) (multiSubStrip a θ m))
    (hnorm : HasSpiralNormalContinuity a (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hB_vel : ∀ (m : Fin M) (y : ℝ),
      (B m (-((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (y : ℂ) * Complex.I)).re =
        μ * Real.exp (2 * a * (y - θ m / (1 + a ^ 2)))) :
    IsSpiralVelocityMatching a μ (multiSpiralComplement a θ) (multiSpiral a θ) w := by
  intro z hz
  rcases mem_multiSpiral_iff.mp hz with ⟨m, hm⟩
  rw [← stripToSpiralMap_stripLine] at hm; rcases hm with ⟨ζ, hζ, rfl⟩
  rw [mem_stripLine_iff] at hζ
  have hxlt := stripAxisBound_lt_of_lt ha hmono hθ_lt (Nat.lt_succ_self m.val) m.isLt
  have hBL := (branch_edge_traces hxlt (hB_cont m) (hB_eq m)).1 ζ
    (by rw [stripAxisBound_of_lt a θ m.isLt]; exact hζ)
    (spiralLeftNhds_neBot_multi ha hM hθ₀ hmono hθ_lt hz)
  have hζ_eq : ζ = -((a * θ m / (1 + a ^ 2) : ℝ) : ℂ) + (ζ.im : ℂ) * Complex.I :=
    Complex.ext (by rw [hζ, neg_re_add_im_re']) (by rw [neg_re_add_im_im'])
  have hre_BL := congrArg Complex.re hBL
  rw [hζ_eq, hB_vel m ζ.im, (multi_strip_trace_projections ζ.im).1] at hre_BL
  have hsqrt : Real.sqrt (1 + a ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpos : Real.exp (-(a * θ m / (1 + a ^ 2)) + a * ζ.im) * Real.sqrt (1 + a ^ 2) ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' hsqrt
  have hL_match : ⟪spiralLeftLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) -
      (μ : ℂ) * stripToSpiralMap a ζ, spiralUnitNormal a (stripToSpiralMap a ζ)⟫_ℝ = 0 := by
    rw [hζ_eq, inner_sub_left, inner_mul_spiralUnitNormal a μ
      (by rw [stripToSpiralMap_def]; exact Complex.exp_ne_zero _), norm_stripToSpiralMap,
      neg_re_add_im_re', neg_re_add_im_im']
    apply mul_left_cancel₀ hpos
    rw [mul_sub, mul_zero, ← hre_BL, show Real.exp (2 * a * (ζ.im - θ m / (1 + a ^ 2))) =
      Real.exp (-(a * θ m / (1 + a ^ 2)) + a * ζ.im) *
        Real.exp (-(a * θ m / (1 + a ^ 2)) + a * ζ.im) by rw [← Real.exp_add]; congr 1; ring]
    field_simp [hsqrt]; ring
  refine ⟨hL_match, ?_⟩
  rw [show spiralRightLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) -
      (μ : ℂ) * stripToSpiralMap a ζ =
    (spiralRightLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) -
      spiralLeftLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ)) +
    (spiralLeftLim a (multiSpiralComplement a θ) w (stripToSpiralMap a ζ) -
      (μ : ℂ) * stripToSpiralMap a ζ) by ring, inner_add_left, hnorm _ hz, hL_match, add_zero]

private lemma multiSubStrip_fin_one_zero (a : ℝ) (m : Fin 1) :
    multiSubStrip a (fun _ : Fin 1 ↦ (0 : ℝ)) m = singleStrip a := by
  fin_cases m
  have h1 : stripAxisBound a (fun _ : Fin 1 ↦ (0 : ℝ)) 1 = -spiralStripWidth a :=
    stripAxisBound_of_le a _ le_rfl
  have h0 : stripAxisBound a (fun _ : Fin 1 ↦ (0 : ℝ)) 0 = 0 := by
    simp [stripAxisBound_of_lt a (fun _ : Fin 1 ↦ (0 : ℝ)) Nat.zero_lt_one]
  rw [multiSubStrip_def, singleStrip_def]; exact congrArg₂ verticalStrip h1 h0

/-- Specialized single-spiral converse distributional PDE verification on `singleStrip a`. -/
theorem converse_single_spiral_pde {a g : ℝ} (ha : 0 < a) {w B : ℂ → ℂ}
    (hB_cont : ContinuousOn B (closure (singleStrip a)))
    (hB_holo : DifferentiableOn ℂ (starRingEnd ℂ ∘ B) (singleStrip a))
    (hB_eq : EqOn B (stripTransformVel a w) (singleStrip a))
    (hB_bound : ∃ C ≥ 0, ∀ x ∈ Icc (-spiralStripWidth a) 0, ∀ y : ℝ,
      ‖B ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C * Real.exp (2 * a * y))
    (hB_per : ∀ y : ℝ,
      let ζ_per : ℂ := -(spiralStripWidth a : ℂ) +
        ((y + 2 * Real.pi / (1 + a ^ 2) : ℝ) : ℂ) * Complex.I
      (B ζ_per).re = (B ((y : ℂ) * Complex.I)).re ∧
        (B ζ_per).im - (B ((y : ℂ) * Complex.I)).im = 2 * a * g * Real.exp (2 * a * y)) :
    LocallyIntegrable w volume ∧
      w =O[𝓝[singleSpiralComplement a] 0] id ∧
      HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w ∧
      IsWeakSingleSpiralCurl a g w := by
  obtain ⟨C, hC, hBle⟩ := hB_bound
  have hpde := converse_multi_spiral_pde ha Nat.zero_lt_one
    (θ := fun _ : Fin 1 ↦ (0 : ℝ)) (g := fun _ : Fin 1 ↦ g) rfl
    (Subsingleton.strictMono _) (fun _ ↦ Real.two_pi_pos) (w := w) (B := fun _ : Fin 1 ↦ B)
    (fun m ↦ by rwa [multiSubStrip_fin_one_zero])
    (fun m ↦ by rwa [multiSubStrip_fin_one_zero])
    (fun m ↦ by rwa [multiSubStrip_fin_one_zero])
    ⟨C, hC, fun m x hx y ↦ hBle x (by
      fin_cases m
      simpa [stripAxisBound_of_le a _ le_rfl,
        stripAxisBound_of_lt a (fun _ : Fin 1 ↦ (0 : ℝ)) Nat.zero_lt_one] using hx) y⟩
    (fun m hm ↦ absurd hm (by have := m.isLt; omega)) hB_per
  exact ⟨hpde.1, by simpa using hpde.2.1, by simpa using hpde.2.2.1, hpde.2.2.2.1,
    (isWeakSingleSpiralCurl_iff_multi a g w).mpr hpde.2.2.2.2⟩

/-- Specialized single-spiral converse velocity-matching verification across `singleSpiral a`. -/
theorem converse_single_spiral_velocity_matching {a μ : ℝ} (ha : 0 < a) {w B : ℂ → ℂ}
    (hB_cont : ContinuousOn B (closure (singleStrip a)))
    (hB_eq : EqOn B (stripTransformVel a w) (singleStrip a))
    (hnorm : HasSpiralNormalContinuity a (singleSpiralComplement a) (singleSpiral a) w)
    (hB_vel : ∀ y : ℝ, (B ((y : ℂ) * Complex.I)).re = μ * Real.exp (2 * a * y)) :
    IsSpiralVelocityMatching a μ (singleSpiralComplement a) (singleSpiral a) w := by
  simpa using converse_multi_spiral_velocity_matching ha Nat.zero_lt_one
    (θ := fun _ : Fin 1 ↦ (0 : ℝ)) rfl (Subsingleton.strictMono _) (fun _ ↦ Real.two_pi_pos)
    (w := w) (B := fun _ : Fin 1 ↦ B)
    (fun m ↦ by rwa [multiSubStrip_fin_one_zero]) (fun m ↦ by rwa [multiSubStrip_fin_one_zero])
    (by simpa using hnorm) (fun _ y ↦ by simpa using hB_vel y)

/-! ### Antiholomorphic perturbations and holomorphic counterexamples -/

/-- Any entire antiholomorphic field `F : ℂ → ℂ` vanishing at `0` satisfies `F =O[𝓝 0] id`. -/
theorem isBigO_id_of_antiholomorphic_zero {F : ℂ → ℂ}
    (hF : Differentiable ℂ (starRingEnd ℂ ∘ F)) (hF0 : F 0 = 0) : F =O[𝓝 0] id := by
  have hG : (fun z ↦ (starRingEnd ℂ ∘ F) z) =O[𝓝 0] (fun z : ℂ ↦ z) := by
    simpa [Function.comp_apply, hF0] using (hF.differentiableAt (x := 0)).hasFDerivAt.isBigO_sub
  rw [Asymptotics.isBigO_iff] at hG ⊢
  rcases hG with ⟨c, hc⟩
  exact ⟨c, hc.mono fun z hz ↦ by simpa [Function.comp_apply] using hz⟩

/-- Every entire antiholomorphic field `F : ℂ → ℂ` is weakly divergence-free and weakly
irrotational on `ℂ`. -/
theorem isWeakDivergenceFree_and_curl_zero_of_antiholomorphic {F : ℂ → ℂ}
    (hF : Differentiable ℂ (starRingEnd ℂ ∘ F)) :
    TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) F ∧
      (LocallyIntegrable F volume ∧
        ∀ φ : 𝓓((⊤ : Opens ℂ), ℝ),
          ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * F z⟫_ℝ ∂volume = 0) := by
  have hF_cont : Continuous F := by
    convert Complex.continuous_conj.comp hF.continuous; ext z; simp
  have hF_loc : LocallyIntegrable F volume := hF_cont.locallyIntegrable
  have hpair : ∀ (φ : 𝓓((⊤ : Opens ℂ), ℝ)) (c : ℂ), c = 1 ∨ c = Complex.I →
      ∫ z, ⟪∇ (φ : ℂ → ℝ) z, c * F z⟫_ℝ ∂volume = 0 := fun φ c hc ↦ by
    obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : ℂ)
    set R := max 1 R₀
    have hR : 0 < R := lt_max_of_lt_left zero_lt_one
    let U := Ioo (-R) R ×ℂ Ioo (-R) R
    have hsub : tsupport (φ : ℂ → ℝ) ⊆ U := fun z hz ↦ by
      have hn : ‖z‖ < R := (mem_ball_zero_iff.mp (hR₀ hz)).trans_le (le_max_right 1 R₀)
      exact ⟨abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hn),
        abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm z) hn)⟩
    have hae : (fun z ↦ ⟪∇ (φ : ℂ → ℝ) z, c * F z⟫_ℝ) =ᵐ[volume]
        U.indicator (fun z ↦ ⟪∇ (φ : ℂ → ℝ) z, c * F z⟫_ℝ) :=
      Filter.Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ U
        · simp [Set.indicator_of_mem hz]
        · simp [Set.indicator_of_notMem hz, grad_zero_of_notMem (isClosed_tsupport _)
            (subset_tsupport _) fun hm ↦ hz (hsub hm)]
    rw [integral_congr_ae hae, integral_indicator (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet]
    have hrect := integral_rect_grad_antiholomorphic (by linarith : -R ≤ R) (by linarith : -R ≤ R)
      (φ.contDiff.of_le (by simp)) hF_cont.continuousOn hF.differentiableOn
    have hx0 : ∀ (x₀ : ℝ) (p : ℂ → ℝ), |x₀| = R →
        ∫ y in (-R)..R, (φ : ℂ → ℝ) ((x₀ : ℂ) + (y : ℂ) * Complex.I) *
          p (F ((x₀ : ℂ) + (y : ℂ) * Complex.I)) = 0 := fun x₀ p hx₀ ↦
      intervalIntegral.integral_zero_ae (ae_of_all _ fun y _ ↦ by
        have h0 : (φ : ℂ → ℝ) ((x₀ : ℂ) + (y : ℂ) * Complex.I) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ)) fun hm ↦ by
            have hlt : |x₀| < R := abs_lt.mpr (by simpa using (hsub hm).1)
            linarith
        rw [h0, zero_mul])
    have hy0 : ∀ (y₀ : ℝ) (p : ℂ → ℝ), |y₀| = R →
        ∫ x in (-R)..R, (φ : ℂ → ℝ) ((x : ℂ) + (y₀ : ℂ) * Complex.I) *
          p (F ((x : ℂ) + (y₀ : ℂ) * Complex.I)) = 0 := fun y₀ p hy₀ ↦
      intervalIntegral.integral_zero_ae (ae_of_all _ fun x _ ↦ by
        have h0 : (φ : ℂ → ℝ) ((x : ℂ) + (y₀ : ℂ) * Complex.I) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := (φ : ℂ → ℝ)) fun hm ↦ by
            have hlt : |y₀| < R := abs_lt.mpr (by simpa using (hsub hm).2)
            linarith
        rw [h0, zero_mul])
    have haR : |-R| = R ∧ |R| = R := ⟨by rw [abs_neg, abs_of_pos hR], abs_of_pos hR⟩
    rcases hc with rfl | rfl
    · simp_rw [one_mul]
      rw [hrect.1, hx0 R _ haR.2, hx0 (-R) _ haR.1, hy0 (-R) _ haR.1, hy0 R _ haR.2]; ring
    · rw [hrect.2, hx0 (-R) _ haR.1, hx0 R _ haR.2, hy0 (-R) _ haR.1, hy0 R _ haR.2]; ring
  exact ⟨⟨locallyIntegrableOn_univ.mpr hF_loc, fun φ ↦ by simpa using hpair φ 1 (Or.inl rfl)⟩,
    ⟨hF_loc, fun φ ↦ hpair φ Complex.I (Or.inr rfl)⟩⟩

/-- Adding an entire antiholomorphic field `F` with `F 0 = 0` preserves all weak multi-spiral
equations, one-sided limits, normal continuity, tangential jumps, and origin `O(|z|)` decay. -/
theorem antiholomorphic_add_preserves_multi_spiral {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M)
    {θ g : Fin M → ℝ} (hθ₀ : θ ⟨0, hM⟩ = 0) (hmono : StrictMono θ)
    (hθ_lt : ∀ m : Fin M, θ m < 2 * Real.pi) {w F : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakMultiSpiralCurl a θ g w)
    (hlim : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) w)
    (hbigO : w =O[𝓝[multiSpiralComplement a θ] 0] id)
    (hF : Differentiable ℂ (starRingEnd ℂ ∘ F)) (hF0 : F 0 = 0) :
    TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (w + F) ∧
      IsWeakMultiSpiralCurl a θ g (w + F) ∧
      HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) (w + F) ∧
      HasSpiralNormalContinuity a (multiSpiralComplement a θ) (multiSpiral a θ) (w + F) ∧
      (∀ m : Fin M, HasSpiralTangentialJump a (g m) (multiSpiralComplement a θ)
        (Set.range (spiralCurve a (θ m))) (w + F)) ∧
      (w + F) =O[𝓝[multiSpiralComplement a θ] 0] id := by
  obtain ⟨hF_div, hF_loc, hF_curl⟩ := isWeakDivergenceFree_and_curl_zero_of_antiholomorphic hF
  have hF_cont : Continuous F := by
    convert Complex.continuous_conj.comp hF.continuous; ext z; simp
  have hdiv' : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (w + F) :=
    ⟨hdiv.1.add hF_div.1, fun φ ↦ by
      simp_rw [Pi.add_apply, inner_add_right]
      rw [integral_add (integrable_grad_inner φ hcurl.1) (integrable_grad_inner φ hF_loc),
        hdiv.2 φ, hF_div.2 φ, add_zero]⟩
  have hcurl' : IsWeakMultiSpiralCurl a θ g (w + F) :=
    ⟨hcurl.1.add hF_loc, fun φ ↦ by
      simp_rw [Pi.add_apply, mul_add, inner_add_right]
      rw [integral_add
        (integrable_grad_inner φ (show LocallyIntegrable (fun z ↦ Complex.I * w z) volume from
          hcurl.1.smul Complex.I))
        (integrable_grad_inner φ (show LocallyIntegrable (fun z ↦ Complex.I * F z) volume from
          hF_loc.smul Complex.I)),
        hcurl.2 φ, hF_curl φ, add_zero]⟩
  have hlim' : HasSpiralOneSidedLimits a (multiSpiralComplement a θ) (multiSpiral a θ) (w + F) :=
    ⟨hlim.1.add hF_cont.continuousOn, fun z hz ↦ by
      rcases hlim.2 z hz with ⟨⟨wL, hwL⟩, ⟨wR, hwR⟩⟩
      exact ⟨⟨wL + F z, hwL.add (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩,
        ⟨wR + F z, hwR.add (hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩⟩⟩
  exact ⟨hdiv', hcurl', hlim',
    hasSpiralNormalContinuity_of_weak_multi ha hM hθ₀ hmono hθ_lt hdiv' hcurl' hlim',
    hasSpiralTangentialJump_of_weak_multi ha hM hθ₀ hmono hθ_lt hdiv' hcurl' hlim',
    hbigO.add ((isBigO_id_of_antiholomorphic_zero hF hF0).mono nhdsWithin_le_nhds)⟩

/-- Adding an entire antiholomorphic field `F` with `F 0 = 0` preserves all weak single-spiral
equations, one-sided limits, normal continuity, tangential jump, and origin `O(|z|)` decay. -/
theorem antiholomorphic_add_preserves_single_spiral {a g : ℝ} (ha : 0 < a) {w F : ℂ → ℂ}
    (hdiv : TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w)
    (hcurl : IsWeakSingleSpiralCurl a g w)
    (hlim : HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) w)
    (hbigO : w =O[𝓝[singleSpiralComplement a] 0] id)
    (hF : Differentiable ℂ (starRingEnd ℂ ∘ F)) (hF0 : F 0 = 0) :
    TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (w + F) ∧
      IsWeakSingleSpiralCurl a g (w + F) ∧
      HasSpiralOneSidedLimits a (singleSpiralComplement a) (singleSpiral a) (w + F) ∧
      HasSpiralNormalContinuity a (singleSpiralComplement a) (singleSpiral a) (w + F) ∧
      HasSpiralTangentialJump a g (singleSpiralComplement a) (singleSpiral a) (w + F) ∧
      (w + F) =O[𝓝[singleSpiralComplement a] 0] id := by
  have h := antiholomorphic_add_preserves_multi_spiral ha Nat.zero_lt_one
    (θ := fun _ : Fin 1 ↦ (0 : ℝ)) (g := fun _ : Fin 1 ↦ g) rfl (Subsingleton.strictMono _)
    (fun _ ↦ Real.two_pi_pos) hdiv ((isWeakSingleSpiralCurl_iff_multi a g w).mp hcurl)
    (by simpa using hlim) (by simpa using hbigO) hF hF0
  exact ⟨h.1, (isWeakSingleSpiralCurl_iff_multi a g (w + F)).mpr h.2.1, by simpa using h.2.2.1,
    by simpa using h.2.2.2.1, by simpa [spiralCurve_zero, singleSpiral_def] using h.2.2.2.2.1 0,
    by simpa using h.2.2.2.2.2⟩

/-- Concrete non-trivial antiholomorphic perturbation witness `z ↦ conj z`. -/
theorem differentiable_conj_starRingEnd_and_map_zero :
    Differentiable ℂ (starRingEnd ℂ ∘ (starRingEnd ℂ : ℂ → ℂ)) ∧
      (starRingEnd ℂ : ℂ → ℂ) 0 = 0 :=
  ⟨by convert differentiable_id; ext z; simp, map_zero _⟩

private lemma integral_grad_inner_id (φ : 𝓓((⊤ : Opens ℂ), ℝ)) :
    ∫ z, ⟪∇ (φ : ℂ → ℝ) z, z⟫_ℝ ∂volume = -2 * ∫ z, (φ : ℂ → ℝ) z ∂volume := by
  have hfd := ((contDiff_id : ContDiff ℝ 1 (id : ℂ → ℂ)).contDiffOn.continuousOn_fderiv_of_isOpen
    isOpen_univ le_rfl)
  have hweak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens ℂ) (id : ℂ → ℂ) (fderiv ℝ id) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (hfd.locallyIntegrableOn MeasurableSet.univ) fun z _ ↦ differentiableAt_id
  have hibp := hweak.integral_inner_gradient_eq_neg_integral_smul_trace φ
  have htr : ∀ z : ℂ, LinearMap.trace ℝ ℂ (fderiv ℝ (id : ℂ → ℂ) z : ℂ →ₗ[ℝ] ℂ) = 2 := fun z ↦ by
    rw [fderiv_id]; simp [LinearMap.trace_id]
  simpa [htr, smul_eq_mul, mul_comm, integral_const_mul, neg_mul] using hibp

/-- Counterexample for holomorphic perturbations: `id : ℂ → ℂ` is entire holomorphic and vanishes
at `0`, yet breaks weak divergence-freeness when added to any weakly divergence-free field `w`. -/
theorem not_isWeakDivergenceFreeOn_add_id :
    Differentiable ℂ (id : ℂ → ℂ) ∧ (id : ℂ → ℂ) 0 = 0 ∧
      ∀ {w : ℂ → ℂ}, TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) w →
        ¬ TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (w + id) := by
  refine ⟨differentiable_id, rfl, fun {w} hw hadd ↦ ?_⟩
  obtain ⟨φ, -, -, hφ1⟩ := TestFunction.exists_nonneg_integral_eq_one
    (μ := volume) (n := ⊤) (Ω := (⊤ : Opens ℂ)) isOpen_univ ⟨0, trivial⟩ Subset.rfl
  have h1 := hadd.2 φ; have h2 := hw.2 φ
  simp only [Pi.add_apply, id_eq] at h1
  have hsub : ∫ z, ⟪∇ (φ : ℂ → ℝ) z, w z + z⟫_ℝ ∂volume -
      ∫ z, ⟪∇ (φ : ℂ → ℝ) z, w z⟫_ℝ ∂volume = 0 := by rw [h1, h2, sub_self]
  simp_rw [inner_add_right] at hsub
  rw [integral_add (integrable_grad_inner φ (locallyIntegrableOn_univ.mp hw.1))
    (integrable_grad_inner φ (show LocallyIntegrable (fun z : ℂ ↦ z) volume from
      continuous_id.locallyIntegrable)),
    add_sub_cancel_left, integral_grad_inner_id φ, hφ1] at hsub
  linarith

/-- The entire holomorphic field `z ↦ i z` vanishes at `0` and is weakly divergence-free. -/
theorem isWeakDivergenceFreeOn_I_mul_id :
    Differentiable ℂ (fun z : ℂ ↦ Complex.I * z) ∧ (fun z : ℂ ↦ Complex.I * z) 0 = 0 ∧
      TauCeti.PDE.IsWeakDivergenceFreeOn volume (⊤ : Opens ℂ) (fun z : ℂ ↦ Complex.I * z) := by
  refine ⟨(differentiable_const Complex.I).mul differentiable_id, mul_zero _, ?_⟩
  have hcd : ContDiffOn ℝ 1 (fun z : ℂ ↦ Complex.I * z) (⊤ : Opens ℂ) :=
    ((contDiff_const (c := Complex.I) : ContDiff ℝ 1 (fun _ : ℂ ↦ Complex.I)).mul
      (contDiff_id : ContDiff ℝ 1 id)).contDiffOn
  refine TauCeti.PDE.IsClassicalDivergenceFreeOn.isWeakDivergenceFreeOn hcd
    ⟨((differentiable_const (𝕜 := ℝ) Complex.I).mul differentiable_id).differentiableOn,
      fun z _ ↦ ?_⟩
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.I * w) Complex.I z := by
    simpa using (hasDerivAt_id z).const_mul Complex.I
  rw [TauCeti.PDE.pointwiseDiv_apply, hd.hasFDerivAt.restrictScalars ℝ |>.fderiv,
    LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace, Fin.sum_univ_two]
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr]

/-- Counterexample for divergence-free holomorphic perturbations: `z ↦ i z` breaks the weak
multi-spiral curl equation when added to any solution `w`. -/
theorem not_isWeakMultiSpiralCurl_add_I_mul_id {a : ℝ} {M : ℕ} {θ g : Fin M → ℝ} {w : ℂ → ℂ}
    (hw : IsWeakMultiSpiralCurl a θ g w) :
    ¬ IsWeakMultiSpiralCurl a θ g (fun z ↦ w z + Complex.I * z) := by
  intro hadd
  obtain ⟨φ, -, -, hφ1⟩ := TestFunction.exists_nonneg_integral_eq_one
    (μ := volume) (n := ⊤) (Ω := (⊤ : Opens ℂ)) isOpen_univ ⟨0, trivial⟩ Subset.rfl
  have hdiff : ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * (w z + Complex.I * z)⟫_ℝ ∂volume -
      ∫ z, ⟪∇ (φ : ℂ → ℝ) z, Complex.I * w z⟫_ℝ ∂volume = 0 := by rw [hadd.2 φ, hw.2 φ, sub_self]
  have hII : ∀ z : ℂ, Complex.I * (w z + Complex.I * z) = Complex.I * w z - z := fun z ↦ by
    rw [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul]; ring
  simp_rw [hII, inner_sub_right] at hdiff
  rw [integral_sub
    (integrable_grad_inner φ (show LocallyIntegrable (fun z ↦ Complex.I * w z) volume from
      hw.1.smul Complex.I))
    (integrable_grad_inner φ (show LocallyIntegrable (fun z : ℂ ↦ z) volume from
      continuous_id.locallyIntegrable)),
    sub_sub_cancel_left, integral_grad_inner_id φ, hφ1] at hdiff
  linarith

/-- Counterexample for divergence-free holomorphic perturbations: `z ↦ i z` breaks the weak
single-spiral curl equation when added to any solution `w`. -/
theorem not_isWeakSingleSpiralCurl_add_I_mul_id {a g : ℝ} {w : ℂ → ℂ}
    (hw : IsWeakSingleSpiralCurl a g w) :
    ¬ IsWeakSingleSpiralCurl a g (fun z ↦ w z + Complex.I * z) := fun hadd ↦
  not_isWeakMultiSpiralCurl_add_I_mul_id
    ((isWeakSingleSpiralCurl_iff_multi a g w).mp hw)
    ((isWeakSingleSpiralCurl_iff_multi a g (fun z ↦ w z + Complex.I * z)).mp hadd)

end

end Papers.arxiv_2508_03554
