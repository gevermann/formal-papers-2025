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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_23343.ApproxMethod
public import Papers.arxiv_2511_23343.Parameters
public import TauCeti.Analysis.Complex.Wirtinger.Weyl

import PaperLib.Analysis.Complex.DiskSpace.Bergman
import PaperLib.Analysis.Complex.PlanarHormander.DbarApprox
import PaperLib.Analysis.Complex.SubharmonicGluing.Puncture
import PaperLib.Analysis.Complex.SubharmonicGluing.Radial
import PaperLib.Analysis.Complex.WarschawskiApprox
import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Group.Integral

/-!
# Auxiliary Tools for Extreme-Order Wandering Domains (`arXiv:2511.23343v1`, Corollary)

Paper-specific helper lemmas supporting `OrderExtremes.lean` in formalizing Corollary
(`Boundaries_of_WD_v16.tex`, lines 98–99) for orders `0`, `ρ ≥ 1`, and `⊤` on `U = Metric.ball 0 1`
under standard Lean axioms.

## Main declarations

* `exists_entire_dbar_approx_ball`, `cauchy_deriv_le_of_ball_bound`: Hörmander `∂̄`-approximation on
  arbitrary `EReal` plurisubharmonic weights and Cauchy derivative estimate on balls.
* `logTangentFn`, `tangent_le_of_monotoneOn_deriv`, `isPlurisubharmonicOn_log_tangent_extension`,
  `exists_two_disc_puncture_log_tangent`: log-radial tangent extension and two-disc puncture gluing.
* `IsCollarScaleSeq`, `collar_seq_tau_gt`, `collar_seq_log_log_gt`,
  `collar_seq_collarRadius_bounds`, `collar_seq_midRadius_bounds`: general collar scale sequences
  without `(C1)`.
* `slowExpStep`, `slowExpScaleSeq`, `collarRadius_pos_of_gt`, `unitCircleNetCard`, `unitCircleNet`,
  `unitCircleNet_props`, `frontier_unitBall_accum_unitCircleNet`, `exists_stage_cutoff`: order-`0`
  slow-exponential scale sequence, separated dense boundary nets on `sphere 0 (1 + ρ_k)`, and
  three-disc stage cutoffs.
-/

public section

namespace Papers.arxiv_2511_23343

open Complex Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Laplacian Real Topology

/-! ### 1. Flexible `∂̄`-Approximation, Cauchy Bounds, and Log-Radial Puncture Gluing -/

/-- Entire `∂̄`-approximation with interior and exterior `L^∞` bounds on arbitrary balls for an
`EReal`-valued plurisubharmonic weight `u`. -/
lemma exists_entire_dbar_approx_ball
    {χ : ℂ → ℝ} (hχ_smooth : ContDiff ℝ 1 χ)
    {U : Set ℂ} (hU : IsOpen U) (hχ_zero : ∀ z : ℂ, z ∉ U → χ z = 0)
    (hU_supp : tsupport (fderiv ℝ χ) ⊆ U)
    {h : ℂ → ℂ} (hh_hol : DifferentiableOn ℂ h U)
    {u : ℂ → EReal} (hu : IsPlurisubharmonicOn u Set.univ)
    {I_err : ℝ} (hI_nonneg : 0 ≤ I_err)
    (hg_bot : ∀ᵐ z ∂volume, u z = ⊥ →
      TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z = 0)
    (hg_int : Integrable (fun z ↦
      ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z‖ ^ 2 *
        Real.exp (-(u z).toReal)) volume)
    (hg_bound : 2⁻¹ * ∫ z,
      ‖TauCeti.conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z‖ ^ 2 *
        Real.exp (-(u z).toReal) ≤ I_err ^ 2) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ max 1 (‖z‖ / 3) →
        (∀ w ∈ Metric.ball z r, χ w = 1) →
        ∀ M_u : ℝ, 0 ≤ M_u →
        (∀ w ∈ Metric.ball z r, u w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u w).toReal) ≤ M_u) →
        ‖f z - h z‖ ≤ (2 + 2 * ‖z‖ ^ 2) / r * I_err * M_u) ∧
      (∀ z : ℂ, ∀ r : ℝ, 0 < r → r ≤ 1 →
        (∀ w ∈ Metric.ball z r, χ w = 0) →
        ∀ M_u : ℝ, 0 ≤ M_u →
        (∀ w ∈ Metric.ball z r, u w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u w).toReal) ≤ M_u) →
        ‖f z‖ ≤ (2 + 2 * ‖z‖ ^ 2) / r * I_err * M_u) := by
  let g : ℂ → ℂ := fun z ↦ conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 * h z
  have hχ_c_smooth : ContDiff ℝ 1 (fun w ↦ (χ w : ℂ)) := ofRealCLM.contDiff.comp hχ_smooth
  have hg_cont : Continuous fun z ↦ conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 :=
    continuous_iff_continuousAt.2 fun z ↦
      (hχ_c_smooth.contDiffAt.conjWirtingerDeriv_apply (m := 0) (by norm_num) 1).continuousAt
  have hg_supp_eq : ∀ z : ℂ, z ∉ tsupport (fderiv ℝ χ) →
      conjWirtingerDeriv (fun w ↦ (χ w : ℂ)) z 1 = 0 := fun z hz ↦ by
    have hf0 : fderiv ℝ χ z = 0 := (notMem_tsupport_iff_eventuallyEq.1 hz).self_of_nhds
    have hfd_c : fderiv ℝ (fun w ↦ (χ w : ℂ)) z = ofRealCLM.comp (fderiv ℝ χ z) :=
      (ofRealCLM.hasFDerivAt.comp z (hχ_smooth.differentiable one_ne_zero z).hasFDerivAt).fderiv
    rw [TauCeti.conjWirtingerDeriv_apply, hfd_c, hf0]; simp
  have h_tsupp_chi : tsupport χ ⊆ U := by
    intro z hz; by_contra hzU
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1
      (notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hzU (hU_supp hm))
    have hconst : ∀ w ∈ ball z δ, χ w = 0 := fun w hw ↦ by
      have h_eq := (convex_ball z δ).is_const_of_fderivWithin_eq_zero
        (hχ_smooth.differentiable one_ne_zero).differentiableOn
        (fun y hy ↦ by rw [fderivWithin_of_isOpen isOpen_ball hy]; exact hδ_sub hy)
        (mem_ball_self hδ) hw
      rw [← h_eq, hχ_zero z hzU]
    exact (notMem_tsupport_iff_eventuallyEq.2
      (Filter.mem_of_superset (ball_mem_nhds z hδ) hconst)) hz
  have hg_meas : AEStronglyMeasurable g volume := by
    have h_ind : g = U.indicator g := by
      ext z; by_cases hz : z ∈ U
      · simp [indicator_of_mem hz]
      · simp [g, indicator_of_notMem hz, hg_supp_eq z fun hm ↦ hz (hU_supp hm)]
    rw [h_ind]
    exact (aestronglyMeasurable_indicator_iff hU.measurableSet).2
      ((hg_cont.continuousOn.mul hh_hol.continuousOn).aestronglyMeasurable hU.measurableSet)
  obtain ⟨β, hβ_meas, hβ_l2loc, hβ_weak, hβ_bot, hβ_int, hβ_le⟩ :=
    hormander_dbar_l2_ereal hu hg_meas hg_bot hg_int
  let χh : ℂ → ℂ := fun z ↦ (χ z : ℂ) * h z
  have hχh_c1 : ContDiff ℝ 1 χh := by
    rw [contDiff_iff_contDiffAt]; intro z; by_cases hzU : z ∈ U
    · exact hχ_c_smooth.contDiffAt.mul
        ((hh_hol.contDiffOn hU).contDiffAt (hU.mem_nhds hzU) |>.restrict_scalars ℝ)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hzU (h_tsupp_chi hm)] with w hw
      simp [χh, hw]
  have hχh_deriv : ∀ z : ℂ, conjWirtingerDeriv χh z 1 = g z := fun z ↦ by
    by_cases hzU : z ∈ U
    · have hc_hd := (hχ_c_smooth.differentiable one_ne_zero z).hasFDerivAt
      have hh_hd := ((hh_hol.differentiableAt (hU.mem_nhds hzU)).hasFDerivAt).restrictScalars ℝ
      have hfd : fderiv ℝ χh z = (χ z : ℂ) • (fderiv ℂ h z).restrictScalars ℝ +
          h z • fderiv ℝ (fun w ↦ (χ w : ℂ)) z := (hc_hd.mul hh_hd).fderiv
      rw [TauCeti.conjWirtingerDeriv_apply, hfd]
      simp only [g, TauCeti.conjWirtingerDeriv_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_restrictScalars', smul_eq_mul]
      have h_hol_c : (fderiv ℂ h z) (I * 1) = I * (fderiv ℂ h z) 1 := by simp
      rw [h_hol_c]; ring_nf; rw [Complex.I_sq]; ring
    · have hev : χh =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        have hnot : z ∉ tsupport χ := fun hm ↦ hzU (h_tsupp_chi hm)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with w hw
        simp [χh, hw]
      have hfd0 : fderiv ℝ χh z = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply 0
      rw [TauCeti.conjWirtingerDeriv_apply, hfd0]
      simp [g, hg_supp_eq z fun hm ↦ hzU (hU_supp hm)]
  have hχh_weak : HasWeakConjWirtingerDerivOn volume ⊤ χh g := by
    have h1 := TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn (μ := (volume : Measure ℂ))
      (Ω := (⊤ : Opens ℂ)) hχh_c1.contDiffOn
    convert h1 using 1; ext z; exact (hχh_deriv z).symm
  have hf_weak : HasWeakConjWirtingerDerivOn volume ⊤ (fun z ↦ χh z - β z) 0 := by
    convert hχh_weak.sub hβ_weak using 1; ext z; simp [g]
  obtain ⟨f, hf_hol, hf_ae⟩ := hf_weak.exists_differentiableOn_ae_eq
  have hf_entire : Differentiable ℂ f := fun z ↦
    (hf_hol z (mem_univ z)).differentiableAt Filter.univ_mem
  have h_weighted_I :
      ∫ z, ‖β z‖ ^ 2 / (1 + ‖z‖ ^ 2) ^ 2 * Real.exp (-(u z).toReal) ≤ I_err ^ 2 :=
    hβ_le.trans hg_bound
  have h_sqrt_pi_ge : (3 / 2 : ℝ) ≤ √Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_nonneg]; linarith [Real.pi_gt_three]
  have h_div_pi : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) ≤ (2 + 2 * ‖z‖ ^ 2) / r := fun z r hr ↦ by
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ hr.le
    rw [div_le_iff₀ (Real.sqrt_pos.2 Real.pi_pos)]
    nlinarith [sq_nonneg ‖z‖]
  have h_ball_l2 : ∀ (z : ℂ) (r M_u : ℝ), 0 < r → r ≤ max 1 (‖z‖ / 3) → 0 ≤ M_u →
      (∀ w ∈ ball z r, u w ≠ ⊥ → Real.exp ((2⁻¹ : ℝ) * (u w).toReal) ≤ M_u) →
      IntegrableOn (fun w ↦ ‖β w‖ ^ 2) (ball z r) volume ∧
      ∫ w in ball z r, ‖β w‖ ^ 2 ≤ ((3 + 2 * ‖z‖ ^ 2) * M_u) ^ 2 * I_err ^ 2 := by
    intro z r M_u hr hr_max hM_u_nn hM_u
    have hl2 :=
      (hβ_l2loc (closedBall z r) (isCompact_closedBall z r)).mono_set ball_subset_closedBall
    refine ⟨hl2, ?_⟩
    have h_rad : ∀ w ∈ ball z r, 1 + ‖w‖ ^ 2 ≤ 3 + 2 * ‖z‖ ^ 2 := fun w hw ↦ by
      have hwr : ‖w - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
      have hw_norm : ‖w‖ ≤ ‖z‖ + r := (norm_le_norm_add_norm_sub' w z).trans (by linarith)
      rcases le_max_iff.1 hr_max with hr1 | hrz
      · have hsq : ‖w‖ ^ 2 ≤ (‖z‖ + 1) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hw_norm.trans (by linarith)) 2
        nlinarith [sq_nonneg (‖z‖ - 1)]
      · have hsq : ‖w‖ ^ 2 ≤ (4 / 3 * ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hw_norm.trans (by linarith)) 2
        nlinarith [sq_nonneg ‖z‖]
    let M_w : ℝ := (3 + 2 * ‖z‖ ^ 2) * M_u
    have hmono : ∫ w in ball z r, ‖β w‖ ^ 2 ≤ ∫ w in ball z r, M_w ^ 2 *
        (‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal)) := by
      refine integral_mono_ae hl2 (hβ_int.integrableOn.const_mul (M_w ^ 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hβ_bot] with w hw hbot
      by_cases hzu : u w = ⊥
      · simp [hbot hzu]
      · have hbw : (1 + ‖w‖ ^ 2) * Real.exp ((2⁻¹ : ℝ) * (u w).toReal) ≤ M_w :=
          mul_le_mul (h_rad w hw) (hM_u w hw hzu) (Real.exp_nonneg _) (by positivity)
        have hbw_sq : (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (u w).toReal ≤ M_w ^ 2 := by
          calc (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (u w).toReal
              = ((1 + ‖w‖ ^ 2) * Real.exp ((2⁻¹ : ℝ) * (u w).toReal)) ^ 2 := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
            _ ≤ M_w ^ 2 := pow_le_pow_left₀ (by positivity) hbw 2
        have h1 : 1 ≤ M_w ^ 2 * (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-(u w).toReal)) := by
          calc (1 : ℝ) = ((1 + ‖w‖ ^ 2) ^ 2 * Real.exp (u w).toReal) *
                (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-(u w).toReal)) := by
                  rw [Real.exp_neg]
                  field_simp [(by positivity : (1 + ‖w‖ ^ 2) ^ 2 ≠ 0), (Real.exp_pos _).ne']
            _ ≤ M_w ^ 2 * (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-(u w).toReal)) :=
                mul_le_mul_of_nonneg_right hbw_sq (by positivity)
        calc ‖β w‖ ^ 2 = ‖β w‖ ^ 2 * 1 := (mul_one _).symm
          _ ≤ ‖β w‖ ^ 2 * (M_w ^ 2 * (((1 + ‖w‖ ^ 2) ^ 2)⁻¹ * Real.exp (-(u w).toReal))) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = M_w ^ 2 * (‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal)) := by
              rw [div_eq_mul_inv]; ring
    rw [integral_const_mul] at hmono
    have h_sub : ∫ w in ball z r, ‖β w‖ ^ 2 / (1 + ‖w‖ ^ 2) ^ 2 * Real.exp (-(u w).toReal) ≤
        I_err ^ 2 :=
      (setIntegral_le_integral hβ_int (ae_of_all _ fun _ ↦ by positivity)).trans h_weighted_I
    exact hmono.trans (mul_le_mul_of_nonneg_left h_sub (sq_nonneg M_w))
  refine ⟨f, hf_entire, ?_, ?_⟩
  · intro z r hr hr_max hχ1 M_u hM_u_nn hM_u
    have hU_ball : ball z r ⊆ U := fun w hw ↦ by
      by_contra hwU; linarith [hχ_zero w hwU, hχ1 w hw]
    have hβ_hol : DifferentiableOn ℂ (fun w ↦ χh w - f w) (ball z r) :=
      ((hh_hol.mono hU_ball).congr fun w hw ↦ by simp [χh, hχ1 w hw]).sub
        (hf_entire.differentiableOn.mono (subset_univ _))
    have h_eq_ae : β =ᵐ[volume.restrict (ball z r)] fun w ↦ χh w - f w := by
      have hf_ae' : (fun w ↦ χh w - β w) =ᵐ[volume] f := by
        simpa [Measure.restrict_univ] using hf_ae
      filter_upwards [ae_restrict_of_ae hf_ae'] with w hw
      linear_combination -hw
    obtain ⟨hl2_β, h_int_eq⟩ := h_ball_l2 z r M_u hr hr_max hM_u_nn hM_u
    have h_l2_eq : IntegrableOn (fun w ↦ ‖χh w - f w‖ ^ 2) (ball z r) volume ∧
        ∫ w in ball z r, ‖χh w - f w‖ ^ 2 = ∫ w in ball z r, ‖β w‖ ^ 2 :=
      ⟨hl2_β.congr (h_eq_ae.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]),
        integral_congr_ae (h_eq_ae.symm.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw])⟩
    have hmv := Complex.norm_le_inv_pi_radius_mul_sqrt_l2_of_differentiableOn_ball
      hr hβ_hol h_l2_eq.1
    rw [h_l2_eq.2] at hmv
    have h_sqrt_int : √(∫ w in ball z r, ‖β w‖ ^ 2) ≤ (3 + 2 * ‖z‖ ^ 2) * M_u * I_err := by
      calc √(∫ w in ball z r, ‖β w‖ ^ 2) ≤ √(((3 + 2 * ‖z‖ ^ 2) * M_u * I_err) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [h_int_eq])
        _ = (3 + 2 * ‖z‖ ^ 2) * M_u * I_err := Real.sqrt_sq (by positivity)
    have h_step1 : ‖f z - h z‖ ≤ (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) * I_err * M_u := by
      have h_f_sub_h : ‖f z - h z‖ = ‖χh z - f z‖ := by
        rw [← norm_neg (χh z - f z)]; simp [χh, hχ1 z (mem_ball_self hr)]
      calc ‖f z - h z‖ = ‖χh z - f z‖ := h_f_sub_h
        _ ≤ (Real.pi * r ^ 2)⁻¹ * (√(Real.pi * r ^ 2) * √(∫ w in ball z r, ‖β w‖ ^ 2)) := hmv
        _ = (√Real.pi * r)⁻¹ * √(∫ w in ball z r, ‖β w‖ ^ 2) := by
              rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hr.le]
              field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne', hr.ne']
              rw [Real.sq_sqrt Real.pi_nonneg]
        _ ≤ (√Real.pi * r)⁻¹ * ((3 + 2 * ‖z‖ ^ 2) * M_u * I_err) :=
              mul_le_mul_of_nonneg_left h_sqrt_int (by positivity)
        _ = (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) * I_err * M_u := by ring
    exact h_step1.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h_div_pi z r hr) hI_nonneg) hM_u_nn
  · intro z r hr0 hr1 hχ0 M_u hM_u_nn hM_u
    have h_l2_f : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) (ball z r) volume :=
      (hf_entire.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall z r) |>.mono_set ball_subset_closedBall
    have hmv := Complex.norm_le_inv_pi_radius_mul_sqrt_l2_of_differentiableOn_ball hr0
      (hf_entire.differentiableOn.mono (subset_univ _)) h_l2_f
    have h_f_ae : (fun w ↦ ‖f w‖ ^ 2) =ᵐ[volume.restrict (ball z r)] fun w ↦ ‖β w‖ ^ 2 := by
      have hf_ae' : f =ᵐ[volume] fun w ↦ χh w - β w := by
        simpa [Measure.restrict_univ] using hf_ae.symm
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hf_ae'] with w hw hfw
      rw [hfw]; simp [χh, hχ0 w hw]
    obtain ⟨_, h_int_eq⟩ := h_ball_l2 z r M_u hr0 (hr1.trans (le_max_left _ _)) hM_u_nn hM_u
    have h_sqrt_int : √(∫ w in ball z r, ‖f w‖ ^ 2) ≤ (3 + 2 * ‖z‖ ^ 2) * M_u * I_err := by
      rw [integral_congr_ae h_f_ae]
      calc √(∫ w in ball z r, ‖β w‖ ^ 2) ≤ √(((3 + 2 * ‖z‖ ^ 2) * M_u * I_err) ^ 2) :=
            Real.sqrt_le_sqrt (by linarith [h_int_eq])
        _ = (3 + 2 * ‖z‖ ^ 2) * M_u * I_err := Real.sqrt_sq (by positivity)
    have h_step1 : ‖f z‖ ≤ (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) * I_err * M_u :=
      calc ‖f z‖ ≤ (Real.pi * r ^ 2)⁻¹ * (√(Real.pi * r ^ 2) *
              √(∫ w in ball z r, ‖f w‖ ^ 2)) := hmv
        _ = (√Real.pi * r)⁻¹ * √(∫ w in ball z r, ‖f w‖ ^ 2) := by
              rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hr0.le]
              field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne', hr0.ne']
              rw [Real.sq_sqrt Real.pi_nonneg]
        _ ≤ (√Real.pi * r)⁻¹ * ((3 + 2 * ‖z‖ ^ 2) * M_u * I_err) :=
              mul_le_mul_of_nonneg_left h_sqrt_int (by positivity)
        _ = (3 + 2 * ‖z‖ ^ 2) / (√Real.pi * r) * I_err * M_u := by ring
    exact h_step1.trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h_div_pi z r hr0) hI_nonneg) hM_u_nn

/-- Cauchy derivative estimate at the center of a disc on which `‖F w‖ ≤ M`. -/
lemma cauchy_deriv_le_of_ball_bound {F : ℂ → ℂ} {z₀ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (ball z₀ R)) (hM : ∀ w ∈ ball z₀ R, ‖F w‖ ≤ M) :
    ‖deriv F z₀‖ ≤ M / R := by
  let G : ℂ → ℂ := fun ζ ↦ ζ + F (z₀ + ζ)
  have hG_diff : DifferentiableOn ℂ G (ball 0 R) := by
    refine differentiableOn_id.add (hF.comp (differentiableOn_const z₀ |>.add differentiableOn_id)
      fun ζ hζ ↦ ?_)
    simpa [mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hζ
  have hG_bd : ∀ ζ ∈ ball (0 : ℂ) R, ‖G ζ - (ζ + 0)‖ ≤ M := fun ζ hζ ↦ by
    have hz : z₀ + ζ ∈ ball z₀ R := by
      simpa [mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hζ
    simpa [G] using hM (z₀ + ζ) hz
  have hc := Complex.norm_deriv_sub_one_le_of_norm_sub_affine_le (r := 0) (z := 0) le_rfl hR
    hG_diff hG_bd (mem_closedBall_self le_rfl)
  have hF_at : DifferentiableAt ℂ F z₀ :=
    hF.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hG_hd : HasDerivAt G (1 + deriv F z₀) 0 := by
    have hcomp : HasDerivAt (fun ζ : ℂ ↦ F (z₀ + ζ)) (deriv F z₀ * 1) 0 :=
      hF_at.hasDerivAt.comp_of_eq (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z₀) (by simp)
    rw [mul_one] at hcomp
    exact (hasDerivAt_id (0 : ℂ)).add hcomp
  simpa [hG_hd.deriv] using hc

/-- Tangent-line extension below `s₀` for a convex log-radial potential `g`. -/
noncomputable def logTangentFn (g g' : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  if s ≤ s₀ then g s₀ + g' s₀ * (s - s₀) else g s

/-- Unapplied definitional equation for `logTangentFn`. -/
theorem logTangentFn_def : logTangentFn = fun g g' s₀ s ↦
    if s ≤ s₀ then g s₀ + g' s₀ * (s - s₀) else g s := by rfl

/-- Applied definitional equation for `logTangentFn`. -/
@[simp]
theorem logTangentFn_apply (g g' : ℝ → ℝ) (s₀ s : ℝ) :
    logTangentFn g g' s₀ s = if s ≤ s₀ then g s₀ + g' s₀ * (s - s₀) else g s := by rfl

/-- On `[s_lo, s₀]`, the tangent line at `s₀` lies below `g s` when `g'` is monotone. -/
lemma tangent_le_of_monotoneOn_deriv {g g' : ℝ → ℝ} {s_lo s s₀ : ℝ}
    (hs_lo : s_lo ≤ s) (hs : s ≤ s₀)
    (hg : ∀ t ∈ Icc s_lo s₀, HasDerivAt g (g' t) t)
    (hg' : MonotoneOn g' (Ici s_lo)) :
    g s₀ + g' s₀ * (s - s₀) ≤ g s := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · simp
  · have hcont : ContinuousOn g (Icc s s₀) := fun t ht ↦
      (hg t ⟨hs_lo.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont
      (fun t ht ↦ hg t ⟨hs_lo.trans ht.1.le, ht.2.le⟩)
    have hξ_le : g' ξ ≤ g' s₀ := hg' (hs_lo.trans hξ.1.le) (hs_lo.trans hs) hξ.2.le
    have hdiff_pos : 0 < s₀ - s := sub_pos.mpr hlt
    rw [eq_div_iff hdiff_pos.ne'] at hslope
    nlinarith

/-- Global plurisubharmonicity on `ℂ` of the log-radial tangent extension with `-∞` at `0`. -/
lemma isPlurisubharmonicOn_log_tangent_extension {g g' : ℝ → ℝ} {s₀ : ℝ}
    (hg : ∀ s, s₀ ≤ s → HasDerivAt g (g' s) s) (hg'_mono : MonotoneOn g' (Ici s₀))
    (hg'_pos : 0 < g' s₀) :
    IsPlurisubharmonicOn
      (fun z : ℂ ↦ if z = 0 then (⊥ : EReal) else (logTangentFn g g' s₀ (Real.log ‖z‖) : EReal))
      Set.univ := by
  let h : ℝ → ℝ := logTangentFn g g' s₀
  let h' : ℝ → ℝ := fun s ↦ if s ≤ s₀ then g' s₀ else g' s
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (h' s) s := fun s ↦ by
    let L : ℝ → ℝ := fun t ↦ g s₀ + g' s₀ * (t - s₀)
    have hL_deriv : ∀ x : ℝ, HasDerivAt L (g' s₀) x := fun x ↦ by
      simpa [L] using ((hasDerivAt_id x).sub_const s₀).const_mul (g' s₀) |>.const_add (g s₀)
    rcases lt_trichotomy s s₀ with hlt | heq | hgt
    · have hev : h =ᶠ[𝓝 s] L := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
        simp [h, L, ht.le]
      simpa [h', hlt.le] using (hL_deriv s).congr_of_eventuallyEq hev
    · subst heq
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      have hleft_slope : Tendsto (slope L s) (𝓝[<] s) (𝓝 (g' s)) :=
        (hasDerivAt_iff_tendsto_slope_left_right.mp (hL_deriv s)).1
      have hleft : Tendsto (slope h s) (𝓝[<] s) (𝓝 (g' s)) := by
        refine hleft_slope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [slope, h, L, ht.le]
      have hright_slope : Tendsto (slope g s) (𝓝[>] s) (𝓝 (g' s)) :=
        (hasDerivAt_iff_tendsto_slope_left_right.mp (hg s le_rfl)).2
      have hright : Tendsto (slope h s) (𝓝[>] s) (𝓝 (g' s)) := by
        refine hright_slope.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hst : s < t := ht
        simp [slope, h, not_le.mpr hst]
      simpa [h'] using And.intro hleft hright
    · have hev : h =ᶠ[𝓝 s] g := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
        simp [h, not_le.mpr ht]
      simpa [h', not_le.mpr hgt] using (hg s hgt.le).congr_of_eventuallyEq hev
  have hh_diff : Differentiable ℝ h := fun s ↦ (hh_deriv s).differentiableAt
  have hh_deriv_eq : deriv h = h' := funext fun s ↦ (hh_deriv s).deriv
  have hh'_mono : Monotone h' := by
    intro a b hab
    dsimp only [h']
    split_ifs with ha hb hb
    · exact le_rfl
    · exact hg'_mono le_rfl (lt_of_not_ge hb).le (lt_of_not_ge hb).le
    · exact absurd (hab.trans hb) ha
    · exact hg'_mono (lt_of_not_ge ha).le (lt_of_not_ge hb).le hab
  have hh_conv : ConvexOn ℝ Set.univ h :=
    Monotone.convexOn_univ_of_deriv hh_diff (by rw [hh_deriv_eq]; exact hh'_mono)
  have hh_mono : Monotone h := monotone_of_deriv_nonneg hh_diff fun s ↦ by
    rw [hh_deriv_eq]; dsimp only [h']; split_ifs with hs
    · exact hg'_pos.le
    · exact hg'_pos.le.trans (hg'_mono le_rfl (lt_of_not_ge hs).le (lt_of_not_ge hs).le)
  have hh_bot : Tendsto h atBot atBot := by
    have hev : h =ᶠ[atBot] fun s ↦ g s₀ + g' s₀ * (s - s₀) := by
      filter_upwards [eventually_le_atBot s₀] with s hs
      simp [h, hs]
    have hsub : Tendsto (fun s : ℝ ↦ s - s₀) atBot atBot := by
      simpa [sub_eq_add_neg] using
        tendsto_id.atBot_add (tendsto_const_nhds : Tendsto (fun _ ↦ -s₀) atBot (𝓝 (-s₀)))
    exact (tendsto_atBot_add_const_left _ (g s₀) (hsub.const_mul_atBot hg'_pos)).congr' hev.symm
  exact Complex.isPlurisubharmonicOn_comp_log_norm_of_convexOn_univ_tendsto_bot
    hh_conv hh_mono hh_bot

/-- Two-disc puncture gluing combined with a log-radial tangent extension inside `ball 0 (τ / 3)`.
Agreeing with `u_outer` on `{τ / 4 < ‖z‖}` outside `ball (τ : ℂ) r_p ∪ ball (-(τ : ℂ)) r_p`
ensures agreement on all three stage cutoff annuli. -/
lemma exists_two_disc_puncture_log_tangent
    {τ r_p m : ℝ} {u_outer : ℂ → ℝ} {g g' : ℝ → ℝ}
    (hτ : 0 < τ) (hr_p0 : 0 < r_p) (hr_p4 : r_p ≤ τ / 4) (hm : 0 ≤ m)
    (hu_cont : Continuous u_outer)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u_outer z : EReal)) Set.univ)
    (hu_c2 : ∀ c ∈ ({(τ : ℂ), -(τ : ℂ)} : Set ℂ),
      ContDiffOn ℝ 2 u_outer (ball c r_p) ∧ ∀ z ∈ ball c r_p, m ≤ Δ u_outer z)
    (hu_log : ∀ z : ℂ, τ / 4 < ‖z‖ → ‖z‖ < τ / 3 → u_outer z = g (Real.log ‖z‖))
    (hg : ∀ s, Real.log (τ / 4) ≤ s → HasDerivAt g (g' s) s)
    (hg'_mono : MonotoneOn g' (Ici (Real.log (τ / 4))))
    (hg'_pos : 0 < g' (Real.log (τ / 4))) :
    ∃ u : ℂ → EReal,
      IsPlurisubharmonicOn u Set.univ ∧
      (∀ z : ℂ, τ / 4 < ‖z‖ → z ∉ ball (τ : ℂ) r_p → z ∉ ball (-(τ : ℂ)) r_p →
        u z = (u_outer z : EReal)) ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < τ / 3 →
        u z = (logTangentFn g g' (Real.log (τ / 4)) (Real.log ‖z‖) : EReal)) ∧
      u 0 = ⊥ ∧
      (∀ c ∈ ({(τ : ℂ), -(τ : ℂ)} : Set ℂ), ∀ δ ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball c (δ * r_p),
        u z ≤ ((sSup (u_outer '' closedBall c r_p) -
          punctureConstC * r_p ^ 2 * m * Real.log (1 / δ) : ℝ) : EReal)) ∧
      (∀ c ∈ ({(τ : ℂ), -(τ : ℂ)} : Set ℂ), ∀ z ∈ ball c r_p,
        u z ≤ ((sSup (u_outer '' closedBall c r_p) : ℝ) : EReal)) := by
  let cs : Fin 2 → ℂ := ![((τ : ℝ) : ℂ), -((τ : ℝ) : ℂ)]
  have hdisj : Pairwise fun j k : Fin 2 ↦
      Disjoint (closedBall (cs j) r_p) (closedBall (cs k) r_p) := fun j k hne ↦ by
    refine Set.disjoint_left.mpr fun z hj hk ↦ ?_
    have hdj := mem_closedBall.mp hj
    have hdk := mem_closedBall.mp hk
    have hdc : 2 * τ ≤ dist (cs j) (cs k) := by
      fin_cases j <;> fin_cases k
      · exact absurd rfl hne
      · change 2 * τ ≤ dist (τ : ℂ) (-(τ : ℂ))
        rw [dist_eq_norm, show (τ : ℂ) - -(τ : ℂ) = ((2 * τ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      · change 2 * τ ≤ dist (-(τ : ℂ)) (τ : ℂ)
        rw [dist_eq_norm, show -(τ : ℂ) - (τ : ℂ) = ((-(2 * τ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      · exact absurd rfl hne
    have htri := dist_triangle (cs j) z (cs k)
    rw [dist_comm (cs j) z] at htri
    linarith
  have hcs_mem : ∀ j : Fin 2, cs j ∈ ({(τ : ℂ), -(τ : ℂ)} : Set ℂ) := fun j ↦ by
    fin_cases j <;> simp [cs]
  obtain ⟨v_punc, hv_psh, hv_out, hv_in⟩ := puncture_lemma_fin (ι := Fin 2)
    (fun _ ↦ hr_p0) (fun _ ↦ hm) hdisj hu_cont hu_psh
    (fun j ↦ (hu_c2 (cs j) (hcs_mem j)).1)
    (fun j z hz ↦ (hu_c2 (cs j) (hcs_mem j)).2 z hz)
  let s₀ : ℝ := Real.log (τ / 4)
  let u_tan : ℂ → EReal :=
    fun z ↦ if z = 0 then (⊥ : EReal) else (logTangentFn g g' s₀ (Real.log ‖z‖) : EReal)
  have hu_tan_psh : IsPlurisubharmonicOn u_tan Set.univ :=
    isPlurisubharmonicOn_log_tangent_extension hg hg'_mono hg'_pos
  let u : ℂ → EReal := fun z ↦ if ‖z‖ < τ / 3 then u_tan z else v_punc z
  have h_no_hit : ∀ z : ℂ, ‖z‖ < τ / 3 → ∀ j : Fin 2, z ∉ ball (cs j) r_p := by
    intro z hz j hjb
    have hd : ‖cs j‖ = τ := by
      fin_cases j <;> simp [cs, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    have htri := norm_sub_norm_le (cs j) z
    rw [norm_sub_rev, ← dist_eq_norm] at htri
    linarith [mem_ball.mp hjb]
  have h_overlap : ∀ z : ℂ, τ / 4 < ‖z‖ → ‖z‖ < τ / 3 → u_tan z = v_punc z := by
    intro z hz4 hz3
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hlog : s₀ < Real.log ‖z‖ := Real.log_lt_log (by linarith) hz4
    rw [hv_out z (h_no_hit z hz3)]
    simp [u_tan, hzne, logTangentFn, not_le.mpr hlog, hu_log z hz4 hz3]
  have hu_psh_univ : IsPlurisubharmonicOn u Set.univ := by
    refine isPlurisubharmonicOn_of_locally isOpen_univ fun z _ ↦ ?_
    by_cases hz : ‖z‖ < τ / 3
    · refine ⟨ball 0 (τ / 3), isOpen_ball, mem_ball_zero_iff.mpr hz, subset_univ _, ?_⟩
      exact (hu_tan_psh.mono (subset_univ _)).congr fun w hw ↦ by
        simp [u, mem_ball_zero_iff.mp hw]
    · have hz4 : τ / 4 < ‖z‖ := by linarith [not_lt.mp hz]
      let U₂ : Set ℂ := {w : ℂ | τ / 4 < ‖w‖}
      have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_norm
      refine ⟨U₂, hU₂, hz4, subset_univ _, ?_⟩
      refine (hv_psh.mono (subset_univ _)).congr fun w hw ↦ ?_
      dsimp only [u]
      split_ifs with hw3
      · exact (h_overlap w hw hw3).symm
      · rfl
  refine ⟨u, hu_psh_univ, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz4 hnt hnm
    have hall : ∀ j : Fin 2, z ∉ ball (cs j) r_p := fun j ↦ by
      fin_cases j
      · simpa [cs] using hnt
      · simpa [cs] using hnm
    by_cases hz3 : ‖z‖ < τ / 3
    · simp only [u, ite_eq_left hz3]
      rw [h_overlap z hz4 hz3, hv_out z hall]
    · simp only [u, ite_eq_right hz3, hv_out z hall]
  · intro z hzne hz3
    simp [u, hz3, u_tan, hzne, s₀]
  · simp [u, u_tan, hτ]
  · intro c hc δ hδ z hz
    have hc_norm : ‖c‖ = τ := by
      rcases hc with rfl | rfl <;> simp [Complex.norm_real, Real.norm_of_nonneg hτ.le]
    have hzr : ‖z - c‖ < r_p := by
      have h1 : dist z c < δ * r_p := mem_ball.mp hz
      rw [dist_eq_norm] at h1
      exact h1.trans (mul_lt_of_lt_one_left hr_p0 hδ.2)
    have hnot : ¬ ‖z‖ < τ / 3 := by
      have htri := norm_sub_norm_le c z
      rw [norm_sub_rev] at htri
      linarith
    simp only [u, ite_eq_right (fun h ↦ absurd h hnot)]
    rcases hc with rfl | rfl
    · exact hv_in 0 δ hδ z hz
    · exact hv_in 1 δ hδ z hz
  · intro c hc z hz
    have hdrop : ∀ d0 ∈ Ioo (0 : ℝ) 1,
        (sSup (u_outer '' closedBall c r_p) -
          punctureConstC * r_p ^ 2 * m * Real.log (1 / d0) : ℝ) ≤
          sSup (u_outer '' closedBall c r_p) := fun d0 hd0 ↦ by
      have hlog : 0 ≤ Real.log (1 / d0) :=
        Real.log_nonneg ((one_le_div hd0.1).mpr hd0.2.le)
      have hc0 := punctureConstC_pos.le
      nlinarith [mul_nonneg (mul_nonneg hc0 (sq_nonneg r_p)) (mul_nonneg hm hlog)]
    have hc_norm : ‖c‖ = τ := by
      rcases hc with rfl | rfl <;> simp [Complex.norm_real, Real.norm_of_nonneg hτ.le]
    rcases eq_or_ne z c with hzc | hne
    · rw [hzc]
      have hnot : ¬ ‖c‖ < τ / 3 := by linarith
      have h1 : u c ≤ ((sSup (u_outer '' closedBall c r_p) -
          punctureConstC * r_p ^ 2 * m * Real.log (1 / (1 / 2 : ℝ)) : ℝ) : EReal) := by
        simp only [u, ite_eq_right (fun h ↦ absurd h hnot)]
        rcases hc with rfl | rfl
        · exact hv_in 0 (1 / 2) ⟨by norm_num, by norm_num⟩ _ (mem_ball_self (by positivity))
        · exact hv_in 1 (1 / 2) ⟨by norm_num, by norm_num⟩ _ (mem_ball_self (by positivity))
      exact h1.trans (EReal.coe_le_coe_iff.mpr (hdrop _ ⟨by norm_num, by norm_num⟩))
    · let δ : ℝ := (‖z - c‖ / r_p + 1) / 2
      have hpos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hlt : ‖z - c‖ < r_p := by simpa [mem_ball, dist_eq_norm] using hz
      have hδ : δ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [δ]; positivity, by
        dsimp [δ]; nlinarith [(div_lt_one hr_p0).mpr hlt]⟩
      have hzδ : z ∈ ball c (δ * r_p) := by
        rw [mem_ball, dist_eq_norm]
        dsimp [δ]
        have hmul : (‖z - c‖ / r_p + 1) / 2 * r_p = (‖z - c‖ + r_p) / 2 := by
          field_simp [hr_p0.ne']
        rw [hmul]; linarith
      have hnot : ¬ ‖z‖ < τ / 3 := by
        have htri := norm_sub_norm_le c z
        rw [norm_sub_rev] at htri; linarith
      have h1 : u z ≤ ((sSup (u_outer '' closedBall c r_p) -
          punctureConstC * r_p ^ 2 * m * Real.log (1 / δ) : ℝ) : EReal) := by
        simp only [u, ite_eq_right (fun h ↦ absurd h hnot)]
        rcases hc with rfl | rfl
        · exact hv_in 0 δ hδ z hzδ
        · exact hv_in 1 δ hδ z hzδ
      exact h1.trans (EReal.coe_le_coe_iff.mpr (hdrop δ hδ))

/-! ### 2. Collar Scale Sequences, Circle Boundary Nets, and Stage Cutoffs -/

/-- Collar scale sequence predicate requiring `exp (exp 8) < τ 1`, monotonicity, and the `(C2)`
log-log doubling ratio `log (log (τ k)) / log (log (τ (k + 1))) ≤ 1 / 2` for `k ≥ 1`. -/
def IsCollarScaleSeq (τ : ℕ → ℝ) : Prop :=
  Real.exp (Real.exp 8) < τ 1 ∧
  (∀ k : ℕ, 1 ≤ k → τ k ≤ τ (k + 1)) ∧
  (∀ k : ℕ, 1 ≤ k → Real.log (Real.log (τ k)) / Real.log (Real.log (τ (k + 1))) ≤ 1 / 2)

/-- Unapplied definitional equation for `IsCollarScaleSeq`. -/
theorem isCollarScaleSeq_def : IsCollarScaleSeq = fun τ ↦
    Real.exp (Real.exp 8) < τ 1 ∧
    (∀ k : ℕ, 1 ≤ k → τ k ≤ τ (k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → Real.log (Real.log (τ k)) / Real.log (Real.log (τ (k + 1))) ≤ 1 / 2) := by
  rfl

/-- Characterization of `IsCollarScaleSeq`. -/
@[simp]
theorem isCollarScaleSeq_iff (τ : ℕ → ℝ) : IsCollarScaleSeq τ ↔
    Real.exp (Real.exp 8) < τ 1 ∧
    (∀ k : ℕ, 1 ≤ k → τ k ≤ τ (k + 1)) ∧
    (∀ k : ℕ, 1 ≤ k → Real.log (Real.log (τ k)) / Real.log (Real.log (τ (k + 1))) ≤ 1 / 2) := by
  rfl

/-- Initial lower bound `exp (exp 8) < τ 1` of a collar scale sequence. -/
theorem IsCollarScaleSeq.tau_one_gt {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) :
    Real.exp (Real.exp 8) < τ 1 := hτ.1

/-- Monotonicity `τ k ≤ τ (k + 1)` (`k ≥ 1`) of a collar scale sequence. -/
theorem IsCollarScaleSeq.tau_mono {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) :
    ∀ k : ℕ, 1 ≤ k → τ k ≤ τ (k + 1) := hτ.2.1

/-- Log-log doubling bound `(C2)` of a collar scale sequence. -/
theorem IsCollarScaleSeq.log_log_ratio {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) :
    ∀ k : ℕ, 1 ≤ k →
      Real.log (Real.log (τ k)) / Real.log (Real.log (τ (k + 1))) ≤ 1 / 2 := hτ.2.2

/-- Lower bound `exp (exp 8) < τ k` for every `k ≥ 1` of a collar scale sequence. -/
lemma collar_seq_tau_gt {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (Real.exp 8) < τ k := by
  induction hk with
  | refl => exact hτ.tau_one_gt
  | @step m hm ih => exact lt_of_lt_of_le ih (hτ.tau_mono m hm)

/-- Lower bound `8 < log (log (τ k))` for every `k ≥ 1` of a collar scale sequence. -/
lemma collar_seq_log_log_gt {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) {k : ℕ}
    (hk : 1 ≤ k) : 8 < Real.log (Real.log (τ k)) := by
  have h1 := collar_seq_tau_gt hτ hk
  have h2 := (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h1)).mpr h1
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h2)).mpr h2

/-- Quantitative bounds on `collarRadius τ k` for any collar scale sequence `τ`. -/
lemma collar_seq_collarRadius_bounds {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) (k : ℕ) :
    0 < collarRadius τ k ∧ collarRadius τ k < 1 / 8 ∧
      collarRadius τ (k + 1) ≤ collarRadius τ k / 2 ∧
      collarRadius τ k ≤ (1 / 8) / (2 : ℝ) ^ k := by
  have hll : ∀ m : ℕ, 8 < Real.log (Real.log (τ (m + 1))) := fun m ↦
    collar_seq_log_log_gt hτ (Nat.succ_le_succ (Nat.zero_le m))
  have hsucc : ∀ m : ℕ, collarRadius τ (m + 1) ≤ collarRadius τ m / 2 := fun m ↦ by
    have h1 := hll m; have h2 := hll (m + 1)
    have hr := hτ.log_log_ratio (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    have hmul : 2 * Real.log (Real.log (τ (m + 1))) ≤ Real.log (Real.log (τ (m + 2))) := by
      linarith [(div_le_iff₀ (by linarith : 0 < Real.log (Real.log (τ (m + 2))))).mp hr]
    rw [collarRadius_apply, collarRadius_apply, div_div,
      div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hpow : ∀ m : ℕ, collarRadius τ m ≤ (1 / 8) / (2 : ℝ) ^ m := by
    intro m; induction m with
    | zero =>
      rw [pow_zero, div_one, collarRadius_apply]
      exact (one_div_lt_one_div_of_lt (by norm_num) (hll 0)).le
    | succ m ih =>
      calc collarRadius τ (m + 1) ≤ collarRadius τ m / 2 := hsucc m
        _ ≤ ((1 / 8) / (2 : ℝ) ^ m) / 2 := by linarith
        _ = (1 / 8) / (2 : ℝ) ^ (m + 1) := by rw [div_div, pow_succ]
  refine ⟨by rw [collarRadius_apply]; exact one_div_pos.mpr (by linarith [hll k]), ?_,
    hsucc k, hpow k⟩
  rw [collarRadius_apply]; exact one_div_lt_one_div_of_lt (by norm_num) (hll k)

/-- Quantitative bounds on `midRadius τ k` and `scaleGap τ k` for any collar scale sequence `τ`. -/
lemma collar_seq_midRadius_bounds {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) (k : ℕ) :
    1 + collarRadius τ (k + 1) < midRadius τ k ∧
      midRadius τ k < 1 + collarRadius τ k ∧
      midRadius τ k < 2 ∧
      collarRadius τ k / 5 ≤ scaleGap τ k ∧
      scaleGap τ k ≤ collarRadius τ k / 2 := by
  obtain ⟨hρ0, hρ8, hρh, _⟩ := collar_seq_collarRadius_bounds hτ k
  have hρ1_pos : 0 < collarRadius τ (k + 1) := (collar_seq_collarRadius_bounds hτ (k + 1)).1
  have hr_eq : midRadius τ k = 1 + (collarRadius τ (k + 1) + collarRadius τ k) / 2 :=
    midRadius_apply τ k
  have hgap_eq : scaleGap τ k = (collarRadius τ k - collarRadius τ (k + 1)) /
      (2 + collarRadius τ k + collarRadius τ (k + 1)) := by
    rw [scaleGap_apply, hr_eq]
    have hne : 1 + (collarRadius τ (k + 1) + collarRadius τ k) / 2 ≠ 0 := by linarith
    field_simp [hne]; ring
  refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
  · rw [hgap_eq, div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  · rw [hgap_eq, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith

/-- Slow-exponential recurrence step `x ↦ exp (exp (log x / (15 * log (log x))))` for the
order-`0` construction. -/
noncomputable def slowExpStep (x : ℝ) : ℝ :=
  Real.exp (Real.exp (Real.log x / (15 * Real.log (Real.log x))))

/-- Unapplied definitional equation for `slowExpStep`. -/
theorem slowExpStep_def :
    slowExpStep = fun x ↦ Real.exp (Real.exp (Real.log x / (15 * Real.log (Real.log x)))) := by
  rfl

/-- Applied definitional equation for `slowExpStep`. -/
@[simp]
theorem slowExpStep_apply (x : ℝ) :
    slowExpStep x = Real.exp (Real.exp (Real.log x / (15 * Real.log (Real.log x)))) := by rfl

/-- Slow-exponential scale sequence `k ↦ slowExpStep^[k - 1] x₀` for `k ≥ 1`. -/
noncomputable def slowExpScaleSeq (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | k + 1 => slowExpStep^[k] x₀

/-- Definitional equation for `slowExpScaleSeq` at index `0`. -/
@[simp]
theorem slowExpScaleSeq_zero (x₀ : ℝ) : slowExpScaleSeq x₀ 0 = x₀ := by rfl

/-- Definitional equation for `slowExpScaleSeq` at successor indices. -/
@[simp]
theorem slowExpScaleSeq_succ (x₀ : ℝ) (k : ℕ) :
    slowExpScaleSeq x₀ (k + 1) = slowExpStep^[k] x₀ := by rfl

/-- Recurrence relation `slowExpScaleSeq x₀ (k + 1) = slowExpStep (slowExpScaleSeq x₀ k)` for
`k ≥ 1`. -/
theorem slowExpScaleSeq_step (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    slowExpScaleSeq x₀ (k + 1) = slowExpStep (slowExpScaleSeq x₀ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [slowExpScaleSeq, Function.iterate_succ_apply']

/-- Positivity of `collarRadius τ k` from `8 < log (log (τ (k + 1)))`. -/
lemma collarRadius_pos_of_gt {τ : ℕ → ℝ} (hll : ∀ k, 8 < Real.log (Real.log (τ (k + 1))))
    (k : ℕ) : 0 < collarRadius τ k := by
  rw [collarRadius_apply]; exact one_div_pos.mpr (by linarith [hll k])

/-- Cardinality of the equispaced boundary net on `sphere 0 (1 + collarRadius τ k)`. -/
noncomputable def unitCircleNetCard (τ : ℕ → ℝ) (k : ℕ) : ℕ :=
  Nat.floor (4 / (midRadius τ k * scaleGap τ k))

/-- Unapplied definitional equation for `unitCircleNetCard`. -/
theorem unitCircleNetCard_def :
    unitCircleNetCard = fun τ k ↦ Nat.floor (4 / (midRadius τ k * scaleGap τ k)) := by rfl

/-- Applied definitional equation for `unitCircleNetCard`. -/
@[simp]
theorem unitCircleNetCard_apply (τ : ℕ → ℝ) (k : ℕ) :
    unitCircleNetCard τ k = Nat.floor (4 / (midRadius τ k * scaleGap τ k)) := by rfl

/-- Equispaced finite boundary net on `sphere 0 (1 + collarRadius τ k)`. -/
noncomputable def unitCircleNet (τ : ℕ → ℝ) (k : ℕ) : Finset ℂ :=
  (Finset.range (unitCircleNetCard τ k)).image fun j : ℕ ↦
    ((1 + collarRadius τ k : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (j : ℝ) / (unitCircleNetCard τ k : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Unapplied definitional equation for `unitCircleNet`. -/
theorem unitCircleNet_def : unitCircleNet = fun τ k ↦
    (Finset.range (unitCircleNetCard τ k)).image fun j : ℕ ↦
      ((1 + collarRadius τ k : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (j : ℝ) / (unitCircleNetCard τ k : ℝ) : ℝ) : ℂ) * Complex.I) :=
  by rfl

/-- Chord distance identity `‖exp (θ₁ * I) - exp (θ₂ * I)‖ = 2 * |sin ((θ₁ - θ₂) / 2)|`. -/
lemma norm_exp_mul_I_sub_exp_mul_I' (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((θ₁ - θ₂) / 2)| := by
  let mid : ℝ := (θ₁ + θ₂) / 2; let δ : ℝ := (θ₁ - θ₂) / 2
  have hdiff : Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I) =
      Complex.exp ((mid : ℂ) * Complex.I) * (2 * (Real.sin δ : ℂ) * Complex.I) := by
    rw [show (θ₁ : ℂ) * Complex.I = (mid : ℂ) * Complex.I + (δ : ℂ) * Complex.I by
        dsimp [mid, δ]; push_cast; ring,
      show (θ₂ : ℂ) * Complex.I = (mid : ℂ) * Complex.I + ((-δ : ℝ) : ℂ) * Complex.I by
        dsimp [mid, δ]; push_cast; ring,
      Complex.exp_add, Complex.exp_add, ← mul_sub]
    congr 1; rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast
    rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [hdiff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

/-- Nonemptiness, circle norm, separation, and covering bounds for `unitCircleNet τ k`. -/
lemma unitCircleNet_props {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ) (k : ℕ) :
    0 < unitCircleNetCard τ k ∧
    (unitCircleNet τ k).Nonempty ∧
    (∀ a ∈ unitCircleNet τ k, ‖a‖ = 1 + collarRadius τ k) ∧
    (∀ j₁ < unitCircleNetCard τ k, ∀ j₂ < unitCircleNetCard τ k, j₁ ≠ j₂ →
      let z₁ := ((1 + collarRadius τ k : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (j₁ : ℝ) / (unitCircleNetCard τ k : ℝ) : ℝ) : ℂ) *
          Complex.I)
      let z₂ := ((1 + collarRadius τ k : ℝ) : ℂ) *
        Complex.exp (((2 * Real.pi * (j₂ : ℝ) / (unitCircleNetCard τ k : ℝ) : ℝ) : ℂ) *
          Complex.I)
      midRadius τ k * scaleGap τ k ≤ ‖z₁ - z₂‖) ∧
    (∀ ζ ∈ sphere (0 : ℂ) 1, ∃ a ∈ unitCircleNet τ k,
      ‖a - ζ‖ < collarRadius τ k + 2 * Real.pi * (1 + collarRadius τ k) /
        (unitCircleNetCard τ k : ℝ)) := by
  have hcb := collar_seq_collarRadius_bounds hτ k
  have hmb := collar_seq_midRadius_bounds hτ k
  have hρ_pos : 0 < collarRadius τ k := hcb.1
  have hρ1_pos : 0 < collarRadius τ (k + 1) := (collar_seq_collarRadius_bounds hτ (k + 1)).1
  have hr_gt1 : 1 < midRadius τ k := by linarith [hmb.1]
  have hr_lt2 : midRadius τ k < 2 := hmb.2.2.1
  have hη_pos : 0 < scaleGap τ k := by linarith [hmb.2.2.2.1]
  have hη_le : scaleGap τ k ≤ 1 / 16 := hmb.2.2.2.2.trans (by linarith [hcb.2.1])
  let X : ℝ := 4 / (midRadius τ k * scaleGap τ k)
  have hX_ge : 32 ≤ X := by
    dsimp [X]; rw [le_div_iff₀ (mul_pos (by linarith) hη_pos)]
    have hprod : midRadius τ k * scaleGap τ k ≤ 2 * (1 / 16) :=
      mul_le_mul hr_lt2.le hη_le hη_pos.le (by linarith)
    linarith
  set M : ℕ := unitCircleNetCard τ k
  have hM_def : M = Nat.floor X := rfl
  have hM_ge : (31 : ℝ) < (M : ℝ) := by
    have hlt : X < (M : ℝ) + 1 := by simpa [hM_def] using Nat.lt_floor_add_one X
    linarith
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.cast_zero] at hM_ge; linarith
  have hM_le : (M : ℝ) ≤ X := hM_def ▸ Nat.floor_le (by linarith)
  refine ⟨hM_pos, Finset.Nonempty.image (Finset.nonempty_range_iff.mpr hM_pos.ne') _,
    fun a ha ↦ ?_, fun j₁ hj₁ j₂ hj₂ hne ↦ ?_, fun ζ hζ ↦ ?_⟩
  · rw [unitCircleNet, Finset.mem_image] at ha
    obtain ⟨j, _, rfl⟩ := ha
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · intro z₁ z₂
    rw [show z₁ - z₂ = ((1 + collarRadius τ k : ℝ) : ℂ) *
      (Complex.exp (((2 * Real.pi * (j₁ : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) -
       Complex.exp (((2 * Real.pi * (j₂ : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)) by
      dsimp [z₁, z₂]; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), norm_exp_mul_I_sub_exp_mul_I']
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    let m : ℕ := if j₁ ≤ j₂ then j₂ - j₁ else j₁ - j₂
    have hm_pos : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
    have hm_lt : m < M := by dsimp [m]; split_ifs <;> omega
    let d : ℕ := min m (M - m)
    have hd_pos : 1 ≤ d := le_min hm_pos (by omega)
    have hd_half : 2 * d ≤ M := by dsimp [d]; omega
    have hsin_m : |Real.sin ((2 * Real.pi * (j₁ : ℝ) / (M : ℝ) -
        2 * Real.pi * (j₂ : ℝ) / (M : ℝ)) / 2)| =
        |Real.sin (Real.pi * (m : ℝ) / (M : ℝ))| := by
      by_cases hle : j₁ ≤ j₂
      · have hm_eq : (m : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := by
          dsimp [m]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, Nat.cast_sub hle]
        rw [show (2 * Real.pi * (j₁ : ℝ) / (M : ℝ) - 2 * Real.pi * (j₂ : ℝ) / (M : ℝ)) / 2 =
          -(Real.pi * (m : ℝ) / (M : ℝ)) by rw [hm_eq]; field_simp [hM_rpos.ne']; ring,
          Real.sin_neg, abs_neg]
      · have hm_eq : (m : ℝ) = (j₁ : ℝ) - (j₂ : ℝ) := by
          dsimp [m]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle, Nat.cast_sub (Nat.le_of_not_ge hle)]
        rw [show (2 * Real.pi * (j₁ : ℝ) / (M : ℝ) - 2 * Real.pi * (j₂ : ℝ) / (M : ℝ)) / 2 =
          Real.pi * (m : ℝ) / (M : ℝ) by rw [hm_eq]; field_simp [hM_rpos.ne']]
    have hd_pi_le : Real.pi * (d : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hM_rpos (by norm_num)]
      have : (2 : ℝ) * (d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd_half
      nlinarith [Real.pi_pos]
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ Real.pi * (d : ℝ) / (M : ℝ) by positivity) (by linarith [Real.pi_pos])
    have hsin_d : |Real.sin (Real.pi * (m : ℝ) / (M : ℝ))| =
        Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) := by
      by_cases hmd : m ≤ M - m
      · rw [← show d = m from min_eq_left hmd, abs_of_nonneg hsin_nn]
      · rw [show Real.pi * (m : ℝ) / (M : ℝ) = Real.pi - Real.pi * (d : ℝ) / (M : ℝ) by
          rw [show d = M - m from min_eq_right (Nat.le_of_not_ge hmd), Nat.cast_sub hm_lt.le]
          field_simp [hM_rpos.ne']; ring, Real.sin_pi_sub, abs_of_nonneg hsin_nn]
    have hmul := Real.mul_le_sin (show 0 ≤ Real.pi * (d : ℝ) / (M : ℝ) by positivity) hd_pi_le
    rw [show 2 / Real.pi * (Real.pi * (d : ℝ) / (M : ℝ)) = 2 * (d : ℝ) / (M : ℝ) by
      field_simp [Real.pi_pos.ne']] at hmul
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have h4M : midRadius τ k * scaleGap τ k ≤ 4 / (M : ℝ) := by
      rw [le_div_iff₀ hM_rpos]
      have h1 := mul_le_mul_of_nonneg_left hM_le
        (show 0 ≤ midRadius τ k * scaleGap τ k by positivity)
      rw [show midRadius τ k * scaleGap τ k * X = 4 by dsimp [X]; field_simp] at h1
      exact h1
    have hchord : 4 / (M : ℝ) ≤ 2 * |Real.sin (Real.pi * (m : ℝ) / (M : ℝ))| := by
      rw [hsin_d]
      have h2d := (div_le_div_of_nonneg_right (show (2 : ℝ) ≤ 2 * (d : ℝ) by linarith)
        hM_rpos.le).trans hmul
      calc 4 / (M : ℝ) = 2 * (2 / (M : ℝ)) := by ring
        _ ≤ 2 * Real.sin (Real.pi * (d : ℝ) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left h2d (by norm_num)
    rw [hsin_m]
    exact h4M.trans ((one_mul _).symm.trans_le
      (mul_le_mul (by linarith) hchord (by positivity) (by linarith)))
  · have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    let θ : ℝ := if 0 ≤ Complex.arg ζ then Complex.arg ζ else Complex.arg ζ + 2 * Real.pi
    have hθ_nn : 0 ≤ θ := by
      dsimp [θ]; split_ifs with h
      · exact h
      · linarith [Complex.neg_pi_lt_arg ζ]
    have hθ_lt : θ < 2 * Real.pi := by
      dsimp [θ]; split_ifs with h
      · linarith [Complex.arg_le_pi ζ, Real.pi_pos]
      · linarith [not_le.mp h]
    have hζ_eq : Complex.exp ((θ : ℂ) * Complex.I) = ζ := by
      have hbase := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ_norm, Complex.ofReal_one, one_mul] at hbase
      dsimp [θ]; split_ifs
      · exact hbase
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat,
          show (2 : ℂ) * ↑Real.pi * Complex.I = 2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
        exact hbase
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    let j : ℕ := Nat.floor (θ * (M : ℝ) / (2 * Real.pi))
    have hj_lt : j < M := by
      rw [Nat.floor_lt (by positivity), div_lt_iff₀ Real.two_pi_pos, mul_comm (M : ℝ)]
      exact mul_lt_mul_of_pos_right hθ_lt hM_rpos
    let aj : ℂ := ((1 + collarRadius τ k : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)
    refine ⟨aj, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj_lt), ?_⟩
    let u₀ : ℂ := ((1 + collarRadius τ k : ℝ) : ℂ) * ζ
    have hu₀_ζ : ‖u₀ - ζ‖ = collarRadius τ k := by
      rw [show u₀ - ζ = ((collarRadius τ k : ℝ) : ℂ) * ζ by dsimp [u₀]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos, hζ_norm, mul_one]
    have hθ_diff : |θ - 2 * Real.pi * (j : ℝ) / (M : ℝ)| < 2 * Real.pi / (M : ℝ) := by
      have h1 : 0 ≤ θ - 2 * Real.pi * (j : ℝ) / (M : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hM_rpos]
        linarith [(le_div_iff₀ Real.two_pi_pos).mp (Nat.floor_le (by positivity) : (j : ℝ) ≤ _)]
      have h2 : θ - 2 * Real.pi * (j : ℝ) / (M : ℝ) < 2 * Real.pi / (M : ℝ) := by
        have hhi := Nat.lt_floor_add_one (θ * (M : ℝ) / (2 * Real.pi))
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hM_rpos]
        linarith [(div_lt_iff₀ Real.two_pi_pos).mp hhi]
      rwa [abs_of_nonneg h1]
    have haj_u₀ : ‖aj - u₀‖ < 2 * Real.pi * (1 + collarRadius τ k) / (M : ℝ) := by
      rw [show aj - u₀ = ((1 + collarRadius τ k : ℝ) : ℂ) *
        (Complex.exp (((2 * Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((θ : ℂ) * Complex.I)) by dsimp [aj, u₀]; rw [hζ_eq]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        norm_exp_mul_I_sub_exp_mul_I']
      have hsin : 2 * |Real.sin ((2 * Real.pi * (j : ℝ) / (M : ℝ) - θ) / 2)| ≤
          |θ - 2 * Real.pi * (j : ℝ) / (M : ℝ)| := by
        have h := mul_le_mul_of_nonneg_left
          (Real.abs_sin_le_abs (x := (2 * Real.pi * (j : ℝ) / (M : ℝ) - θ) / 2))
          (by norm_num : (0 : ℝ) ≤ 2)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (by norm_num),
          abs_sub_comm] at h
        exact h
      have hmul :=
        (mul_le_mul_of_nonneg_left hsin (by linarith : 0 ≤ 1 + collarRadius τ k)).trans_lt
          (mul_lt_mul_of_pos_left hθ_diff (by linarith : 0 < 1 + collarRadius τ k))
      exact hmul.trans_eq (by ring)
    exact (norm_sub_le_norm_sub_add_norm_sub aj u₀ ζ).trans_lt (by linarith)

/-- Every point on the unit circle `frontier (Metric.ball 0 1)` is approximated arbitrarily closely
by points of `unitCircleNet τ k` at arbitrarily high stages `k ≥ max k₀ 1`. -/
lemma frontier_unitBall_accum_unitCircleNet {τ : ℕ → ℝ} (hτ : IsCollarScaleSeq τ)
    {ζ : ℂ} (hζ : ζ ∈ frontier (Metric.ball (0 : ℂ) 1)) {δ : ℝ} (hδ : 0 < δ) (k₀ : ℕ) :
    ∃ k ≥ max k₀ 1, ∃ a ∈ unitCircleNet τ k, ‖a - ζ‖ < δ := by
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / δ)
  let k : ℕ := max (max k₀ 1) N
  have hk_ge : k ≥ max k₀ 1 := le_max_left _ _
  have hk_ge_N : N ≤ k := le_max_right _ _
  have hnet := unitCircleNet_props hτ k
  obtain ⟨a, ha, ha_dist⟩ := hnet.2.2.2.2 ζ hζ
  refine ⟨k, hk_ge, a, ha, ha_dist.trans ?_⟩
  have hcb := collar_seq_collarRadius_bounds hτ k
  have hmb := collar_seq_midRadius_bounds hτ k
  have hY_ge : (k : ℝ) ≤ 8 * (2 : ℝ) ^ k := by
    have hk_le : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hk_le
    linarith [one_le_pow₀ (a := (2 : ℝ)) (n := k) (by norm_num)]
  have hN_gt : 16 / δ < (k : ℝ) := hN.trans_le (by exact_mod_cast hk_ge_N)
  have hρ_lt : collarRadius τ k < δ / 16 := by
    have h1 := hcb.2.2.2
    have h2 : (1 / 8 : ℝ) / (2 : ℝ) ^ k < δ / 16 := by
      rw [div_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h16 : 16 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hN_gt
      nlinarith
    exact h1.trans_lt h2
  have hM_ge2 : 2 / collarRadius τ k ≤ (unitCircleNetCard τ k : ℝ) := by
    have hη_le : scaleGap τ k ≤ collarRadius τ k / 2 := hmb.2.2.2.2
    have hr_lt : midRadius τ k < 2 := hmb.2.2.1
    have hr_pos : 0 < midRadius τ k := by
      linarith [hmb.1, (collar_seq_collarRadius_bounds hτ (k + 1)).1]
    have hη_pos : 0 < scaleGap τ k := by linarith [hmb.2.2.2.1]
    have hX_ge : 4 / collarRadius τ k < 4 / (midRadius τ k * scaleGap τ k) := by
      rw [div_lt_div_iff₀ hcb.1 (mul_pos hr_pos hη_pos)]
      nlinarith
    have h1 : 4 / collarRadius τ k < (unitCircleNetCard τ k : ℝ) + 1 :=
      hX_ge.trans (by simpa [unitCircleNetCard] using Nat.lt_floor_add_one _)
    have hinv : 8 ≤ 1 / collarRadius τ k := (le_div_iff₀ hcb.1).mpr (by linarith [hcb.2.1])
    have h4eq : 4 / collarRadius τ k = 4 * (1 / collarRadius τ k) := by ring
    have h2eq : 2 / collarRadius τ k = 2 * (1 / collarRadius τ k) := by ring
    linarith
  have hpi_le : 2 * Real.pi * (1 + collarRadius τ k) / (unitCircleNetCard τ k : ℝ) ≤
      7 * collarRadius τ k := by
    have hM_pos : (0 : ℝ) < (unitCircleNetCard τ k : ℝ) := Nat.cast_pos.mpr hnet.1
    rw [div_le_iff₀ hM_pos]
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hmul : 14 ≤ 7 * collarRadius τ k * (unitCircleNetCard τ k : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hM_ge2
        (show 0 ≤ 7 * collarRadius τ k by linarith [hcb.1])
      rwa [show 7 * collarRadius τ k * (2 / collarRadius τ k) = 14 by
        rw [mul_assoc, mul_div_cancel₀ _ hcb.1.ne']; norm_num] at h1
    nlinarith [hcb.2.1]
  linarith

/-- Smooth three-disc cutoff function `χ` equal to `1` on `ball c ((10 / 36) * τ k)` and `0`
outside `⋃ c, ball c ((11 / 36) * τ k)` for `c ∈ {0, τ k, -τ k}`, with a universal gradient
constant `C_χ > 0` independent of `τ` and `k`. -/
lemma exists_stage_cutoff_uniform :
    ∃ C_χ : ℝ, 0 < C_χ ∧ ∀ (τ : ℕ → ℝ) (k : ℕ), 0 < τ k →
      let r_in : ℝ := (10 / 36 : ℝ) * τ k
      let r_out : ℝ := (11 / 36 : ℝ) * τ k
      ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
        (∀ z : ℂ, χ z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ z ∈ ball (0 : ℂ) r_in, χ z = 1) ∧
        (∀ z ∈ ball (τ k : ℂ) r_in, χ z = 1) ∧
        (∀ z ∈ ball (-(τ k : ℂ)) r_in, χ z = 1) ∧
        (∀ z : ℂ, z ∉ ball (0 : ℂ) r_out ∪ ball (τ k : ℂ) r_out ∪ ball (-(τ k : ℂ)) r_out →
          χ z = 0) ∧
        tsupport (fderiv ℝ χ) ⊆
          (ball (0 : ℂ) r_out \ ball (0 : ℂ) r_in) ∪
            (ball (τ k : ℂ) r_out \ ball (τ k : ℂ) r_in) ∪
            (ball (-(τ k : ℂ)) r_out \ ball (-(τ k : ℂ)) r_in) ∧
        (∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ C_χ / τ k) := by
  obtain ⟨C₀, hC₀_pos, hcut⟩ := exists_smooth_cutoff_separated
  refine ⟨36 * C₀, by positivity, fun τ k hτk ↦ ?_⟩
  intro r_in r_out
  let ε : ℝ := τ k / 36
  let Ωseq : ℕ → Set ℂ := fun n ↦
    if n = 0 then ball (0 : ℂ) r_in
    else if n = 1 then ball (τ k : ℂ) r_in
    else if n = 2 then ball (-(τ k : ℂ)) r_in
    else ∅
  have hsep : ∀ i j : ℕ, i ≠ j → ∀ z ∈ Ωseq i, ∀ w ∈ Ωseq j, 4 * ε ≤ dist z w := by
    intro i j hij z hz w hw
    have hc_dist : ∀ z w c₁ c₂ : ℂ,
        ((c₁ = 0 ∧ c₂ = (τ k : ℂ)) ∨ (c₁ = 0 ∧ c₂ = -(τ k : ℂ)) ∨
          (c₁ = (τ k : ℂ) ∧ c₂ = -(τ k : ℂ))) →
        z ∈ ball c₁ r_in → w ∈ ball c₂ r_in → 4 * ε ≤ dist z w := by
      intro z w c₁ c₂ hcases hzc hwc
      have hdc : τ k ≤ dist c₁ c₂ := by
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [Complex.norm_real, Real.norm_of_nonneg hτk.le]
        · simp [Complex.norm_real, Real.norm_of_nonneg hτk.le]
        · rw [dist_eq_norm, show (τ k : ℂ) - -(τ k : ℂ) = ((2 * τ k : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
      have h1 : dist z c₁ < r_in := mem_ball.mp hzc
      have h2 : dist w c₂ < r_in := mem_ball.mp hwc
      have htri : dist c₁ c₂ ≤ dist c₁ z + (dist z w + dist w c₂) :=
        (dist_triangle c₁ z c₂).trans (add_le_add le_rfl (dist_triangle z w c₂))
      rw [dist_comm c₁ z] at htri
      dsimp [r_in, ε] at *; linarith
    rcases le_or_gt i 2 with hi | hi <;> rcases le_or_gt j 2 with hj | hj
    · interval_cases i <;> interval_cases j
      · exact absurd rfl hij
      · exact hc_dist z w 0 (τ k : ℂ) (Or.inl ⟨rfl, rfl⟩)
          (by simpa [Ωseq] using hz) (by simpa [Ωseq] using hw)
      · exact hc_dist z w 0 (-(τ k : ℂ)) (Or.inr (Or.inl ⟨rfl, rfl⟩))
          (by simpa [Ωseq] using hz) (by simpa [Ωseq] using hw)
      · rw [dist_comm]
        exact hc_dist w z 0 (τ k : ℂ) (Or.inl ⟨rfl, rfl⟩)
          (by simpa [Ωseq] using hw) (by simpa [Ωseq] using hz)
      · exact absurd rfl hij
      · exact hc_dist z w (τ k : ℂ) (-(τ k : ℂ)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
          (by simpa [Ωseq] using hz) (by simpa [Ωseq] using hw)
      · rw [dist_comm]
        exact hc_dist w z 0 (-(τ k : ℂ)) (Or.inr (Or.inl ⟨rfl, rfl⟩))
          (by simpa [Ωseq] using hw) (by simpa [Ωseq] using hz)
      · rw [dist_comm]
        exact hc_dist w z (τ k : ℂ) (-(τ k : ℂ)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
          (by simpa [Ωseq] using hw) (by simpa [Ωseq] using hz)
      · exact absurd rfl hij
    · simp [Ωseq, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega] at hw
    · simp [Ωseq, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega] at hz
    · simp [Ωseq, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega] at hz
  obtain ⟨χ, hχ_c, hχ_mem, hχ1, hχ0, hχ_supp, hχ_grad⟩ :=
    hcut Ωseq ε (by dsimp [ε]; linarith) hsep
  have hthick : ∀ c : ℂ, Metric.thickening ε (ball c r_in) ⊆ ball c r_out := fun c z hz ↦ by
    rw [mem_thickening_iff] at hz
    obtain ⟨w, hw, hdw⟩ := hz
    rw [mem_ball] at hw ⊢
    have := dist_triangle z w c
    dsimp [r_in, r_out, ε] at *; linarith
  have hsub_u : (⋃ n : ℕ, Metric.thickening ε (Ωseq n)) ⊆
      ball (0 : ℂ) r_out ∪ ball (τ k : ℂ) r_out ∪ ball (-(τ k : ℂ)) r_out := by
    intro z hz
    rw [mem_iUnion] at hz
    obtain ⟨n, hn⟩ := hz
    by_cases hn0 : n = 0
    · subst hn0; left; left; exact hthick 0 (by simpa [Ωseq] using hn)
    · by_cases hn1 : n = 1
      · subst hn1; left; right; exact hthick (τ k : ℂ) (by simpa [Ωseq] using hn)
      · by_cases hn2 : n = 2
        · subst hn2; right; exact hthick (-(τ k : ℂ)) (by simpa [Ωseq] using hn)
        · rw [show Ωseq n = ∅ by simp [Ωseq, hn0, hn1, hn2], Metric.thickening_empty] at hn
          exact False.elim hn
  have hsub_diff : (⋃ n : ℕ, Metric.thickening ε (Ωseq n) \ Ωseq n) ⊆
      (ball (0 : ℂ) r_out \ ball (0 : ℂ) r_in) ∪
        (ball (τ k : ℂ) r_out \ ball (τ k : ℂ) r_in) ∪
        (ball (-(τ k : ℂ)) r_out \ ball (-(τ k : ℂ)) r_in) := by
    intro z hz
    rw [mem_iUnion] at hz
    obtain ⟨n, hn1, hn2⟩ := hz
    by_cases h0 : n = 0
    · subst h0; left; left
      exact ⟨hthick 0 (by simpa [Ωseq] using hn1), by simpa [Ωseq] using hn2⟩
    · by_cases h1 : n = 1
      · subst h1; left; right
        exact ⟨hthick _ (by simpa [Ωseq] using hn1), by simpa [Ωseq] using hn2⟩
      · by_cases h2 : n = 2
        · subst h2; right
          exact ⟨hthick _ (by simpa [Ωseq] using hn1), by simpa [Ωseq] using hn2⟩
        · rw [show Ωseq n = ∅ by simp [Ωseq, h0, h1, h2], Metric.thickening_empty] at hn1
          exact False.elim hn1
  refine ⟨χ, hχ_c, hχ_mem,
    fun z hz ↦ hχ1 0 z (by simpa [Ωseq] using hz),
    fun z hz ↦ hχ1 1 z (by simpa [Ωseq] using hz),
    fun z hz ↦ hχ1 2 z (by simpa [Ωseq] using hz),
    fun z hz ↦ hχ0 z fun hm ↦ hz (hsub_u hm),
    hχ_supp.trans hsub_diff, fun z ↦ (hχ_grad z).trans_eq ?_⟩
  dsimp [ε]; ring

/-- Smooth three-disc cutoff function `χ` equal to `1` on `ball c ((10 / 36) * τ k)` and `0`
outside `⋃ c, ball c ((11 / 36) * τ k)` for `c ∈ {0, τ k, -τ k}`. -/
lemma exists_stage_cutoff (τ : ℕ → ℝ) (k : ℕ) (hτk : 0 < τ k) :
    let r_in : ℝ := (10 / 36 : ℝ) * τ k
    let r_out : ℝ := (11 / 36 : ℝ) * τ k
    ∃ C_χ : ℝ, 0 < C_χ ∧ ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z : ℂ, χ z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) r_in, χ z = 1) ∧
      (∀ z ∈ ball (τ k : ℂ) r_in, χ z = 1) ∧
      (∀ z ∈ ball (-(τ k : ℂ)) r_in, χ z = 1) ∧
      (∀ z : ℂ, z ∉ ball (0 : ℂ) r_out ∪ ball (τ k : ℂ) r_out ∪ ball (-(τ k : ℂ)) r_out →
        χ z = 0) ∧
      tsupport (fderiv ℝ χ) ⊆
        (ball (0 : ℂ) r_out \ ball (0 : ℂ) r_in) ∪
          (ball (τ k : ℂ) r_out \ ball (τ k : ℂ) r_in) ∪
          (ball (-(τ k : ℂ)) r_out \ ball (-(τ k : ℂ)) r_in) ∧
      (∀ z : ℂ, ‖fderiv ℝ χ z‖ ≤ C_χ / τ k) := by
  obtain ⟨C_χ, hC_pos, h⟩ := exists_stage_cutoff_uniform
  exact ⟨C_χ, hC_pos, h τ k hτk⟩

end Papers.arxiv_2511_23343
