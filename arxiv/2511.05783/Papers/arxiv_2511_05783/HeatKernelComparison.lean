module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Papers.arxiv_2511_05783.Definitions
public import Papers.arxiv_2511_05783.MaximumPrinciple

import PaperLib.Analysis.SturmLiouville.WeightedHardy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Whole-Line 1D Heat-Kernel Comparison and Supercritical Polynomial Stability (`γ > 1/2`)

This module formalizes the whole-line one-dimensional Cauchy problem (`\eqref{4.1}`) and
comparison argument (`\eqref{4.2}`) from Section 2.2 (`Theorem \ref{cor2}` (iii), Case 2) of
Lingyang Liu, *"Stability of parabolic equations in non-cylindrical domains"*
(`arXiv:2511.05783`), establishing `O(t^{-1/2})` polynomial `L∞` stability for the
nondegenerate (`α = 0`) moving-boundary parabolic system when `γ > 1 / 2`.

## Main declarations

- `Papers.arxiv_2511_05783.heatKernelSol`: the classical 1D whole-line heat-kernel solution
  `z(x, t) = (4 π t)^{-1/2} ∫_ℝ z₀(v) exp(-(x - v)^2 / (4 t)) dv` (`\eqref{4.1}` with `a = 1`).
- `Papers.arxiv_2511_05783.heatKernelSol_def`: definitional unfolding lemma for `heatKernelSol`.
- `Papers.arxiv_2511_05783.nondegenerate_polynomial_stable_gt_half`: polynomial `L∞` stability
  `IsPolynomiallyStable 0 L₀ k γ` for `0 < L₀`, `0 < k`, and `γ > 1 / 2` (`Theorem \ref{cor2}`
  (iii) Case 2, `\eqref{4.2}`).

## Source correspondence

- `Manuscript.tex`, Section 2.2 (`Theorem \ref{cor2}` (iii),
  Case 2, lines 656–682):
  - Equation `\eqref{4.1}` (lines 657–666): `heatKernelSol`, `heatKernelSol_def`.
  - Equation `\eqref{4.2}` (lines 667–682): `nondegenerate_polynomial_stable_gt_half`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2511_05783

/-! ### Whole-Line 1D Heat-Kernel Solution (`\eqref{4.1}`) -/

/-- The classical 1D whole-line heat-kernel solution
`z(x, t) = (4 π t)^{-1/2} ∫_ℝ z₀(v) e^{-(x - v)^2 / (4 t)} dv` (`\eqref{4.1}` with `a = 1`). -/
noncomputable def heatKernelSol (z₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (4 * π * t) ^ (-(1 / 2 : ℝ)) * ∫ v : ℝ, z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t))

theorem heatKernelSol_def (z₀ : ℝ → ℝ) (x t : ℝ) :
    heatKernelSol z₀ x t =
      (4 * π * t) ^ (-(1 / 2 : ℝ)) * ∫ v : ℝ, z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t)) :=
  rfl

private theorem continuous_gaussian_kernel (x t : ℝ) :
    Continuous (fun v : ℝ ↦ Real.exp (-(x - v) ^ 2 / (4 * t))) :=
  Real.continuous_exp.comp
    ((((continuous_const.sub continuous_id).pow 2).neg).div_const (4 * t))

private theorem continuous_gaussian_kernel_dx (x t : ℝ) :
    Continuous (fun v : ℝ ↦
      Real.exp (-(x - v) ^ 2 / (4 * t)) * (-(x - v) / (2 * t))) :=
  (continuous_gaussian_kernel x t).mul
    (((continuous_const.sub continuous_id).neg).div_const (2 * t))

private theorem continuous_gaussian_kernel_dxx (x t : ℝ) :
    Continuous (fun v : ℝ ↦
      Real.exp (-(x - v) ^ 2 / (4 * t)) * ((x - v) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) :=
  (continuous_gaussian_kernel x t).mul
    ((((continuous_const.sub continuous_id).pow 2).div_const (4 * t ^ 2)).sub continuous_const)

private theorem heatKernelSol_integral_eq_Ioc {z₀ : ℝ → ℝ} {A B : ℝ}
    (hsupp : ∀ v ∉ Ioo A B, z₀ v = 0) (x t : ℝ) :
    (∫ v : ℝ, z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t))) =
      ∫ v in Ioc A B, z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t)) := by
  refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).symm
  have hnot : v ∉ Ioo A B := fun h ↦ hv (Ioo_subset_Ioc_self h)
  rw [hsupp v hnot, zero_mul]

private theorem heatKernelSol_nonneg {z₀ : ℝ → ℝ} (hz₀_nonneg : ∀ v, 0 ≤ z₀ v)
    {x t : ℝ} (ht : 0 < t) :
    0 ≤ heatKernelSol z₀ x t := by
  refine mul_nonneg (rpow_nonneg (by positivity) _) ?_
  exact integral_nonneg fun v ↦ mul_nonneg (hz₀_nonneg v) (Real.exp_pos _).le

private theorem abs_heatKernelSol_le {z₀ : ℝ → ℝ} {A B : ℝ}
    (hz₀_cont : Continuous z₀) (hz₀_nonneg : ∀ v, 0 ≤ z₀ v)
    (hsupp : ∀ v ∉ Ioo A B, z₀ v = 0) {x t : ℝ} (ht : 0 < t) :
    |heatKernelSol z₀ x t| ≤ (4 * π * t) ^ (-(1 / 2 : ℝ)) * ∫ v : ℝ, z₀ v := by
  rw [abs_of_nonneg (heatKernelSol_nonneg hz₀_nonneg ht), heatKernelSol_def]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (by positivity) _)
  rw [heatKernelSol_integral_eq_Ioc hsupp,
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioc A B) fun v hv ↦ hsupp v fun h ↦ hv (Ioo_subset_Ioc_self h)]
  refine setIntegral_mono_on ?_ (hz₀_cont.continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) measurableSet_Ioc fun v _ ↦ ?_
  · exact (hz₀_cont.mul (continuous_gaussian_kernel x t)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · have hexp_le : Real.exp (-(x - v) ^ 2 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact mul_le_of_le_one_right (hz₀_nonneg v) hexp_le

private theorem heatKernelSol_continuousOn {z₀ : ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hz₀_cont : Continuous z₀) (hsupp : ∀ v ∉ Ioo A B, z₀ v = 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ heatKernelSol z₀ p.1 p.2) (univ ×ˢ Ioi 0) := by
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.bddAbove_image hz₀_cont.norm.continuousOn
  have hMz_nonneg : 0 ≤ Mz := le_trans (norm_nonneg _)
    (hMz (mem_image_of_mem _ ⟨le_rfl, hAB.le⟩))
  intro p₀ hp₀
  have ht₀ : 0 < p₀.2 := hp₀.2
  have hpre : ContinuousAt (fun p : ℝ × ℝ ↦ (4 * π * p.2) ^ (-(1 / 2 : ℝ))) p₀ := by
    have hb : 0 < 4 * π * p₀.2 := by positivity
    exact (continuousAt_const.mul continuousAt_snd).rpow_const (Or.inl hb.ne')
  have hint_cont : ContinuousAt
      (fun p : ℝ × ℝ ↦ ∫ v in Ioc A B, z₀ v * Real.exp (-(p.1 - v) ^ 2 / (4 * p.2))) p₀ := by
    rw [ContinuousAt]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ Mz) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards with p
      exact (hz₀_cont.mul (continuous_gaussian_kernel p.1 p.2)).aestronglyMeasurable
    · filter_upwards [(continuous_snd.tendsto p₀).eventually (eventually_gt_nhds ht₀)] with p hp
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have h4p : 0 < 4 * p.2 := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (-(p.1 - v) ^ 2 / (4 * p.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) h4p.le)
      have hz_le : |z₀ v| ≤ Mz := hMz (mem_image_of_mem _ (Ioc_subset_Icc_self hv))
      nlinarith [abs_nonneg (z₀ v), Real.exp_pos (-(p.1 - v) ^ 2 / (4 * p.2))]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
      have h4p₀ : 4 * p₀.2 ≠ 0 := by positivity
      have hlim_exp : Tendsto (fun p : ℝ × ℝ ↦ Real.exp (-(p.1 - v) ^ 2 / (4 * p.2)))
          (𝓝 p₀) (𝓝 (Real.exp (-(p₀.1 - v) ^ 2 / (4 * p₀.2)))) := by
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        refine Tendsto.div ?_ (tendsto_const_nhds.mul continuousAt_snd.tendsto) h4p₀
        exact ((continuousAt_fst.tendsto.sub tendsto_const_nhds).pow 2).neg
      exact tendsto_const_nhds.mul hlim_exp
  have hprod : ContinuousAt (fun p : ℝ × ℝ ↦ heatKernelSol z₀ p.1 p.2) p₀ := by
    refine (hpre.mul hint_cont).congr ?_
    filter_upwards with p
    dsimp [heatKernelSol]
    rw [heatKernelSol_integral_eq_Ioc hsupp]
  exact hprod.continuousWithinAt

/-! ### Differentiation Under the Integral Sign and Heat Equation for `heatKernelSol` -/

private theorem abs_sub_le_of_mem_ball_Ioc {x ξ v A B : ℝ}
    (hξ : dist ξ x < 1) (hv : v ∈ Ioc A B) :
    |ξ - v| ≤ |x - A| + |x - B| + 1 := by
  rw [Real.dist_eq] at hξ
  have hv1 : A ≤ v := hv.1.le
  have hv2 : v ≤ B := hv.2
  have hxv0 : |x - v| ≤ |x - A| + |x - B| := by
    have h1 : x - B ≤ x - v := by linarith
    have h2 : x - v ≤ x - A := by linarith
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (x - B), abs_nonneg (x - A)],
      by linarith [le_abs_self (x - A), abs_nonneg (x - B)]⟩
  have htri : |ξ - v| ≤ |ξ - x| + |x - v| := by
    simpa [sub_add_sub_cancel] using abs_add_le (ξ - x) (x - v)
  linarith

private theorem hasDerivAt_gaussian_x {x t v : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ Real.exp (-(ξ - v) ^ 2 / (4 * t)))
      (Real.exp (-(x - v) ^ 2 / (4 * t)) * (-(x - v) / (2 * t))) x := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ -(ξ - v) ^ 2 / (4 * t)) (-(x - v) / (2 * t)) x := by
    have ha : HasDerivAt (fun ξ : ℝ ↦ ξ - v) 1 x := (hasDerivAt_id x).sub_const v
    refine (((ha.pow 2).neg).div_const (4 * t)).congr_deriv ?_
    field_simp [ht.ne']
    ring
  exact h1.exp

private theorem hasDerivAt_gaussian_dx_x {x t v : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ξ ↦ Real.exp (-(ξ - v) ^ 2 / (4 * t)) * (-(ξ - v) / (2 * t)))
      (Real.exp (-(x - v) ^ 2 / (4 * t)) * ((x - v) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) x := by
  have h1 := hasDerivAt_gaussian_x (v := v) ht (x := x)
  have h2 : HasDerivAt (fun ξ : ℝ ↦ -(ξ - v) / (2 * t)) (-(1 / (2 * t))) x := by
    have ha : HasDerivAt (fun ξ : ℝ ↦ ξ - v) 1 x := (hasDerivAt_id x).sub_const v
    refine (ha.neg.div_const (2 * t)).congr_deriv ?_
    ring
  refine (h1.mul h2).congr_deriv ?_
  field_simp [ht.ne']
  ring

private theorem hasDerivAt_gaussian_t {x t v : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ Real.exp (-(x - v) ^ 2 / (4 * s)))
      (Real.exp (-(x - v) ^ 2 / (4 * t)) * ((x - v) ^ 2 / (4 * t ^ 2))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -(x - v) ^ 2 / (4 * s)) ((x - v) ^ 2 / (4 * t ^ 2)) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ 4 * s) 4 t := by simpa using (hasDerivAt_id t).const_mul 4
    have hb := (ha.inv (by positivity)).const_mul (-(x - v) ^ 2)
    refine hb.congr_deriv ?_
    simp only [div_eq_mul_inv]
    field_simp [ht.ne']
  exact h1.exp

private theorem hasDerivAt_heatKernel_integral_x {z₀ : ℝ → ℝ} {A B Mz t₀ : ℝ}
    (ht₀ : 0 < t₀) (hz₀_cont : Continuous z₀)
    (hMz : ∀ v ∈ Ioc A B, |z₀ v| ≤ Mz) (x : ℝ) :
    HasDerivAt
      (fun ξ ↦ ∫ v in Ioc A B, z₀ v * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)))
      (∫ v in Ioc A B, z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t₀)) * (-(x - v) / (2 * t₀))) x := by
  set Rx := |x - A| + |x - B| + 1
  have hRx : 0 < Rx := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (E := ℝ)
    (μ := volume.restrict (Ioc A B))
    (bound := fun _ ↦ Mz * (Rx / (2 * t₀)))
    (F := fun ξ v ↦ z₀ v * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)))
    (F' := fun ξ v ↦ z₀ v * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) * (-(ξ - v) / (2 * t₀)))
    (Metric.ball_mem_nhds x zero_lt_one)
    ?_ ?_ ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_).2
  · filter_upwards with ξ
    have hcont : Continuous (fun v ↦ z₀ v * Real.exp (-(ξ - v) ^ 2 / (4 * t₀))) := by fun_prop
    exact hcont.aestronglyMeasurable
  · have hcont : Continuous (fun v ↦ z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t₀))) := by fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hcont : Continuous (fun v ↦
        z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t₀)) * (-(x - v) / (2 * t₀))) := by fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv ξ hξ
    have hxv : |ξ - v| ≤ Rx := abs_sub_le_of_mem_ball_Ioc (Metric.mem_ball.mp hξ) hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_neg,
      abs_of_pos (show (0 : ℝ) < 2 * t₀ by positivity)]
    have hexp_le : Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hz_le : |z₀ v| ≤ Mz := hMz v hv
    have hMz_nonneg : 0 ≤ Mz := (abs_nonneg (z₀ v)).trans hz_le
    have hq_le : |ξ - v| / (2 * t₀) ≤ Rx / (2 * t₀) :=
      div_le_div_of_nonneg_right hxv (by positivity)
    calc |z₀ v| * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) * (|ξ - v| / (2 * t₀))
        ≤ Mz * 1 * (Rx / (2 * t₀)) :=
          mul_le_mul (mul_le_mul hz_le hexp_le (Real.exp_pos _).le hMz_nonneg)
            hq_le (by positivity) (by positivity)
      _ = Mz * (Rx / (2 * t₀)) := by ring
  · filter_upwards with v ξ _
    simpa [mul_assoc] using (hasDerivAt_gaussian_x (x := ξ) (v := v) ht₀).const_mul (z₀ v)

private theorem hasDerivAt_heatKernel_integral_dx {z₀ : ℝ → ℝ} {A B Mz t₀ : ℝ}
    (ht₀ : 0 < t₀) (hz₀_cont : Continuous z₀)
    (hMz : ∀ v ∈ Ioc A B, |z₀ v| ≤ Mz) (x : ℝ) :
    HasDerivAt
      (fun ξ ↦ ∫ v in Ioc A B, z₀ v * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) * (-(ξ - v) / (2 * t₀)))
      (∫ v in Ioc A B,
        z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t₀)) * ((x - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀)))
      x := by
  set Rx := |x - A| + |x - B| + 1
  have hRx : 0 < Rx := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (E := ℝ)
    (μ := volume.restrict (Ioc A B))
    (bound := fun _ ↦ Mz * (Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀)))
    (F := fun ξ v ↦ z₀ v * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) * (-(ξ - v) / (2 * t₀)))
    (F' := fun ξ v ↦
      z₀ v * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) * ((ξ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀)))
    (Metric.ball_mem_nhds x zero_lt_one)
    ?_ ?_ ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_).2
  · filter_upwards with ξ
    have hcont : Continuous (fun v ↦
        z₀ v * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) * (-(ξ - v) / (2 * t₀))) := by fun_prop
    exact hcont.aestronglyMeasurable
  · have hcont : Continuous (fun v ↦
        z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t₀)) * (-(x - v) / (2 * t₀))) := by fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hcont : Continuous (fun v ↦
        z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t₀)) *
          ((x - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀))) := by fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv ξ hξ
    have hxv : |ξ - v| ≤ Rx := abs_sub_le_of_mem_ball_Ioc (Metric.mem_ball.mp hξ) hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hz_le : |z₀ v| ≤ Mz := hMz v hv
    have hMz_nonneg : 0 ≤ Mz := (abs_nonneg (z₀ v)).trans hz_le
    have hsq_le : (ξ - v) ^ 2 ≤ Rx ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hRx.le])
    have hq_le : |(ξ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀)| ≤
        Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀) := by
      calc |(ξ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀)|
          ≤ |(ξ - v) ^ 2 / (4 * t₀ ^ 2)| + |1 / (2 * t₀)| := abs_sub _ _
        _ = (ξ - v) ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀) := by
            rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
        _ ≤ Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀) := by gcongr
    calc |z₀ v| * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) *
          |(ξ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀)|
        ≤ Mz * 1 * (Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀)) :=
          mul_le_mul (mul_le_mul hz_le hexp_le (Real.exp_pos _).le hMz_nonneg)
            hq_le (abs_nonneg _) (by positivity)
      _ = Mz * (Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀)) := by ring
  · filter_upwards with v ξ _
    simpa [mul_assoc] using (hasDerivAt_gaussian_dx_x (x := ξ) (v := v) ht₀).const_mul (z₀ v)

private theorem continuous_heatKernel_integral_dxx {z₀ : ℝ → ℝ} {A B Mz t₀ : ℝ}
    (ht₀ : 0 < t₀) (hz₀_cont : Continuous z₀) (hMz : ∀ v ∈ Ioc A B, |z₀ v| ≤ Mz) :
    Continuous (fun x : ℝ ↦ ∫ v in Ioc A B,
      z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t₀)) * ((x - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀))) := by
  rw [continuous_iff_continuousAt]
  intro x
  set Rx := |x - A| + |x - B| + 1
  have hRx : 0 < Rx := by positivity
  rw [ContinuousAt]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ Mz * (Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀))) ?_ ?_
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · filter_upwards with ξ
    have hcont : Continuous (fun v ↦
        z₀ v * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) *
          ((ξ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀))) := by fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with ξ hξ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hxv : |ξ - v| ≤ Rx := abs_sub_le_of_mem_ball_Ioc (Metric.mem_ball.mp hξ) hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hz_le : |z₀ v| ≤ Mz := hMz v hv
    have hsq_le : (ξ - v) ^ 2 ≤ Rx ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hRx.le])
    have hq_le : |(ξ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀)| ≤
        Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀) := by
      calc |(ξ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀)|
          ≤ |(ξ - v) ^ 2 / (4 * t₀ ^ 2)| + |1 / (2 * t₀)| := abs_sub _ _
        _ = (ξ - v) ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀) := by
            rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
        _ ≤ Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀) := by gcongr
    have hMz_nonneg : 0 ≤ Mz := (abs_nonneg (z₀ v)).trans hz_le
    calc |z₀ v| * Real.exp (-(ξ - v) ^ 2 / (4 * t₀)) *
          |(ξ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀)|
        ≤ Mz * 1 * (Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀)) := by
          refine mul_le_mul (mul_le_mul hz_le hexp_le (Real.exp_pos _).le hMz_nonneg)
            hq_le (abs_nonneg _) (by positivity)
      _ = Mz * (Rx ^ 2 / (4 * t₀ ^ 2) + 1 / (2 * t₀)) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
    have h1 : Tendsto (fun ξ : ℝ ↦ Real.exp (-(ξ - v) ^ 2 / (4 * t₀)))
        (𝓝 x) (𝓝 (Real.exp (-(x - v) ^ 2 / (4 * t₀)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        ((((continuousAt_id.tendsto.sub tendsto_const_nhds).pow 2).neg).div_const (4 * t₀))
    have h2 : Tendsto (fun ξ : ℝ ↦ (ξ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀))
        (𝓝 x) (𝓝 ((x - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀))) :=
      (((continuousAt_id.tendsto.sub tendsto_const_nhds).pow 2).div_const (4 * t₀ ^ 2)).sub
        tendsto_const_nhds
    exact (tendsto_const_nhds.mul h1).mul h2

private theorem hasDerivAt_heatKernel_integral_t {z₀ : ℝ → ℝ} {A B Mz x₀ t₀ : ℝ}
    (ht₀ : 0 < t₀) (hz₀_cont : Continuous z₀) (hMz : ∀ v ∈ Ioc A B, |z₀ v| ≤ Mz) :
    HasDerivAt
      (fun s ↦ ∫ v in Ioc A B, z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * s)))
      (∫ v in Ioc A B, z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * t₀)) * ((x₀ - v) ^ 2 / (4 * t₀ ^ 2)))
      t₀ := by
  set Rx := |x₀ - A| + |x₀ - B| + 1
  have hRx : 0 < Rx := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (E := ℝ)
    (μ := volume.restrict (Ioc A B))
    (bound := fun _ ↦ Mz * (Rx ^ 2 / (4 * (t₀ / 2) ^ 2)))
    (F := fun s v ↦ z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * s)))
    (F' := fun s v ↦ z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * s)) * ((x₀ - v) ^ 2 / (4 * s ^ 2)))
    (Metric.ball_mem_nhds t₀ (half_pos ht₀))
    ?_ ?_ ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_).2
  · filter_upwards with s
    have hcont : Continuous (fun v ↦ z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * s))) := by fun_prop
    exact hcont.aestronglyMeasurable
  · have hcont : Continuous (fun v ↦ z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * t₀))) := by fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hcont : Continuous (fun v ↦
        z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * t₀)) * ((x₀ - v) ^ 2 / (4 * t₀ ^ 2))) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith
    have hxv : |x₀ - v| ≤ Rx :=
      abs_sub_le_of_mem_ball_Ioc (by rw [Real.dist_eq, sub_self, abs_zero]; exact zero_lt_one) hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (show (0 : ℝ) ≤ (x₀ - v) ^ 2 / (4 * s ^ 2) by positivity)]
    have hexp_le : Real.exp (-(x₀ - v) ^ 2 / (4 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    have hz_le : |z₀ v| ≤ Mz := hMz v hv
    have hMz_nonneg : 0 ≤ Mz := (abs_nonneg (z₀ v)).trans hz_le
    have hsq_le : (x₀ - v) ^ 2 ≤ Rx ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hRx.le])
    have hden_le : 4 * (t₀ / 2) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
    have hq_le : (x₀ - v) ^ 2 / (4 * s ^ 2) ≤ Rx ^ 2 / (4 * (t₀ / 2) ^ 2) :=
      div_le_div₀ (sq_nonneg _) hsq_le (by positivity) hden_le
    calc |z₀ v| * Real.exp (-(x₀ - v) ^ 2 / (4 * s)) * ((x₀ - v) ^ 2 / (4 * s ^ 2))
        ≤ Mz * 1 * (Rx ^ 2 / (4 * (t₀ / 2) ^ 2)) :=
          mul_le_mul (mul_le_mul hz_le hexp_le (Real.exp_pos _).le hMz_nonneg)
            hq_le (by positivity) (by positivity)
      _ = Mz * (Rx ^ 2 / (4 * (t₀ / 2) ^ 2)) := by ring
  · filter_upwards with v s hs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_pos : 0 < s := by linarith
    simpa [mul_assoc] using (hasDerivAt_gaussian_t (x := x₀) (v := v) hs_pos).const_mul (z₀ v)

/-- Pointwise heat-equation verification `z_t - z_{xx} = 0` on `ℝ × (0, ∞)` for
`heatKernelSol z₀` when `z₀` is continuous and supported in `(A, B)`. -/
private theorem heatKernelSol_pde {z₀ : ℝ → ℝ} {A B : ℝ}
    (hz₀_cont : Continuous z₀) (hsupp : ∀ v ∉ Ioo A B, z₀ v = 0)
    {x₀ t₀ : ℝ} (ht₀ : 0 < t₀) :
    ContDiffAt ℝ 2 (fun x ↦ heatKernelSol z₀ x t₀) x₀ ∧
    DifferentiableAt ℝ (fun t ↦ heatKernelSol z₀ x₀ t) t₀ ∧
    deriv (fun t ↦ heatKernelSol z₀ x₀ t) t₀ -
      deriv (fun x ↦ (1 : ℝ) * deriv (fun ξ ↦ heatKernelSol z₀ ξ t₀) x) x₀ = 0 := by
  obtain ⟨Mz, hMz_img⟩ := isCompact_Icc.bddAbove_image hz₀_cont.norm.continuousOn
  have hMz : ∀ v ∈ Ioc A B, |z₀ v| ≤ Mz := fun v hv ↦
    hMz_img (mem_image_of_mem _ (Ioc_subset_Icc_self hv))
  set μ := volume.restrict (Ioc A B)
  set K : ℝ → ℝ → ℝ → ℝ := fun x t v ↦ z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t))
  set Kx : ℝ → ℝ → ℝ → ℝ := fun x t v ↦
    z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t)) * (-(x - v) / (2 * t))
  set Kxx : ℝ → ℝ → ℝ → ℝ := fun x t v ↦
    z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t)) * ((x - v) ^ 2 / (4 * t ^ 2) - 1 / (2 * t))
  set Kt : ℝ → ℝ → ℝ → ℝ := fun x t v ↦
    z₀ v * Real.exp (-(x - v) ^ 2 / (4 * t)) * ((x - v) ^ 2 / (4 * t ^ 2))
  have hI_x := hasDerivAt_heatKernel_integral_x ht₀ hz₀_cont hMz
  have hI_xx := hasDerivAt_heatKernel_integral_dx ht₀ hz₀_cont hMz
  have hI_xx_cont := continuous_heatKernel_integral_dxx ht₀ hz₀_cont hMz
  have hI_t := hasDerivAt_heatKernel_integral_t (x₀ := x₀) ht₀ hz₀_cont hMz
  set c : ℝ → ℝ := fun t ↦ (4 * π * t) ^ (-(1 / 2 : ℝ))
  have hc_deriv : HasDerivAt c (c t₀ * (-(1 / (2 * t₀)))) t₀ := by
    have hb_pos : 0 < 4 * π * t₀ := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ 4 * π * t) (4 * π) t₀ := by
      simpa using (hasDerivAt_id t₀).const_mul (4 * π)
    refine (h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hb_pos.ne')).congr_deriv ?_
    dsimp [c]
    have hexp : -(1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) + (-1 : ℝ) := by norm_num
    rw [hexp, rpow_add hb_pos, rpow_neg_one]
    field_simp [Real.pi_ne_zero, ht₀.ne']
  have hz_eq_Ioc : ∀ x t, heatKernelSol z₀ x t = c t * ∫ v, K x t v ∂μ := fun x t ↦ by
    dsimp [heatKernelSol, c, K]
    rw [heatKernelSol_integral_eq_Ioc hsupp]
  have hc2_x : ContDiffAt ℝ 2 (fun x ↦ heatKernelSol z₀ x t₀) x₀ := by
    have heq_fn : (fun x ↦ heatKernelSol z₀ x t₀) = fun x ↦ c t₀ * ∫ v, K x t₀ v ∂μ :=
      funext fun x ↦ hz_eq_Ioc x t₀
    have hder1_fn : deriv (fun x ↦ ∫ v, K x t₀ v ∂μ) = fun x ↦ ∫ v, Kx x t₀ v ∂μ :=
      funext fun x ↦ (hI_x x).deriv
    have hder2_fn : deriv (fun x ↦ ∫ v, Kx x t₀ v ∂μ) = fun x ↦ ∫ v, Kxx x t₀ v ∂μ :=
      funext fun x ↦ (hI_xx x).deriv
    rw [heq_fn]
    refine (contDiff_const.mul ?_).contDiffAt
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hI_x x).differentiableAt, by simp, ?_⟩
    rw [hder1_fn, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hI_xx x).differentiableAt, by simp, ?_⟩
    rw [hder2_fn]
    exact contDiff_zero.mpr hI_xx_cont
  have hd_t : HasDerivAt (fun t ↦ heatKernelSol z₀ x₀ t)
      (c t₀ * (-(1 / (2 * t₀))) * (∫ v, K x₀ t₀ v ∂μ) + c t₀ * (∫ v, Kt x₀ t₀ v ∂μ)) t₀ := by
    rw [show (fun t ↦ heatKernelSol z₀ x₀ t) = fun t ↦ c t * ∫ v, K x₀ t v ∂μ from
      funext fun t ↦ hz_eq_Ioc x₀ t]
    exact hc_deriv.mul hI_t
  have hd_xx : deriv (fun x ↦ (1 : ℝ) * deriv (fun ξ ↦ heatKernelSol z₀ ξ t₀) x) x₀ =
      c t₀ * ∫ v, Kxx x₀ t₀ v ∂μ := by
    have hder1 : deriv (fun ξ ↦ heatKernelSol z₀ ξ t₀) = fun ξ ↦ c t₀ * ∫ v, Kx ξ t₀ v ∂μ := by
      ext ξ
      rw [show (fun ζ ↦ heatKernelSol z₀ ζ t₀) = fun ζ ↦ c t₀ * ∫ v, K ζ t₀ v ∂μ from
        funext fun ζ ↦ hz_eq_Ioc ζ t₀]
      exact ((hI_x ξ).const_mul (c t₀)).deriv
    simp only [one_mul, hder1]
    exact ((hI_xx x₀).const_mul (c t₀)).deriv
  refine ⟨hc2_x, hd_t.differentiableAt, ?_⟩
  rw [hd_t.deriv, hd_xx]
  have hint_K : Integrable (K x₀ t₀) μ := by
    have hcont : Continuous (fun v ↦ z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * t₀))) := by fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_Kt : Integrable (Kt x₀ t₀) μ := by
    have hcont : Continuous (fun v ↦
        z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * t₀)) * ((x₀ - v) ^ 2 / (4 * t₀ ^ 2))) := by
      fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint_Kxx : Integrable (Kxx x₀ t₀) μ := by
    have hcont : Continuous (fun v ↦
        z₀ v * Real.exp (-(x₀ - v) ^ 2 / (4 * t₀)) *
          ((x₀ - v) ^ 2 / (4 * t₀ ^ 2) - 1 / (2 * t₀))) := by fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcomb : (-(1 / (2 * t₀))) * (∫ v, K x₀ t₀ v ∂μ) + (∫ v, Kt x₀ t₀ v ∂μ) =
      ∫ v, Kxx x₀ t₀ v ∂μ := by
    rw [← integral_const_mul, ← integral_add (hint_K.const_mul _) hint_Kt]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp [K, Kt, Kxx]; ring
  calc c t₀ * (-(1 / (2 * t₀))) * (∫ v, K x₀ t₀ v ∂μ) + c t₀ * (∫ v, Kt x₀ t₀ v ∂μ) -
        c t₀ * ∫ v, Kxx x₀ t₀ v ∂μ
      = c t₀ * ((-(1 / (2 * t₀))) * (∫ v, K x₀ t₀ v ∂μ) + (∫ v, Kt x₀ t₀ v ∂μ) -
          ∫ v, Kxx x₀ t₀ v ∂μ) := by ring
    _ = 0 := by rw [hcomb, sub_self, mul_zero]

/-! ### Small-Time Lower Bound on `heatKernelSol` -/

private theorem integrable_gaussian_scaled {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / a)) := by
  have hg := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / a by positivity)
  refine hg.congr (ae_of_all _ fun u ↦ ?_)
  dsimp; ring_nf

private theorem integral_gaussian_scaled {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, Real.exp (-u ^ 2 / a) = Real.sqrt (a * π) := by
  have h1 := integral_gaussian (1 / a)
  have hcongr : (∫ u : ℝ, Real.exp (-u ^ 2 / a)) = ∫ u : ℝ, Real.exp (-(1 / a) * u ^ 2) :=
    integral_congr_ae (ae_of_all _ fun u ↦ by ring_nf)
  rw [hcongr, h1]
  congr 1
  field_simp [ha.ne']

/-- Small-time lower bound for `heatKernelSol z₀`: if `0 ≤ z₀ ≤ M` is continuous with
`z₀ v = M` (`M ≥ 0`) on `[-l₁ / 2, (3 / 2) * l₁]` (`l₁ > 0`), then for sufficiently small `s > 0`
we have `(3 / 4) * M ≤ heatKernelSol z₀ x s` for all `x ∈ [0, (5 / 4) * l₁]`. -/
private theorem heatKernelSol_lower_near_zero {z₀ : ℝ → ℝ} {l₁ M : ℝ}
    (hl₁ : 0 < l₁) (hM : 0 ≤ M)
    (hz₀_cont : Continuous z₀) (hz₀_nonneg : ∀ v, 0 ≤ z₀ v) (hz₀_le : ∀ v, z₀ v ≤ M)
    (hz₀_plat : ∀ v ∈ Icc (-l₁ / 2) ((3 / 2) * l₁), z₀ v = M) :
    ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) δ, ∀ x ∈ Icc 0 ((5 / 4) * l₁),
      (3 / 4 : ℝ) * M ≤ heatKernelSol z₀ x s := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · refine ⟨1, zero_lt_one, fun s hs x _ ↦ ?_⟩
    simpa using heatKernelSol_nonneg hz₀_nonneg hs.1
  have hlim : Tendsto (fun s : ℝ ↦ Real.sqrt 2 * Real.exp (-l₁ ^ 2 / (128 * s)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ -l₁ ^ 2 / (128 * s)) (𝓝[>] 0) atBot := by
      have hdiv : Tendsto (fun s : ℝ ↦ (l₁ ^ 2 / 128) * s⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
      exact (tendsto_neg_atTop_atBot.comp hdiv).congr fun s ↦ by dsimp; ring
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.sqrt 2)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (1 / 4) (by norm_num)
  refine ⟨δ, hδ, fun s hs x hx ↦ ?_⟩
  have hs_pos : 0 < s := hs.1
  have htail_small : Real.sqrt 2 * Real.exp (-l₁ ^ 2 / (128 * s)) < 1 / 4 := by
    have h1 := hsmall hs_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs.2)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  set c := (4 * π * s) ^ (-(1 / 2 : ℝ))
  have hc_pos : 0 < c := rpow_pos_of_pos (by positivity) _
  have hsubst : (∫ v : ℝ, z₀ v * Real.exp (-(x - v) ^ 2 / (4 * s))) =
      ∫ u : ℝ, z₀ (x - u) * Real.exp (-u ^ 2 / (4 * s)) := by
    rw [← MeasureTheory.integral_sub_left_eq_self
      (fun v ↦ z₀ v * Real.exp (-(x - v) ^ 2 / (4 * s))) volume x]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by ring_nf)
  have hgauss1 := integrable_gaussian_scaled (show (0 : ℝ) < 4 * s by positivity)
  have hgauss2 := integrable_gaussian_scaled (show (0 : ℝ) < 8 * s by positivity)
  have hz_int : Integrable (fun u : ℝ ↦ z₀ (x - u) * Real.exp (-u ^ 2 / (4 * s))) := by
    refine (hgauss1.const_mul M).mono'
      ((hz₀_cont.comp (continuous_const.sub continuous_id)).mul
        (Real.continuous_exp.comp
          (((continuous_id.pow 2).neg).div_const (4 * s)))).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hz₀_nonneg _) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (hz₀_le _) (Real.exp_pos _).le
  have hpt_le : ∀ u : ℝ,
      M * Real.exp (-u ^ 2 / (4 * s)) ≤
        z₀ (x - u) * Real.exp (-u ^ 2 / (4 * s)) +
          M * Real.exp (-l₁ ^ 2 / (128 * s)) * Real.exp (-u ^ 2 / (8 * s)) := by
    intro u
    by_cases hu : u ∈ Ioc (-l₁ / 4) (l₁ / 4)
    · rw [hz₀_plat (x - u) ⟨by linarith [hx.1, hu.2], by linarith [hx.2, hu.1]⟩]
      have hnonneg : 0 ≤ M * Real.exp (-l₁ ^ 2 / (128 * s)) * Real.exp (-u ^ 2 / (8 * s)) := by
        positivity
      linarith
    · rw [mem_Ioc, not_and_or, not_lt, not_le] at hu
      have hu_sq : (l₁ / 4) ^ 2 ≤ u ^ 2 := by rcases hu with hu1 | hu2 <;> nlinarith
      have hexp_split : Real.exp (-u ^ 2 / (4 * s)) ≤
          Real.exp (-l₁ ^ 2 / (128 * s)) * Real.exp (-u ^ 2 / (8 * s)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdiff : 0 ≤ (u ^ 2 - (l₁ / 4) ^ 2) / (8 * s) :=
          div_nonneg (sub_nonneg.mpr hu_sq) (by positivity)
        have hid : -u ^ 2 / (4 * s) + (u ^ 2 - (l₁ / 4) ^ 2) / (8 * s) =
            -l₁ ^ 2 / (128 * s) + -u ^ 2 / (8 * s) := by
          field_simp [hs_pos.ne']; ring
        linarith
      have hfirst_nonneg : 0 ≤ z₀ (x - u) * Real.exp (-u ^ 2 / (4 * s)) :=
        mul_nonneg (hz₀_nonneg _) (Real.exp_pos _).le
      nlinarith
  have htail_int : Integrable (fun u : ℝ ↦
      M * Real.exp (-l₁ ^ 2 / (128 * s)) * Real.exp (-u ^ 2 / (8 * s))) :=
    hgauss2.const_mul (M * Real.exp (-l₁ ^ 2 / (128 * s)))
  have hint_le := integral_mono (hgauss1.const_mul M) (hz_int.add htail_int) hpt_le
  simp only [Pi.add_apply] at hint_le
  rw [integral_const_mul, integral_add hz_int htail_int, integral_const_mul,
    integral_gaussian_scaled (show (0 : ℝ) < 4 * s by positivity),
    integral_gaussian_scaled (show (0 : ℝ) < 8 * s by positivity)] at hint_le
  have hc_g1 : c * Real.sqrt (4 * s * π) = 1 := by
    dsimp [c]
    rw [show 4 * s * π = 4 * π * s by ring, Real.sqrt_eq_rpow, ← rpow_add (by positivity)]
    norm_num
  have hc_g2 : c * Real.sqrt (8 * s * π) = Real.sqrt 2 := by
    have h8 : Real.sqrt (8 * s * π) = Real.sqrt 2 * Real.sqrt (4 * s * π) := by
      rw [← Real.sqrt_mul zero_le_two]; congr 1; ring
    rw [h8, ← mul_assoc, mul_comm c (Real.sqrt 2), mul_assoc, hc_g1, mul_one]
  dsimp [heatKernelSol]
  rw [hsubst]
  have hmul := mul_le_mul_of_nonneg_left hint_le hc_pos.le
  have hleft : c * (M * Real.sqrt (4 * s * π)) = M := by
    calc c * (M * Real.sqrt (4 * s * π)) = M * (c * Real.sqrt (4 * s * π)) := by ring
      _ = M := by rw [hc_g1, mul_one]
  have hright : c * (M * Real.exp (-l₁ ^ 2 / (128 * s)) * Real.sqrt (8 * s * π)) =
      M * (Real.sqrt 2 * Real.exp (-l₁ ^ 2 / (128 * s))) := by
    calc c * (M * Real.exp (-l₁ ^ 2 / (128 * s)) * Real.sqrt (8 * s * π))
        = M * (Real.exp (-l₁ ^ 2 / (128 * s)) * (c * Real.sqrt (8 * s * π))) := by ring
      _ = M * (Real.sqrt 2 * Real.exp (-l₁ ^ 2 / (128 * s))) := by rw [hc_g2]; ring
  rw [hleft, mul_add, hright] at hmul
  nlinarith

/-! ### Initial `L² → L∞` Regularization and `L∞` Monotonicity on `[t₁, t₂]` -/

/-- Monotonicity of `spatialSupNorm l y` between positive times `0 < t₁ ≤ t₂` for a global
solution `IsSystemSolution 0 L₀ k γ y₀ y`. -/
private theorem systemSolution_supNorm_antitone {L₀ k γ t₁ t₂ : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht₁ : 0 < t₁) (ht₁t₂ : t₁ ≤ t₂)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution 0 L₀ k γ y₀ y) :
    spatialSupNorm (movingBoundary L₀ k γ) y t₂ ≤ spatialSupNorm (movingBoundary L₀ k γ) y t₁ := by
  rcases ht₁t₂.eq_or_lt with rfl | ht₁_lt
  · exact le_rfl
  obtain ⟨hcont_sys, hlat_sys, hpde_sys, _, _, _⟩ := hsol
  set l := movingBoundary L₀ k γ
  set M₁ := spatialSupNorm l y t₁
  have hM₁_nonneg : 0 ≤ M₁ := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hbdd₁ : BddAbove (range (fun x : Ioo 0 (l t₁) ↦ |y x.1 t₁|)) := by
    have hcont₁ : ContinuousOn (fun x ↦ |y x t₁|) (Icc 0 (l t₁)) :=
      ((hcont_sys t₁ t₁ ht₁ le_rfl).comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨⟨le_rfl, le_rfl⟩, hx⟩).abs
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont₁
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC (mem_image_of_mem _ (Ioo_subset_Icc_self x.2))⟩
  have hinit_bound : ∀ x ∈ Icc 0 (l t₁), -M₁ ≤ y x t₁ ∧ y x t₁ ≤ M₁ := by
    intro x hx
    rw [← abs_le]
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [(hlat_sys t₁ ht₁).1, abs_zero]; exact hM₁_nonneg
    · rcases hx.2.eq_or_lt with hxl | hxl
      · rw [hxl, (hlat_sys t₁ ht₁).2, abs_zero]; exact hM₁_nonneg
      · exact le_ciSup hbdd₁ ⟨x, ⟨hx0, hxl⟩⟩
  have hup := noncylindrical_le_of_parabolicBoundary_le (l := l) (a := fun _ _ ↦ 1)
    (b := fun _ _ ↦ 0) (u := y) (M := M₁) ht₁_lt
    (fun (s : ℝ) hs ↦
      (differentiableAt_movingBoundary hk (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun (s : ℝ) hs ↦ movingBoundary_pos hL₀ hk (by linarith [hs.1]))
    (hcont_sys t₁ t₂ ht₁ ht₁t₂)
    (fun _ _ _ ↦ zero_lt_one)
    (fun _ _ _ ↦ continuousAt_const)
    (fun p hs hx ↦ by
      obtain ⟨hc2, htd, _, heq⟩ := hpde_sys p ⟨by linarith [hs.1], hx⟩
      refine ⟨hc2, htd, ?_⟩
      rw [zero_mul, add_zero]
      simpa using heq.le)
    (fun x hx ↦ (hinit_bound x hx).2)
    (fun (s : ℝ) hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      rw [(hlat_sys s hs_pos).1, (hlat_sys s hs_pos).2]
      exact ⟨hM₁_nonneg, hM₁_nonneg⟩)
  have hlow := noncylindrical_ge_of_parabolicBoundary_ge (l := l) (a := fun _ _ ↦ 1)
    (b := fun _ _ ↦ 0) (u := y) (m := -M₁) ht₁_lt
    (fun (s : ℝ) hs ↦
      (differentiableAt_movingBoundary hk (by linarith [hs.1])).continuousAt.continuousWithinAt)
    (fun (s : ℝ) hs ↦ movingBoundary_pos hL₀ hk (by linarith [hs.1]))
    (hcont_sys t₁ t₂ ht₁ ht₁t₂)
    (fun _ _ _ ↦ zero_lt_one)
    (fun _ _ _ ↦ continuousAt_const)
    (fun p hs hx ↦ by
      obtain ⟨hc2, htd, _, heq⟩ := hpde_sys p ⟨by linarith [hs.1], hx⟩
      refine ⟨hc2, htd, ?_⟩
      rw [zero_mul, add_zero]
      simpa using heq.ge)
    (fun x hx ↦ (hinit_bound x hx).1)
    (fun (s : ℝ) hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      rw [(hlat_sys s hs_pos).1, (hlat_sys s hs_pos).2]
      exact ⟨neg_nonpos.mpr hM₁_nonneg, neg_nonpos.mpr hM₁_nonneg⟩)
  have hne₂ : Nonempty (Ioo 0 (l t₂)) :=
    ⟨⟨l t₂ / 2, half_pos (movingBoundary_pos hL₀ hk (by linarith)),
      half_lt_self (movingBoundary_pos hL₀ hk (by linarith))⟩⟩
  refine ciSup_le fun x ↦ ?_
  exact abs_le.mpr ⟨hlow t₂ ⟨ht₁t₂, le_rfl⟩ x.1 (Ioo_subset_Icc_self x.2),
    hup t₂ ⟨ht₁t₂, le_rfl⟩ x.1 (Ioo_subset_Icc_self x.2)⟩

/-- Instantaneous `L² → L∞` regularization at `t = 1` via the energy dissipation identity and mean
value theorem on `[1/2, 1]`: `sup_{x ∈ (0, l(1))} |y(x, 1)| ≤ l(1)^{1/2} ‖y₀‖_{L²(0, L₀)}`. -/
private theorem systemSolution_supNorm_at_one_le {L₀ k γ : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 0 ≤ γ)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution 0 L₀ k γ y₀ y) :
    spatialSupNorm (movingBoundary L₀ k γ) y 1 ≤
      Real.sqrt (movingBoundary L₀ k γ 1) * ‖y₀‖ := by
  have ⟨hcont_sys, hlat_sys, hpde_sys, hen_sys, hl2_sys, _⟩ := hsol
  set l := movingBoundary L₀ k γ
  set E : ℝ → ℝ := fun t ↦ ∫ x in Ioo 0 (l t), y x t ^ 2
  have hE_cont : ContinuousOn E (Icc (1 / 2) 1) := fun t ht ↦
    (hen_sys t (by linarith [ht.1])).2.1.continuousAt.continuousWithinAt
  have hE_diff : DifferentiableOn ℝ E (Ioo (1 / 2) 1) := fun t ht ↦
    (hen_sys t (by linarith [ht.1])).2.1.differentiableWithinAt
  obtain ⟨t_star, ht_star, hmv⟩ :=
    exists_deriv_eq_slope E (by norm_num : (1 / 2 : ℝ) < 1) hE_cont hE_diff
  norm_num at hmv
  have ht_pos : 0 < t_star := by linarith [ht_star.1]
  obtain ⟨hint_grad, _, hderivE⟩ := hen_sys t_star ht_pos
  have hint_grad' : IntegrableOn (fun x ↦ deriv (fun ξ ↦ y ξ t_star) x ^ 2) (Ioo 0 (l t_star)) := by
    simpa using hint_grad
  have hgrad_le : ∫ x in Ioo 0 (l t_star), deriv (fun ξ ↦ y ξ t_star) x ^ 2 ≤ ‖y₀‖ ^ 2 := by
    have hE1_nonneg : 0 ≤ E 1 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hEhalf_le : E (1 / 2) ≤ ‖y₀‖ ^ 2 := hl2_sys (1 / 2) (by norm_num)
    have hderivE' : deriv E t_star =
        -2 * ∫ x in Ioo 0 (l t_star), deriv (fun ξ ↦ y ξ t_star) x ^ 2 := by
      simpa [E] using hderivE
    linarith
  have hlt_star_pos : 0 < l t_star := movingBoundary_pos hL₀ hk ht_pos.le
  have hlt_star_le : l t_star ≤ l 1 := by
    dsimp [l]
    rw [movingBoundary_def, movingBoundary_def]
    have h1 : 1 ≤ 1 + k * t_star := by nlinarith
    have h2 : 1 + k * t_star ≤ 1 + k * 1 := by nlinarith [ht_star.2]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) h2 hγ) hL₀.le
  have hcont_t : ContinuousOn (fun x ↦ y x t_star) (Icc 0 (l t_star)) :=
    (hcont_sys t_star t_star ht_pos le_rfl).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨⟨le_rfl, le_rfl⟩, hx⟩
  have hderiv_t : ∀ x ∈ Ioo 0 (l t_star),
      HasDerivAt (fun ξ ↦ y ξ t_star) (deriv (fun ξ ↦ y ξ t_star) x) x := fun x hx ↦
    ((hpde_sys (x, t_star) ⟨ht_pos, hx⟩).1.differentiableAt two_ne_zero).hasDerivAt
  have hne : Nonempty (Ioo 0 (l t_star)) :=
    ⟨⟨l t_star / 2, half_pos hlt_star_pos, half_lt_self hlt_star_pos⟩⟩
  have hsup_star : spatialSupNorm l y t_star ≤ Real.sqrt (l 1) * ‖y₀‖ := by
    refine ciSup_le fun x ↦ ?_
    have hsq := MeasureTheory.sq_le_mul_integral_sq_of_left_zero hlt_star_pos hcont_t
      (hlat_sys t_star ht_pos).1 hderiv_t hint_grad' (Ioo_subset_Icc_self x.2)
    have hgrad_nonneg : 0 ≤ ∫ ξ in Ioo 0 (l t_star), deriv (fun ζ ↦ y ζ t_star) ξ ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    have hsq' : |y x.1 t_star| ^ 2 ≤ (Real.sqrt (l 1) * ‖y₀‖) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (movingBoundary_pos hL₀ hk zero_le_one).le]
      calc y x.1 t_star ^ 2
          ≤ l t_star * ∫ ξ in Ioo 0 (l t_star), deriv (fun ζ ↦ y ζ t_star) ξ ^ 2 := hsq
        _ ≤ l 1 * ‖y₀‖ ^ 2 := mul_le_mul hlt_star_le hgrad_le hgrad_nonneg
            (movingBoundary_pos hL₀ hk zero_le_one).le
    have hnonneg : 0 ≤ Real.sqrt (l 1) * ‖y₀‖ := by positivity
    nlinarith [abs_nonneg (y x.1 t_star)]
  exact (systemSolution_supNorm_antitone hL₀ hk ht_pos ht_star.2.le hsol).trans hsup_star

/-! ### Comparison Between `y(x, 1 + s)` and `heatKernelSol z₀ x s` (`\eqref{4.2}`) -/

/-- Parabolic comparison on `[ε, T - 1]`: for `sgn ∈ {1, -1}`, if `sgn * y(x, 1 + ε) ≤ z(x, ε)`
on `[0, l(1 + ε)]` and `z₀ ≥ 0` is continuous and supported in `(A, B)`, then
`sgn * y(x, 1 + s) ≤ z(x, s)` on `{(x, s) : ε ≤ s ≤ T - 1, 0 ≤ x ≤ l(1 + s)}`. -/
private theorem signed_solution_le_heatKernelSol {L₀ k γ A B ε T sgn : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hε : 0 < ε) (hεT : ε < T - 1)
    {z₀ : ℝ → ℝ} (hAB : A < B) (hz₀_cont : Continuous z₀)
    (hz₀_nonneg : ∀ v, 0 ≤ z₀ v) (hsupp : ∀ v ∉ Ioo A B, z₀ v = 0)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution 0 L₀ k γ y₀ y)
    (hinit : ∀ x ∈ Icc 0 (movingBoundary L₀ k γ (1 + ε)),
      sgn * y x (1 + ε) ≤ heatKernelSol z₀ x ε) :
    ∀ s ∈ Icc ε (T - 1), ∀ x ∈ Icc 0 (movingBoundary L₀ k γ (1 + s)),
      sgn * y x (1 + s) ≤ heatKernelSol z₀ x s := by
  have ⟨hcont_sys, hlat_sys, hpde_sys, _, _, _⟩ := hsol
  set l_s : ℝ → ℝ := fun s ↦ movingBoundary L₀ k γ (1 + s)
  set y₁ : ℝ → ℝ → ℝ := fun x s ↦ y x (1 + s)
  set z : ℝ → ℝ → ℝ := heatKernelSol z₀
  have hl_s_cont : ContinuousOn l_s (Icc ε (T - 1)) := fun s hs ↦
    ((differentiableAt_movingBoundary hk
      (add_pos zero_lt_one (hε.trans_le hs.1)).le).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  have hl_s_pos : ∀ s ∈ Icc ε (T - 1), 0 < l_s s := fun s hs ↦
    movingBoundary_pos hL₀ hk (add_pos zero_lt_one (hε.trans_le hs.1)).le
  have hy₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y₁ p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc ε (T - 1) ∧ p.1 ∈ Icc 0 (l_s p.2)} := by
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, 1 + p.2))
        {p : ℝ × ℝ | p.2 ∈ Icc ε (T - 1) ∧ p.1 ∈ Icc 0 (l_s p.2)} :=
      continuous_fst.continuousOn.prodMk (continuous_const.add continuous_snd).continuousOn
    exact (hcont_sys (1 + ε) T (add_pos zero_lt_one hε) (by linarith)).comp hmap
      fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hz_cont : ContinuousOn (fun p : ℝ × ℝ ↦ z p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc ε (T - 1) ∧ p.1 ∈ Icc 0 (l_s p.2)} :=
    (heatKernelSol_continuousOn hAB hz₀_cont hsupp).mono fun p hp ↦
      ⟨mem_univ _, hε.trans_le hp.1.1⟩
  have hres := noncylindrical_le_of_parabolicBoundary_le (l := l_s) (a := fun _ _ ↦ 1)
    (b := fun _ _ ↦ 0) (u := fun x s ↦ sgn * y₁ x s - z x s) (M := 0)
    hεT hl_s_cont hl_s_pos ((continuousOn_const.mul hy₁_cont).sub hz_cont)
    (fun _ _ _ ↦ zero_lt_one) (fun _ _ _ ↦ continuousAt_const)
    (fun p hs hx ↦ ?_)
    (fun x hx ↦ by linarith [hinit x hx])
    (fun s hs ↦ by
      have hs_pos : 0 < s := hε.trans_le hs.1
      have hs1 : 0 < 1 + s := add_pos zero_lt_one hs_pos
      dsimp [y₁, l_s]
      rw [(hlat_sys (1 + s) hs1).1, (hlat_sys (1 + s) hs1).2]
      simp only [mul_zero, zero_sub]
      exact ⟨neg_nonpos.mpr (heatKernelSol_nonneg hz₀_nonneg hs_pos),
        neg_nonpos.mpr (heatKernelSol_nonneg hz₀_nonneg hs_pos)⟩)
  · intro s hs x hx
    linarith [hres s hs x hx]
  · have hs_pos : 0 < p.2 := hε.trans hs.1
    obtain ⟨hc2_y, htd_y, _, heq_y⟩ := hpde_sys (p.1, 1 + p.2) ⟨add_pos zero_lt_one hs_pos, hx⟩
    obtain ⟨hc2_z, htd_z, heq_z⟩ := heatKernelSol_pde hz₀_cont hsupp hs_pos
    have hshift : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 p.2 := by
      simpa using (hasDerivAt_id p.2).const_add 1
    have htd_y' : HasDerivAt (fun r ↦ y₁ p.1 r) (deriv (fun t ↦ y p.1 t) (1 + p.2)) p.2 :=
      (htd_y.hasDerivAt.comp p.2 hshift).congr_deriv (mul_one _)
    refine ⟨(contDiffAt_const.mul hc2_y).sub hc2_z,
      ((htd_y'.const_mul sgn).sub htd_z.hasDerivAt).differentiableAt, ?_⟩
    have hd_t : deriv (fun r ↦ sgn * y₁ p.1 r - z p.1 r) p.2 =
        sgn * deriv (fun t ↦ y p.1 t) (1 + p.2) - deriv (fun r ↦ z p.1 r) p.2 :=
      ((htd_y'.const_mul sgn).sub htd_z.hasDerivAt).deriv
    have hev_dx : deriv (fun ξ ↦ sgn * y₁ ξ p.2 - z ξ p.2) =ᶠ[𝓝 p.1]
        fun ξ ↦ sgn * deriv (fun ζ ↦ y ζ (1 + p.2)) ξ - deriv (fun ζ ↦ z ζ p.2) ξ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with ξ hξ
      obtain ⟨hc2_y', _, _, _⟩ := hpde_sys (ξ, 1 + p.2) ⟨add_pos zero_lt_one hs_pos, hξ⟩
      obtain ⟨hc2_z', _, _⟩ := heatKernelSol_pde hz₀_cont hsupp hs_pos
      exact (((hc2_y'.differentiableAt two_ne_zero).hasDerivAt.const_mul sgn).sub
        (hc2_z'.differentiableAt two_ne_zero).hasDerivAt).deriv
    have hev_ax : (fun x ↦ (1 : ℝ) * deriv (fun ξ ↦ sgn * y₁ ξ p.2 - z ξ p.2) x) =ᶠ[𝓝 p.1]
        fun x ↦ sgn * ((1 : ℝ) * deriv (fun ζ ↦ y ζ (1 + p.2)) x) -
          (1 : ℝ) * deriv (fun ζ ↦ z ζ p.2) x := by
      filter_upwards [hev_dx] with ξ hξ; rw [hξ]; ring
    have hd_a1 : DifferentiableAt ℝ (fun x ↦ (1 : ℝ) * deriv (fun ζ ↦ y ζ (1 + p.2)) x) p.1 :=
      ((hc2_y.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).const_mul 1
    have hd_a2 : DifferentiableAt ℝ (fun x ↦ (1 : ℝ) * deriv (fun ζ ↦ z ζ p.2) x) p.1 :=
      ((hc2_z.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).const_mul 1
    have hd_sub : deriv (fun x ↦ sgn * ((1 : ℝ) * deriv (fun ζ ↦ y ζ (1 + p.2)) x) -
        (1 : ℝ) * deriv (fun ζ ↦ z ζ p.2) x) p.1 =
        sgn * deriv (fun x ↦ (1 : ℝ) * deriv (fun ζ ↦ y ζ (1 + p.2)) x) p.1 -
          deriv (fun x ↦ (1 : ℝ) * deriv (fun ζ ↦ z ζ p.2) x) p.1 :=
      ((hd_a1.hasDerivAt.const_mul sgn).sub hd_a2.hasDerivAt).deriv
    rw [hd_t, hev_ax.deriv_eq, hd_sub, hev_dx.self_of_nhds, zero_mul, add_zero]
    have heq_y' : deriv (fun t ↦ y p.1 t) (1 + p.2) -
        deriv (fun x ↦ (1 : ℝ) * deriv (fun ζ ↦ y ζ (1 + p.2)) x) p.1 = 0 := by
      simpa using heq_y
    linear_combination sgn * heq_y' - heq_z

private theorem systemSolution_abs_le_supNorm {L₀ k γ t x : ℝ} (ht : 0 < t)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution 0 L₀ k γ y₀ y)
    (hx : x ∈ Icc 0 (movingBoundary L₀ k γ t)) :
    |y x t| ≤ spatialSupNorm (movingBoundary L₀ k γ) y t := by
  have ⟨hcont_sys, hlat_sys, _, _, _, _⟩ := hsol
  set l := movingBoundary L₀ k γ
  have hsup_nonneg : 0 ≤ spatialSupNorm l y t := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  rcases hx.1.eq_or_lt with rfl | hx0
  · rw [(hlat_sys t ht).1, abs_zero]; exact hsup_nonneg
  · rcases hx.2.eq_or_lt with hxl | hxl
    · rw [hxl, (hlat_sys t ht).2, abs_zero]; exact hsup_nonneg
    · have hbdd : BddAbove (range (fun ξ : Ioo 0 (l t) ↦ |y ξ.1 t|)) := by
        have hcont_t : ContinuousOn (fun ξ ↦ |y ξ t|) (Icc 0 (l t)) :=
          ((hcont_sys t t ht le_rfl).comp (continuous_id.prodMk continuous_const).continuousOn
            fun ξ hξ ↦ ⟨⟨le_rfl, le_rfl⟩, hξ⟩).abs
        obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hcont_t
        exact ⟨B₀, by rintro _ ⟨ξ, rfl⟩; exact hB₀ (mem_image_of_mem _ (Ioo_subset_Icc_self ξ.2))⟩
      exact le_ciSup hbdd ⟨x, ⟨hx0, hxl⟩⟩

/-- **Theorem 1.1 (iii) Case 2 (`\eqref{4.1}`–`\eqref{4.2}`)**: for `0 < L₀`,
`0 < k`, and `γ > 1 / 2`, system `\eqref{e1}` in the nondegenerate case `α = 0` is polynomially
stable in the `L∞` sense with `O(t^{-1/2})` decay, proved by comparing `y(x, 1 + s)` against the
1D whole-line heat-kernel solution `z(x, s)` on `(0, l(1 + s))`. -/
theorem nondegenerate_polynomial_stable_gt_half {L₀ k γ : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : 1 / 2 < γ) :
    IsPolynomiallyStable 0 L₀ k γ := by
  set l := movingBoundary L₀ k γ
  set l₁ := l 1
  have hl₁ : 0 < l₁ := movingBoundary_pos hL₀ hk zero_le_one
  set C_half := Real.sqrt l₁
  set C := (2 * π) ^ (-(1 / 2 : ℝ)) * (6 * l₁ * C_half) + 1
  have hC : 0 < C := by
    have : 0 ≤ (2 * π) ^ (-(1 / 2 : ℝ)) * (6 * l₁ * C_half) := by positivity
    linarith
  refine ⟨C, hC, 1 / 2, by norm_num, 2, zero_lt_two, X, by simp,
    fun t ht ↦ by simp; linarith, ?_⟩
  intro y₀ y hsol T hT
  have hM₁_bound : spatialSupNorm l y 1 ≤ C_half * ‖y₀‖ :=
    systemSolution_supNorm_at_one_le hL₀ hk (by linarith) hsol
  set M₁ := spatialSupNorm l y 1
  have hM₁_nonneg : 0 ≤ M₁ := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  obtain ⟨ψ₀, hψ₀_smooth, hψ₀_nonneg, hψ₀_le1, hψ₀_supp, hψ₀_plat, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := -l₁) (b := 2 * l₁) (half_pos hl₁)
  set z₀ : ℝ → ℝ := fun v ↦ (2 * M₁) * ψ₀ v
  have hz₀_cont : Continuous z₀ := continuous_const.mul hψ₀_smooth.continuous
  have hz₀_nonneg : ∀ v, 0 ≤ z₀ v := fun v ↦ mul_nonneg (by positivity) (hψ₀_nonneg v)
  have hz₀_le : ∀ v, z₀ v ≤ 2 * M₁ := fun v ↦
    mul_le_of_le_one_right (by positivity) (hψ₀_le1 v)
  have hz₀_supp : ∀ v ∉ Ioo (-l₁) (2 * l₁), z₀ v = 0 := fun v hv ↦ by
    dsimp [z₀]; rw [hψ₀_supp v hv, mul_zero]
  have hz₀_plat : ∀ v ∈ Icc (-l₁ / 2) ((3 / 2) * l₁), z₀ v = 2 * M₁ := fun v hv ↦ by
    dsimp [z₀]; rw [hψ₀_plat v ⟨by linarith [hv.1], by linarith [hv.2]⟩, mul_one]
  have hz₀_int_le : ∫ v : ℝ, z₀ v ≤ 6 * l₁ * C_half * ‖y₀‖ := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioc (-l₁) (2 * l₁)) fun v hv ↦ hz₀_supp v fun h ↦ hv (Ioo_subset_Ioc_self h)]
    have hmono : ∫ v in Ioc (-l₁) (2 * l₁), z₀ v ≤ ∫ _ in Ioc (-l₁) (2 * l₁), (2 * M₁) :=
      setIntegral_mono_on (hz₀_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun v _ ↦ hz₀_le v
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_neg_eq_add,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
    calc ∫ v in Ioc (-l₁) (2 * l₁), z₀ v ≤ 6 * l₁ * M₁ := by linarith
      _ ≤ 6 * l₁ * (C_half * ‖y₀‖) := by gcongr
      _ = 6 * l₁ * C_half * ‖y₀‖ := by ring
  obtain ⟨δ₁, hδ₁, hsmall_z⟩ :=
    heatKernelSol_lower_near_zero hl₁ (by positivity) hz₀_cont hz₀_nonneg hz₀_le hz₀_plat
  have hl_cont_1 : ContinuousAt (fun s : ℝ ↦ l (1 + s)) 0 :=
    (differentiableAt_movingBoundary hk (by norm_num)).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt
  obtain ⟨δ₂, hδ₂, hsmall_l⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hl_cont_1.tendsto (l₁ / 4) (div_pos hl₁ (by norm_num)))
  set ε := min (min (δ₁ / 2) (δ₂ / 2)) (1 / 2)
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hδ₁) (half_pos hδ₂)) (by norm_num)
  have hε_lt_δ₁ : ε < δ₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁)
  have hε_lt_δ₂ : ε < δ₂ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂)
  have hε_lt_S : ε < T - 1 := by have : ε ≤ 1 / 2 := min_le_right _ _; linarith
  have hl_eps_le : l (1 + ε) ≤ (5 / 4) * l₁ := by
    have hdist : dist ε 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]; exact hε_lt_δ₂
    have h1 := hsmall_l hdist
    rw [Real.dist_eq, add_zero, abs_lt] at h1
    dsimp [l₁]; linarith
  have hinit_cmp : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      ∀ x ∈ Icc 0 (l (1 + ε)), sgn * y x (1 + ε) ≤ heatKernelSol z₀ x ε := by
    intro sgn hsgn x hx
    have h1 : sgn * y x (1 + ε) ≤ |y x (1 + ε)| := by
      rcases hsgn with rfl | rfl
      · simpa using le_abs_self (y x (1 + ε))
      · simpa using neg_le_abs (y x (1 + ε))
    have hy_le : |y x (1 + ε)| ≤ M₁ :=
      (systemSolution_abs_le_supNorm (by linarith) hsol hx).trans
        (systemSolution_supNorm_antitone hL₀ hk zero_lt_one (by linarith) hsol)
    have hz_ge := hsmall_z ε ⟨hε_pos, hε_lt_δ₁⟩ x ⟨hx.1, hx.2.trans hl_eps_le⟩
    linarith
  have hAB : -l₁ < 2 * l₁ := by linarith
  have hpos := signed_solution_le_heatKernelSol hL₀ hk hε_pos hε_lt_S
    hAB hz₀_cont hz₀_nonneg hz₀_supp hsol (hinit_cmp 1 (Or.inl rfl))
    (T - 1) ⟨hε_lt_S.le, le_rfl⟩
  have hneg := signed_solution_le_heatKernelSol hL₀ hk hε_pos hε_lt_S
    hAB hz₀_cont hz₀_nonneg hz₀_supp hsol (hinit_cmp (-1) (Or.inr rfl))
    (T - 1) ⟨hε_lt_S.le, le_rfl⟩
  have hS_pos : 0 < T - 1 := by linarith
  have hlT_pos : 0 < l T := movingBoundary_pos hL₀ hk (by linarith)
  have hne : Nonempty (Ioo 0 (l T)) := ⟨⟨l T / 2, half_pos hlT_pos, half_lt_self hlT_pos⟩⟩
  have hsup_le : spatialSupNorm l y T ≤ (4 * π * (T - 1)) ^ (-(1 / 2 : ℝ)) * ∫ v : ℝ, z₀ v := by
    refine ciSup_le fun x ↦ ?_
    have hx_s : x.1 ∈ Icc 0 (movingBoundary L₀ k γ (1 + (T - 1))) := by
      rw [add_sub_cancel]; exact Ioo_subset_Icc_self x.2
    have hp1 := hpos x.1 hx_s
    have hn1 := hneg x.1 hx_s
    rw [add_sub_cancel, one_mul] at hp1
    rw [add_sub_cancel, neg_one_mul] at hn1
    have habs : |y x.1 T| ≤ heatKernelSol z₀ x.1 (T - 1) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hz_ub := abs_heatKernelSol_le hz₀_cont hz₀_nonneg hz₀_supp hS_pos (x := x.1)
    rw [abs_of_nonneg (heatKernelSol_nonneg hz₀_nonneg hS_pos)] at hz_ub
    exact habs.trans hz_ub
  have hdecay_T : (4 * π * (T - 1)) ^ (-(1 / 2 : ℝ)) ≤
      (2 * π) ^ (-(1 / 2 : ℝ)) * T ^ (-(1 / 2 : ℝ)) := by
    have h1 : (4 * π * (T - 1)) ^ (-(1 / 2 : ℝ)) ≤ (2 * π * T) ^ (-(1 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos]) (by norm_num)
    rwa [mul_rpow (show (0 : ℝ) ≤ 2 * π by positivity) (by linarith)] at h1
  have hint_nonneg : 0 ≤ ∫ v : ℝ, z₀ v := integral_nonneg hz₀_nonneg
  have hC_step : (2 * π) ^ (-(1 / 2 : ℝ)) * (6 * l₁ * C_half) ≤ C := by dsimp [C]; linarith
  have hT_rpow_nonneg : 0 ≤ T ^ (-(1 / 2 : ℝ)) := rpow_nonneg (by linarith) _
  simp only [eval_X]
  calc spatialSupNorm l y T
      ≤ (4 * π * (T - 1)) ^ (-(1 / 2 : ℝ)) * ∫ v : ℝ, z₀ v := hsup_le
    _ ≤ ((2 * π) ^ (-(1 / 2 : ℝ)) * T ^ (-(1 / 2 : ℝ))) * (6 * l₁ * C_half * ‖y₀‖) :=
        mul_le_mul hdecay_T hz₀_int_le hint_nonneg (by positivity)
    _ = ((2 * π) ^ (-(1 / 2 : ℝ)) * (6 * l₁ * C_half)) * ‖y₀‖ * T ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ C * ‖y₀‖ * T ^ (-(1 / 2 : ℝ)) := by gcongr

end Papers.arxiv_2511_05783
