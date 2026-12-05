module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain,
   Xiaoyuan Wang, "Pre-Schwarzian and Schwarzian norm Estimates for Robertson class",
   arXiv:2511.16702, https://arxiv.org/abs/2511.16702. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16702.Defs

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Extremal Families for the Robertson Class

Constructs the explicit extremal families used for sharpness witnesses, intended-domain
non-vacuity, and counterexamples across the formalization:

- `Papers.arxiv_2511_16702.robertsonExtremal`: closed-form extremal function
  $h_{\alpha,\zeta} \in \mathcal{S}_\alpha$ with derivative
  $(1 - \zeta z)^{-2 e^{-i\alpha} \cos\alpha}$.
- `Papers.arxiv_2511_16702.robertsonOddExtremal`: odd extremal function
  $g_{\alpha,\zeta}(z) = \int_0^z (1 - \zeta w^2)^{-e^{-i\alpha} \cos\alpha}\,dw \in
  \mathcal{S}_\alpha$ with $g_{\alpha,\zeta}''(0) = 0$.
- `Papers.arxiv_2511_16702.paperCandidateExtremal`: the paper's candidate family
  $f_\alpha(z) = \int_0^z (1 - \xi^2)^{-\cos\alpha}\,d\xi$.
-/

public section

namespace Papers.arxiv_2511_16702

open Complex PaperLib Filter Metric Set Topology
open scoped Real

private lemma exp_I_mul_add_exp_neg_I_mul' (α : ℝ) :
    Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α)) = 2 * (Real.cos α : ℂ) := by
  have h1 : Complex.exp (Complex.I * α) = Complex.cos α + Complex.sin α * Complex.I := by
    rw [mul_comm]; exact Complex.exp_mul_I α
  have h2 : Complex.exp (-(Complex.I * α)) = Complex.cos α - Complex.sin α * Complex.I := by
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg]
  rw [h1, h2]
  push_cast
  ring

private lemma exp_I_mul_re' (α : ℝ) : (Complex.exp (Complex.I * α)).re = Real.cos α := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

private lemma re_div_one_sub_pos {α : ℝ} (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    {w : ℂ} (hw : ‖w‖ < 1) :
    0 < (Complex.exp (Complex.I * α) + 2 * (Real.cos α : ℂ) * (w / (1 - w))).re := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hne : 1 - w ≠ 0 := by
    intro h0
    have : w = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hw
    exact lt_irrefl 1 hw
  rw [Complex.add_re, exp_I_mul_re']
  have hprod_re : (2 * (Real.cos α : ℂ) * (w / (1 - w))).re =
      2 * Real.cos α * (w / (1 - w)).re := by
    rw [show (2 * (Real.cos α : ℂ)) = ((2 * Real.cos α : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  have hdiv_re : (w / (1 - w)).re = (w.re - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, Complex.sq_norm w, Complex.normSq_apply w]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  rw [hprod_re, hdiv_re]
  have hpos_den : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    ring
  have hnum_eq : Real.cos α + 2 * Real.cos α * ((w.re - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2) =
      Real.cos α * (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
    field_simp [hpos_den.ne']
    rw [hsq]
    ring
  rw [hnum_eq]
  have h1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  positivity

private lemma one_sub_mul_mem_slitPlane {ζ z : ℂ} (hζ : ‖ζ‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - ζ * z ∈ Complex.slitPlane := by
  have hnorm : ‖ζ * z‖ < 1 := by
    rw [norm_mul, hζ, one_mul]
    exact mem_ball_zero_iff.mp hz
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : (ζ * z).re ≤ ‖ζ * z‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma two_exp_neg_I_mul_cos (α : ℝ) :
    2 * Complex.exp (-(Complex.I * α)) * (Real.cos α : ℂ) =
      1 + Complex.exp (-(2 * Complex.I * α)) := by
  have h := exp_I_mul_add_exp_neg_I_mul' α
  calc 2 * Complex.exp (-(Complex.I * α)) * (Real.cos α : ℂ)
      = Complex.exp (-(Complex.I * α)) * (2 * (Real.cos α : ℂ)) := by ring
    _ = Complex.exp (-(Complex.I * α)) *
          (Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α))) := by rw [← h]
    _ = Complex.exp (-(Complex.I * α) + Complex.I * α) +
          Complex.exp (-(Complex.I * α) + -(Complex.I * α)) := by
          rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    _ = 1 + Complex.exp (-(2 * Complex.I * α)) := by
          rw [neg_add_cancel, Complex.exp_zero]
          congr 2; ring

/-! ### Closed-form extremal $h_{\alpha,\zeta}$ -/

/-- Closed-form extremal function $h_{\alpha,\zeta} \in \mathcal{S}_\alpha$ with derivative
$(1 - \zeta z)^{-2 e^{-i\alpha} \cos\alpha}$. -/
noncomputable def robertsonExtremal (α : ℝ) (ζ : ℂ) (z : ℂ) : ℂ :=
  (Complex.exp (-(Complex.exp (-(2 * Complex.I * α))) * Complex.log (1 - ζ * z)) - 1) /
    (ζ * Complex.exp (-(2 * Complex.I * α)))

/-- Function-level unfolding of `robertsonExtremal`. -/
theorem robertsonExtremal_def (α : ℝ) (ζ : ℂ) :
    robertsonExtremal α ζ = fun z ↦
      (Complex.exp (-(Complex.exp (-(2 * Complex.I * α))) * Complex.log (1 - ζ * z)) - 1) /
        (ζ * Complex.exp (-(2 * Complex.I * α))) := by
  rfl

/-- Pointwise evaluation of `robertsonExtremal`. -/
@[simp, grind =]
theorem robertsonExtremal_apply (α : ℝ) (ζ z : ℂ) :
    robertsonExtremal α ζ z =
      (Complex.exp (-(Complex.exp (-(2 * Complex.I * α))) * Complex.log (1 - ζ * z)) - 1) /
        (ζ * Complex.exp (-(2 * Complex.I * α))) := by
  rfl

/-- Exact derivative of `robertsonExtremal α ζ` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_robertsonExtremal {α : ℝ} {ζ z : ℂ} (hζ : ‖ζ‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (robertsonExtremal α ζ)
      (Complex.exp (-(2 * Complex.exp (-(Complex.I * α)) * Real.cos α) *
        Complex.log (1 - ζ * z))) z := by
  have hslit := one_sub_mul_mem_slitPlane hζ hz
  have hne : 1 - ζ * z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hζne : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ; norm_num at hζ
  set c : ℂ := Complex.exp (-(2 * Complex.I * α))
  have hcne : c ≠ 0 := Complex.exp_ne_zero _
  have h1 : HasDerivAt (fun w ↦ 1 - ζ * w) (-ζ) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul ζ)
  have h2 : HasDerivAt (fun w ↦ Complex.log (1 - ζ * w)) (-ζ / (1 - ζ * z)) z :=
    h1.clog hslit
  have h3 : HasDerivAt (fun w ↦ -c * Complex.log (1 - ζ * w))
      (-c * (-ζ / (1 - ζ * z))) z := h2.const_mul (-c)
  have h4 : HasDerivAt
      (fun w ↦ (Complex.exp (-c * Complex.log (1 - ζ * w)) - 1) / (ζ * c))
      (Complex.exp (-c * Complex.log (1 - ζ * z)) * (-c * (-ζ / (1 - ζ * z))) / (ζ * c)) z :=
    (h3.cexp.sub_const 1).div_const (ζ * c)
  rw [robertsonExtremal_def]
  refine h4.congr_deriv ?_
  have hexp_log : Complex.exp (Complex.log (1 - ζ * z)) = 1 - ζ * z := Complex.exp_log hne
  have hsplit : Complex.exp (-(2 * Complex.exp (-(Complex.I * α)) * Real.cos α) *
      Complex.log (1 - ζ * z)) =
      Complex.exp (-c * Complex.log (1 - ζ * z)) / (1 - ζ * z) := by
    rw [two_exp_neg_I_mul_cos]
    have harg : -((1 + c) * Complex.log (1 - ζ * z)) =
        -c * Complex.log (1 - ζ * z) - Complex.log (1 - ζ * z) := by ring
    rw [show -(1 + c) * Complex.log (1 - ζ * z) = -((1 + c) * Complex.log (1 - ζ * z)) by ring,
      harg, Complex.exp_sub, hexp_log]
  rw [hsplit]
  field_simp [hζne, hcne, hne]

/-- Exact pre-Schwarzian derivative of `robertsonExtremal α ζ` on `Metric.ball (0 : ℂ) 1`. -/
theorem preSchwarzian_robertsonExtremal {α : ℝ} {ζ z : ℂ} (hζ : ‖ζ‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.preSchwarzian (robertsonExtremal α ζ) z =
      2 * ζ * Complex.exp (-(Complex.I * α)) * Real.cos α / (1 - ζ * z) := by
  have hslit := one_sub_mul_mem_slitPlane hζ hz
  have hne : 1 - ζ * z ≠ 0 := Complex.slitPlane_ne_zero hslit
  set a : ℂ := 2 * Complex.exp (-(Complex.I * α)) * Real.cos α
  have hd_eq : Set.EqOn (deriv (robertsonExtremal α ζ))
      (fun w ↦ Complex.exp (-a * Complex.log (1 - ζ * w))) (Metric.ball 0 1) :=
    fun w hw ↦ (hasDerivAt_robertsonExtremal hζ hw).deriv
  have hd1 : deriv (robertsonExtremal α ζ) z = Complex.exp (-a * Complex.log (1 - ζ * z)) :=
    hd_eq hz
  have h1 : HasDerivAt (fun w ↦ 1 - ζ * w) (-ζ) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_id z).const_mul ζ)
  have hd2 : deriv (deriv (robertsonExtremal α ζ)) z =
      Complex.exp (-a * Complex.log (1 - ζ * z)) * (-a * (-ζ / (1 - ζ * z))) := by
    rw [(hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    exact ((h1.clog hslit).const_mul (-a)).cexp.deriv
  rw [Complex.preSchwarzian_apply, hd1, hd2, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  dsimp only [a]
  field_simp [hne]

/-- `robertsonExtremal α ζ` belongs to `IsRobertson α` for every $\alpha \in (-\pi/2, \pi/2)$
and $\zeta \in \mathbb{T}$. -/
theorem isRobertson_robertsonExtremal {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    IsRobertson α (robertsonExtremal α ζ) := by
  have hdiff : DifferentiableOn ℂ (robertsonExtremal α ζ) (Metric.ball 0 1) :=
    fun z hz ↦ (hasDerivAt_robertsonExtremal hζ hz).differentiableAt.differentiableWithinAt
  have h0 : robertsonExtremal α ζ 0 = 0 := by simp [robertsonExtremal_apply]
  have hd0 : deriv (robertsonExtremal α ζ) 0 = 1 := by
    rw [(hasDerivAt_robertsonExtremal hζ (mem_ball_self one_pos)).deriv]
    simp
  rw [isRobertson_iff]
  refine ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, h0, hd0⟩,
    Complex.isLocallyUnivalent_iff.mpr ⟨hdiff, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
  · rw [(hasDerivAt_robertsonExtremal hζ hz).deriv]
    exact Complex.exp_ne_zero _
  · rw [preSchwarzian_robertsonExtremal hζ hz]
    have hnorm : ‖ζ * z‖ < 1 := by
      rw [norm_mul, hζ, one_mul]; exact mem_ball_zero_iff.mp hz
    have hne : 1 - ζ * z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane hζ hz)
    have hmul : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexpr : Complex.exp (Complex.I * α) *
        (1 + z * (2 * ζ * Complex.exp (-(Complex.I * α)) * Real.cos α / (1 - ζ * z))) =
        Complex.exp (Complex.I * α) + 2 * (Real.cos α : ℂ) * (ζ * z / (1 - ζ * z)) := by
      linear_combination (2 * ζ * z * (Real.cos α : ℂ) / (1 - ζ * z)) * hmul
    rw [hexpr]
    exact re_div_one_sub_pos hα hnorm

/-- Intended-domain non-vacuity of `IsRobertson α`: for every $\alpha \in (-\pi/2, \pi/2)$,
there exists a non-linear function $f \in \mathcal{S}_\alpha$ (with $f''(0) \neq 0$). -/
theorem exists_isRobertson_nonlinear {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ∃ f : ℂ → ℂ, IsRobertson α f ∧ deriv (deriv f) 0 ≠ 0 := by
  refine ⟨robertsonExtremal α 1, isRobertson_robertsonExtremal hα norm_one, ?_⟩
  have hP := preSchwarzian_robertsonExtremal (α := α) (ζ := 1) (z := 0) norm_one
    (mem_ball_self one_pos)
  rw [Complex.preSchwarzian_apply,
    (hasDerivAt_robertsonExtremal (α := α) norm_one (mem_ball_self one_pos)).deriv] at hP
  simp only [mul_zero, sub_zero, Complex.log_one, Complex.exp_zero, div_one, mul_one] at hP
  rw [hP]
  have hcos : (Real.cos α : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo hα).ne'
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hcos

/-! ### Odd extremal family $g_{\alpha,\zeta}$ ($g''(0) = 0$) and paper candidate $f_\alpha$ -/

private lemma one_sub_mul_sq_mem_slitPlane {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - ζ * z ^ 2 ∈ Complex.slitPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm : ‖ζ * z ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    calc ‖ζ‖ * ‖z‖ ^ 2 ≤ 1 * ‖z‖ ^ 2 := by gcongr
      _ = ‖z‖ ^ 2 := one_mul _
      _ < 1 := hsq
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : (ζ * z ^ 2).re ≤ ‖ζ * z ^ 2‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma exists_primitive_exp_neg_const_log_one_sub_mul_sq (c ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt g (Complex.exp (-c * Complex.log (1 - ζ * z ^ 2))) z := by
  have hG : DifferentiableOn ℂ
      (fun z ↦ Complex.exp (-c * Complex.log (1 - ζ * z ^ 2))) (Metric.ball 0 1) := by
    intro z hz
    have hslit := one_sub_mul_sq_mem_slitPlane hζ hz
    have h1 : HasDerivAt (fun w ↦ 1 - ζ * w ^ 2) (-(ζ * (2 * z))) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_pow 2 z).const_mul ζ)
    exact ((h1.clog hslit).const_mul (-c)).cexp.differentiableAt.differentiableWithinAt
  obtain ⟨H, hH⟩ := hG.isExactOn_ball
  refine ⟨fun z ↦ H z - H 0, sub_self _, fun z hz ↦ (hH z hz).sub_const (H 0)⟩

/-- Holomorphic primitive $g_{\alpha,\zeta}(z) = \int_0^z (1 - \zeta w^2)^{-e^{-i\alpha}\cos\alpha}
\,dw$ on `Metric.ball (0 : ℂ) 1`, satisfying $g_{\alpha,\zeta} \in \mathcal{S}_\alpha$ and
$g_{\alpha,\zeta}''(0) = 0$ for every $\alpha \in (-\pi/2, \pi/2)$ and `‖ζ‖ ≤ 1`. -/
noncomputable def robertsonOddExtremal (α : ℝ) (ζ : ℂ) : ℂ → ℂ :=
  if hζ : ‖ζ‖ ≤ 1 then
    Classical.choose
      (exists_primitive_exp_neg_const_log_one_sub_mul_sq
        (Complex.exp (-(Complex.I * α)) * Real.cos α) ζ hζ)
  else fun _ ↦ 0

/-- `robertsonOddExtremal α ζ 0 = 0` for `‖ζ‖ ≤ 1`. -/
@[simp]
theorem robertsonOddExtremal_zero {α : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    robertsonOddExtremal α ζ 0 = 0 := by
  simp only [robertsonOddExtremal, hζ, ↓reduceDIte]
  exact (Classical.choose_spec
    (exists_primitive_exp_neg_const_log_one_sub_mul_sq
      (Complex.exp (-(Complex.I * α)) * Real.cos α) ζ hζ)).1

/-- Exact derivative of `robertsonOddExtremal α ζ` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_robertsonOddExtremal {α : ℝ} {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (robertsonOddExtremal α ζ)
      (Complex.exp (-(Complex.exp (-(Complex.I * α)) * Real.cos α) *
        Complex.log (1 - ζ * z ^ 2))) z := by
  simp only [robertsonOddExtremal, hζ, ↓reduceDIte]
  exact (Classical.choose_spec
    (exists_primitive_exp_neg_const_log_one_sub_mul_sq
      (Complex.exp (-(Complex.I * α)) * Real.cos α) ζ hζ)).2 z hz

/-- Exact pre-Schwarzian derivative of `robertsonOddExtremal α ζ` on `Metric.ball (0 : ℂ) 1`. -/
theorem preSchwarzian_robertsonOddExtremal {α : ℝ} {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.preSchwarzian (robertsonOddExtremal α ζ) z =
      2 * ζ * Complex.exp (-(Complex.I * α)) * Real.cos α * z / (1 - ζ * z ^ 2) := by
  have hslit := one_sub_mul_sq_mem_slitPlane hζ hz
  have hne : 1 - ζ * z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  set c : ℂ := Complex.exp (-(Complex.I * α)) * Real.cos α
  have hd_eq : Set.EqOn (deriv (robertsonOddExtremal α ζ))
      (fun w ↦ Complex.exp (-c * Complex.log (1 - ζ * w ^ 2))) (Metric.ball 0 1) :=
    fun w hw ↦ (hasDerivAt_robertsonOddExtremal hζ hw).deriv
  have hd1 : deriv (robertsonOddExtremal α ζ) z =
      Complex.exp (-c * Complex.log (1 - ζ * z ^ 2)) := hd_eq hz
  have h1 : HasDerivAt (fun w ↦ 1 - ζ * w ^ 2) (-(ζ * (2 * z))) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_pow 2 z).const_mul ζ)
  have hd2 : deriv (deriv (robertsonOddExtremal α ζ)) z =
      Complex.exp (-c * Complex.log (1 - ζ * z ^ 2)) * (-c * (-(ζ * (2 * z)) / (1 - ζ * z ^ 2))) :=
    by
      rw [(hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
      exact ((h1.clog hslit).const_mul (-c)).cexp.deriv
  rw [Complex.preSchwarzian_apply, hd1, hd2, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  dsimp only [c]
  field_simp [hne]

/-- `robertsonOddExtremal α ζ` has vanishing second derivative at `0`. -/
@[simp]
theorem deriv_deriv_robertsonOddExtremal_zero {α : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    deriv (deriv (robertsonOddExtremal α ζ)) 0 = 0 := by
  have hP := preSchwarzian_robertsonOddExtremal (α := α) hζ (mem_ball_self one_pos)
  rw [Complex.preSchwarzian_apply,
    (hasDerivAt_robertsonOddExtremal hζ (mem_ball_self one_pos)).deriv] at hP
  simpa using hP

/-- `robertsonOddExtremal α ζ` belongs to `IsRobertson α` for every $\alpha \in (-\pi/2, \pi/2)$
and `‖ζ‖ ≤ 1`. -/
theorem isRobertson_robertsonOddExtremal {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    IsRobertson α (robertsonOddExtremal α ζ) := by
  have hdiff : DifferentiableOn ℂ (robertsonOddExtremal α ζ) (Metric.ball 0 1) :=
    fun z hz ↦ (hasDerivAt_robertsonOddExtremal hζ hz).differentiableAt.differentiableWithinAt
  have hd0 : deriv (robertsonOddExtremal α ζ) 0 = 1 := by
    rw [(hasDerivAt_robertsonOddExtremal hζ (mem_ball_self one_pos)).deriv]; simp
  rw [isRobertson_iff]
  refine ⟨Complex.isNormalizedAnalytic_iff.mpr ⟨hdiff, robertsonOddExtremal_zero hζ, hd0⟩,
    Complex.isLocallyUnivalent_iff.mpr ⟨hdiff, fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
  · rw [(hasDerivAt_robertsonOddExtremal hζ hz).deriv]; exact Complex.exp_ne_zero _
  · rw [preSchwarzian_robertsonOddExtremal hζ hz]
    set w : ℂ := ζ * z ^ 2
    have hnorm : ‖w‖ < 1 := by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [norm_mul, norm_pow]
      have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      calc ‖ζ‖ * ‖z‖ ^ 2 ≤ 1 * ‖z‖ ^ 2 := by gcongr
        _ = ‖z‖ ^ 2 := one_mul _
        _ < 1 := hsq
    have hne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mul_sq_mem_slitPlane hζ hz)
    have hmul : Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hexpr : Complex.exp (Complex.I * α) *
        (1 + z * (2 * ζ * Complex.exp (-(Complex.I * α)) * Real.cos α * z / (1 - w))) =
        Complex.exp (Complex.I * α) + 2 * (Real.cos α : ℂ) * (w / (1 - w)) := by
      dsimp only [w]
      linear_combination (2 * ζ * z ^ 2 * (Real.cos α : ℂ) / (1 - ζ * z ^ 2)) * hmul
    rw [hexpr]
    exact re_div_one_sub_pos hα hnorm

/-- Exact Schwarzian derivative of `robertsonOddExtremal α ζ` on `Metric.ball (0 : ℂ) 1`. -/
theorem schwarzian_robertsonOddExtremal {α : ℝ} {ζ z : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian (robertsonOddExtremal α ζ) z =
      2 * ζ * Complex.exp (-(Complex.I * α)) * Real.cos α *
        (1 + (1 - Complex.exp (-(Complex.I * α)) * Real.cos α) * ζ * z ^ 2) /
        (1 - ζ * z ^ 2) ^ 2 := by
  have hdiff : DifferentiableOn ℂ (robertsonOddExtremal α ζ) (Metric.ball 0 1) :=
    fun w hw ↦ (hasDerivAt_robertsonOddExtremal hζ hw).differentiableAt.differentiableWithinAt
  have hana : AnalyticAt ℂ (robertsonOddExtremal α ζ) z :=
    hdiff.analyticAt (isOpen_ball.mem_nhds hz)
  have hne_df : deriv (robertsonOddExtremal α ζ) z ≠ 0 := by
    rw [(hasDerivAt_robertsonOddExtremal hζ hz).deriv]; exact Complex.exp_ne_zero _
  rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hana hne_df]
  set c : ℂ := Complex.exp (-(Complex.I * α)) * Real.cos α
  have hlog : Set.EqOn (logDeriv (deriv (robertsonOddExtremal α ζ)))
      (fun w ↦ 2 * ζ * c * w / (1 - ζ * w ^ 2)) (Metric.ball 0 1) := by
    intro w hw
    rw [logDeriv_apply, ← Complex.preSchwarzian_apply,
      preSchwarzian_robertsonOddExtremal hζ hw]
    dsimp only [c]; ring
  have hne : 1 - ζ * z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mul_sq_mem_slitPlane hζ hz)
  have hderiv_log : deriv (logDeriv (deriv (robertsonOddExtremal α ζ))) z =
      2 * ζ * c * (1 + ζ * z ^ 2) / (1 - ζ * z ^ 2) ^ 2 := by
    rw [(hlog.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hnum : HasDerivAt (fun w ↦ 2 * ζ * c * w) (2 * ζ * c) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * ζ * c)
    have hden : HasDerivAt (fun w ↦ 1 - ζ * w ^ 2) (-(ζ * (2 * z))) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub ((hasDerivAt_pow 2 z).const_mul ζ)
    rw [(hnum.fun_div hden hne).deriv]
    field_simp [hne]
    ring
  rw [hderiv_log, hlog hz]
  dsimp only [c]
  field_simp [hne]
  ring

/-- The candidate extremal family $f_\alpha(z) = \int_0^z (1 - \xi^2)^{-\cos\alpha}\,d\xi$
on `Metric.ball (0 : ℂ) 1` (with $f_\alpha(0) = 0$). -/
noncomputable def paperCandidateExtremal (α : ℝ) : ℂ → ℂ :=
  Classical.choose
    (exists_primitive_exp_neg_const_log_one_sub_mul_sq (Real.cos α : ℂ) 1 (by simp))

/-- `paperCandidateExtremal α 0 = 0`. -/
@[simp]
theorem paperCandidateExtremal_zero (α : ℝ) : paperCandidateExtremal α 0 = 0 :=
  (Classical.choose_spec
    (exists_primitive_exp_neg_const_log_one_sub_mul_sq (Real.cos α : ℂ) 1 (by simp))).1

/-- Exact derivative of `paperCandidateExtremal α` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasDerivAt_paperCandidateExtremal (α : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (paperCandidateExtremal α)
      (Complex.exp (-(Real.cos α : ℂ) * Complex.log (1 - z ^ 2))) z := by
  have h := (Classical.choose_spec
    (exists_primitive_exp_neg_const_log_one_sub_mul_sq (Real.cos α : ℂ) 1 (by simp))).2 z hz
  unfold paperCandidateExtremal
  simpa only [one_mul] using h

/-- Exact pre-Schwarzian derivative of `paperCandidateExtremal α` on `Metric.ball (0 : ℂ) 1`. -/
theorem preSchwarzian_paperCandidateExtremal (α : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Complex.preSchwarzian (paperCandidateExtremal α) z = 2 * Real.cos α * z / (1 - z ^ 2) := by
  have hslit : 1 - z ^ 2 ∈ Complex.slitPlane := by
    simpa using one_sub_mul_sq_mem_slitPlane (ζ := 1) (by simp) hz
  have hne : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hd_eq : Set.EqOn (deriv (paperCandidateExtremal α))
      (fun w ↦ Complex.exp (-(Real.cos α : ℂ) * Complex.log (1 - w ^ 2))) (Metric.ball 0 1) :=
    fun w hw ↦ (hasDerivAt_paperCandidateExtremal α hw).deriv
  have hd1 := hd_eq hz
  have h1 : HasDerivAt (fun w ↦ 1 - w ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_pow 2 z)
  have hd2 : deriv (deriv (paperCandidateExtremal α)) z =
      Complex.exp (-(Real.cos α : ℂ) * Complex.log (1 - z ^ 2)) *
        (-(Real.cos α : ℂ) * (-(2 * z) / (1 - z ^ 2))) := by
    rw [(hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    exact ((h1.clog hslit).const_mul (-(Real.cos α : ℂ))).cexp.deriv
  rw [Complex.preSchwarzian_apply, hd1, hd2, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  field_simp [hne]

/-- Exact Schwarzian derivative of `paperCandidateExtremal α` on `Metric.ball (0 : ℂ) 1`. -/
theorem schwarzian_paperCandidateExtremal (α : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    TauCeti.schwarzian (paperCandidateExtremal α) z =
      2 * Real.cos α * (1 + (1 - Real.cos α) * z ^ 2) / (1 - z ^ 2) ^ 2 := by
  have hdiff : DifferentiableOn ℂ (paperCandidateExtremal α) (Metric.ball 0 1) :=
    fun w hw ↦ (hasDerivAt_paperCandidateExtremal α hw).differentiableAt.differentiableWithinAt
  have hana : AnalyticAt ℂ (paperCandidateExtremal α) z :=
    hdiff.analyticAt (isOpen_ball.mem_nhds hz)
  have hne_df : deriv (paperCandidateExtremal α) z ≠ 0 := by
    rw [(hasDerivAt_paperCandidateExtremal α hz).deriv]; exact Complex.exp_ne_zero _
  rw [TauCeti.schwarzian_eq_deriv_logDeriv_deriv_sub hana hne_df]
  have hlog : Set.EqOn (logDeriv (deriv (paperCandidateExtremal α)))
      (fun w ↦ 2 * (Real.cos α : ℂ) * w / (1 - w ^ 2)) (Metric.ball 0 1) := by
    intro w hw
    rw [logDeriv_apply, ← Complex.preSchwarzian_apply, preSchwarzian_paperCandidateExtremal α hw]
  have hslit : 1 - z ^ 2 ∈ Complex.slitPlane := by
    simpa using one_sub_mul_sq_mem_slitPlane (ζ := 1) (by simp) hz
  have hne : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hderiv_log : deriv (logDeriv (deriv (paperCandidateExtremal α))) z =
      2 * (Real.cos α : ℂ) * (1 + z ^ 2) / (1 - z ^ 2) ^ 2 := by
    rw [(hlog.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]
    have hnum : HasDerivAt (fun w ↦ 2 * (Real.cos α : ℂ) * w) (2 * (Real.cos α : ℂ)) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * (Real.cos α : ℂ))
    have hden : HasDerivAt (fun w ↦ 1 - w ^ 2) (-(2 * z)) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_pow 2 z)
    rw [(hnum.fun_div hden hne).deriv]
    field_simp [hne]
    ring
  rw [hderiv_log, hlog hz]
  field_simp [hne]
  ring

private lemma one_add_div_one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 + z) / (1 - z) ∈ Complex.slitPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1m : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (by
    simpa using one_sub_mul_mem_slitPlane (ζ := 1) norm_one hz)
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  have hden : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1m)
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hnum : (1 + z).re * (1 - z).re / ‖1 - z‖ ^ 2 + (1 + z).im * (1 - z).im / ‖1 - z‖ ^ 2 =
      (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    rw [← add_div, Complex.sq_norm z, Complex.normSq_apply z]
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, zero_add, zero_sub]
    ring
  rw [hnum]
  exact div_pos hpos hden

/-- At $\alpha = 0$, `paperCandidateExtremal 0` coincides with $\frac{1}{2}\log\frac{1+z}{1-z}$
on `Metric.ball (0 : ℂ) 1`. -/
theorem paperCandidateExtremal_zero_eqOn :
    Set.EqOn (paperCandidateExtremal 0)
      (fun z ↦ (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z))) (Metric.ball 0 1) := by
  have hsub_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt
        (fun w ↦ paperCandidateExtremal 0 w - (1 / 2 : ℂ) * Complex.log ((1 + w) / (1 - w)))
        0 z := by
    intro z hz
    have h1m : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (by
      simpa using one_sub_mul_mem_slitPlane (ζ := 1) norm_one hz)
    have h1m2 : 1 - z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero (by
      simpa using one_sub_mul_sq_mem_slitPlane (ζ := 1) (by simp) hz)
    have h1p : 1 + z ≠ 0 := by intro h0; apply h1m2; linear_combination (1 - z) * h0
    have hq_slit := one_add_div_one_sub_mem_slitPlane hz
    have hnum : HasDerivAt (fun w ↦ 1 + w) 1 z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_add (hasDerivAt_id z)
    have hden : HasDerivAt (fun w ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)
    have hq : HasDerivAt (fun w ↦ (1 + w) / (1 - w)) (2 / (1 - z) ^ 2) z := by
      refine (hnum.fun_div hden h1m).congr_deriv ?_
      field_simp [h1m]; ring
    have hlog := (hq.clog hq_slit).const_mul (1 / 2 : ℂ)
    refine ((hasDerivAt_paperCandidateExtremal 0 hz).fun_sub hlog).congr_deriv ?_
    simp only [Real.cos_zero, Complex.ofReal_one, neg_one_mul, Complex.exp_neg,
      Complex.exp_log h1m2]
    field_simp [h1m, h1p, h1m2]
    ring
  have hdiff : DifferentiableOn ℂ
      (fun z ↦ paperCandidateExtremal 0 z - (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)))
      (Metric.ball 0 1) :=
    fun z hz ↦ (hsub_deriv z hz).differentiableAt.differentiableWithinAt
  intro z hz
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
    hdiff (fun w hw ↦ (hsub_deriv w hw).deriv) hz (mem_ball_self one_pos)
  simp only [paperCandidateExtremal_zero, add_zero, sub_zero, div_one, Complex.log_one, mul_zero,
    sub_self] at hconst
  exact sub_eq_zero.mp hconst

end Papers.arxiv_2511_16702
