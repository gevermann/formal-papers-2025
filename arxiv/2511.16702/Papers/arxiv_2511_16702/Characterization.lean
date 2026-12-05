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
public import Papers.arxiv_2511_16702.Extremals

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analytic Characterizations of the Robertson Class

Formalizes the Schwarz lemma on the Schur class, the subordination characterization of the
Robertson class $\mathcal{S}_\alpha$, the pre-Schwarzian characterizations and equality
conditions, the sharp repair and counterexample for the unrotated norm characterization, and the
convex-function specializations.

## Main declarations

- `Papers.arxiv_2511_16702.schwarz_lemma`: Schwarz lemma with equality characterization on
  `IsSchurClass`.
- `Papers.arxiv_2511_16702.isRobertson_iff_isSubordinate`: subordination characterization of
  `IsRobertson α`.
- `Papers.arxiv_2511_16702.theorem_2_1_i_iff_ii`,
  `Papers.arxiv_2511_16702.theorem_2_1_ii_strict_unless`,
  `Papers.arxiv_2511_16702.theorem_2_1_ii_eq_of_deriv_eq`,
  `Papers.arxiv_2511_16702.theorem_2_1_i_iff_iii_repaired`,
  `Papers.arxiv_2511_16702.theorem_2_1_iii_literal_false`: quadratic real-part and hyperbolic
  pre-Schwarzian characterizations of `IsRobertson α`, equality characterization, sharp repair,
  and disproof of the unrotated literal statement for $\alpha \neq 0$.
- `Papers.arxiv_2511_16702.corollary_2_1_literal_rhs_nonreal`,
  `Papers.arxiv_2511_16702.corollary_2_1_unrotated_re_false`,
  `Papers.arxiv_2511_16702.corollary_2_1_at_zero`,
  `Papers.arxiv_2511_16702.corollary_2_1_at_zero_mul`,
  `Papers.arxiv_2511_16702.eq_2_3_iff`,
  `Papers.arxiv_2511_16702.corollary_2_1_rotated`: analysis and valid corollaries of the
  quadratic real-part inequality.
- `Papers.arxiv_2511_16702.corollary_2_2`, `Papers.arxiv_2511_16702.eq_2_4_iff`:
  convex-function characterization at $\alpha = 0$.
-/

public section

namespace Papers.arxiv_2511_16702

open Complex PaperLib Filter Metric Set Topology
open scoped Real

/-! ### Auxiliary trigonometric and algebraic identities -/

private lemma exp_I_mul_re (α : ℝ) : (Complex.exp (Complex.I * α)).re = Real.cos α := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re]

private lemma exp_I_mul_im (α : ℝ) : (Complex.exp (Complex.I * α)).im = Real.sin α := by
  rw [mul_comm, Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]

private lemma exp_neg_I_mul_re (α : ℝ) : (Complex.exp (-(Complex.I * α))).re = Real.cos α := by
  rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]

private lemma exp_neg_I_mul_im (α : ℝ) : (Complex.exp (-(Complex.I * α))).im = -Real.sin α := by
  rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im]

private lemma exp_I_mul_add_exp_neg_I_mul (α : ℝ) :
    Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α)) = 2 * (Real.cos α : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, exp_I_mul_re, exp_neg_I_mul_re]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, exp_I_mul_im, exp_neg_I_mul_im]
    ring

private lemma exp_I_mul_mul_exp_neg_I_mul (α : ℝ) :
    Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α)) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private lemma re_cayley_mobius_pos {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α)) * w) / (1 - w)).re := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hne : 1 - w ≠ 0 := by
    intro h0
    have : w = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hw
    exact lt_irrefl 1 hw
  have hsplit :
      (Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α)) * w) / (1 - w) =
        Complex.exp (Complex.I * α) + 2 * (Real.cos α : ℂ) * (w / (1 - w)) := by
    have hsum := exp_I_mul_add_exp_neg_I_mul α
    rw [div_eq_iff hne, add_mul, mul_div_assoc', div_mul_cancel₀ _ hne]
    linear_combination w * hsum
  rw [hsplit, Complex.add_re, exp_I_mul_re]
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

private lemma norm_sq_denom_sub_norm_sq_eq (α : ℝ) (z P : ℂ) :
    ‖2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z * P‖ ^ 2 - ‖P‖ ^ 2 =
      4 * Real.cos α ^ 2 + 4 * Real.cos α * (Complex.exp (Complex.I * α) * (z * P)).re -
        (1 - ‖z‖ ^ 2) * ‖P‖ ^ 2 := by
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    exp_I_mul_re, exp_I_mul_im, exp_neg_I_mul_re, exp_neg_I_mul_im]
  linear_combination 4 * Real.cos α ^ 2 * hcs

private lemma norm_sq_hyperbolic_sub_sq_eq (α : ℝ) (z P : ℂ) :
    ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * P -
        2 * Complex.exp (-(Complex.I * α)) * Real.cos α * starRingEnd ℂ z‖ ^ 2 -
      (2 * Real.cos α) ^ 2 =
    (1 - ‖z‖ ^ 2) *
      ((1 - ‖z‖ ^ 2) * ‖P‖ ^ 2 - 4 * Real.cos α * (Complex.exp (Complex.I * α) * (z * P)).re -
        4 * Real.cos α ^ 2) := by
  have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.conj_re, Complex.conj_im, exp_I_mul_re, exp_I_mul_im,
    exp_neg_I_mul_re, exp_neg_I_mul_im]
  linear_combination 4 * Real.cos α ^ 2 * (z.re ^ 2 + z.im ^ 2) * hcs

private lemma one_sub_mul_mem_slitPlane' {ζ z : ℂ} (hζ : ‖ζ‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - ζ * z ∈ Complex.slitPlane := by
  have hnorm : ‖ζ * z‖ < 1 := by
    rw [norm_mul, hζ, one_mul]
    exact mem_ball_zero_iff.mp hz
  rw [Complex.mem_slitPlane_iff]
  left
  have hre : (ζ * z).re ≤ ‖ζ * z‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-! ### Schwarz Lemma on the Schur class -/

/-- The Schwarz lemma on `IsSchurClass`: if `f` is analytic on the unit disc with `‖f z‖ ≤ 1` and
`f 0 = 0`, then `‖f z‖ ≤ ‖z‖` on the unit disc, `‖deriv f 0‖ ≤ 1`, and equality at a nonzero point
or for the derivative at the origin forces `f` to be a unimodular rotation on the unit disc. -/
theorem schwarz_lemma {f : ℂ → ℂ} (hf : IsSchurClass f) (h0 : f 0 = 0) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ ‖z‖) ∧
    ‖deriv f 0‖ ≤ 1 ∧
    (((∃ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 ∧ ‖f w‖ = ‖w‖) ∨ ‖deriv f 0‖ = 1) →
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ζ * z) := by
  obtain ⟨hf_diff, hf_le⟩ := isSchurClass_iff.mp hf
  have hmaps : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1) :=
    fun z hz ↦ mem_closedBall_zero_iff.mpr (hf_le z hz)
  have hmaps0 : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall (f 0) 1) := by
    rwa [h0]
  refine ⟨fun z hz ↦ Complex.norm_le_norm_of_mapsTo_ball hf_diff hmaps h0 (mem_ball_zero_iff.mp hz),
    Complex.norm_deriv_le_one_of_mapsTo_ball hf_diff hmaps0 one_pos, fun hcase ↦ ?_⟩
  have hex : ∃ z₀ ∈ Metric.ball (0 : ℂ) 1, ‖dslope f 0 z₀‖ = 1 / 1 := by
    rcases hcase with ⟨w, hw, hwne, hwnorm⟩ | hd1
    · refine ⟨w, hw, ?_⟩
      rw [dslope_of_ne _ hwne, slope_def_field, h0, sub_zero, sub_zero, norm_div, hwnorm,
        div_self (norm_ne_zero_iff.mpr hwne), div_one]
    · exact ⟨0, mem_ball_self one_pos, by rw [dslope_same, hd1, div_one]⟩
  obtain ⟨ζ, hζ, heq⟩ :=
    Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hf_diff hmaps0 hex
  refine ⟨ζ, by simpa using hζ, fun z hz ↦ ?_⟩
  have hfz := heq hz
  simp only [h0, zero_add, sub_zero, smul_eq_mul] at hfz
  rw [hfz, mul_comm]

/-! ### Subordination characterization of the Robertson class -/

/-- Subordination characterization of the Robertson class: for $\alpha \in (-\pi/2, \pi/2)$ and a
normalized locally univalent analytic function `f`, `IsRobertson α f` holds if and only if
$e^{i\alpha}(1 + z P_f(z))$ is subordinate to $(e^{i\alpha} + e^{-i\alpha} z)/(1 - z)$ on the unit
disc. -/
theorem isRobertson_iff_isSubordinate {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ}
    (hA : Complex.IsNormalizedAnalytic f) (hU : Complex.IsLocallyUnivalent f) :
    IsRobertson α f ↔
      Complex.IsSubordinate
        (fun z ↦ Complex.exp (Complex.I * α) * (1 + z * Complex.preSchwarzian f z))
        (fun z ↦ (Complex.exp (Complex.I * α) + Complex.exp (-(Complex.I * α)) * z) / (1 - z)) := by
  constructor
  · intro hf
    rw [Complex.isSubordinate_iff]
    refine ⟨fun z ↦ z * robertsonSchurMap α f z, isSchwarzMap_mul_robertsonSchurMap hα hf,
      fun z hz ↦ ?_⟩
    dsimp only [Function.comp_apply]
    set ω : ℂ := z * robertsonSchurMap α f z
    have hne : 1 - ω ≠ 0 := one_sub_mul_robertsonSchurMap_ne_zero hα hf hz
    have hP : z * Complex.preSchwarzian f z =
        2 * Complex.exp (-(Complex.I * α)) * Real.cos α * ω / (1 - ω) := by
      rw [preSchwarzian_eq_robertsonSchurMap hα hf hz]
      dsimp only [ω]
      ring
    rw [hP, eq_div_iff hne]
    have hmul := exp_I_mul_mul_exp_neg_I_mul α
    have hsum := exp_I_mul_add_exp_neg_I_mul α
    have h1 : Complex.exp (Complex.I * α) *
        (1 + 2 * Complex.exp (-(Complex.I * α)) * Real.cos α * ω / (1 - ω)) * (1 - ω) =
        Complex.exp (Complex.I * α) * (1 - ω) +
          2 * (Complex.exp (Complex.I * α) * Complex.exp (-(Complex.I * α))) * Real.cos α * ω := by
      field_simp [hne]
    rw [h1, hmul]
    linear_combination -ω * hsum
  · intro hsub
    rw [Complex.isSubordinate_iff] at hsub
    obtain ⟨ω, hω, heq⟩ := hsub
    rw [isRobertson_iff]
    refine ⟨hA, hU, fun z hz ↦ ?_⟩
    have hfz := heq hz
    dsimp only [Function.comp_apply] at hfz
    rw [hfz]
    exact re_cayley_mobius_pos hα (mem_ball_zero_iff.mp (hω.mapsTo hz))

/-! ### Quadratic real-part and hyperbolic pre-Schwarzian characterizations -/

/-- Equivalence between `IsRobertson α f` and the pointwise quadratic real-part pre-Schwarzian
inequality on the unit disc for $\alpha \in (-\pi/2, \pi/2)$. -/
theorem theorem_2_1_i_iff_ii {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ}
    (hA : Complex.IsNormalizedAnalytic f) (hU : Complex.IsLocallyUnivalent f) :
    IsRobertson α f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        1 - Real.cos α + (1 - ‖z‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
          (1 + Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  constructor
  · intro hf z hz
    have hS : ‖robertsonSchurMap α f z‖ ≤ 1 :=
      (isSchurClass_iff.mp (isSchurClass_robertsonSchurMap hα hf)).2 z hz
    have hden :
        2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z * Complex.preSchwarzian f z ≠ 0 :=
      robertsonSchurMap_denom_ne_zero hα hf hz
    rw [robertsonSchurMap_apply, norm_div, div_le_one (norm_pos_iff.mpr hden)] at hS
    have hsq : ‖Complex.preSchwarzian f z‖ ^ 2 ≤
        ‖2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z * Complex.preSchwarzian f z‖ ^ 2 := by
      nlinarith [norm_nonneg (Complex.preSchwarzian f z),
        norm_nonneg (2 * Complex.exp (-(Complex.I * α)) * Real.cos α +
          z * Complex.preSchwarzian f z)]
    have hid := norm_sq_denom_sub_norm_sq_eq α z (Complex.preSchwarzian f z)
    have hre1 : (1 + Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re =
        1 + (Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re := by
      simp
    rw [hre1]
    have h4cos : 0 < 4 * Real.cos α := by positivity
    rw [← mul_le_mul_iff_right₀ h4cos]
    have hmul_lhs :
        4 * Real.cos α *
          (1 - Real.cos α + (1 - ‖z‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z‖ ^ 2) =
        4 * Real.cos α - 4 * Real.cos α ^ 2 + (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian f z‖ ^ 2 := by
      field_simp [h4cos.ne']
    rw [hmul_lhs]
    linarith
  · intro hineq
    rw [isRobertson_iff]
    refine ⟨hA, hU, fun z hz ↦ ?_⟩
    have hle := hineq z hz
    have hre_split : (Complex.exp (Complex.I * α) * (1 + z * Complex.preSchwarzian f z)).re =
        Real.cos α + (Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re := by
      rw [mul_add, mul_one, Complex.add_re, exp_I_mul_re]
    have hre1 : (1 + Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re =
        1 + (Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re := by
      simp
    rw [hre1] at hle
    rw [hre_split]
    by_cases hP : Complex.preSchwarzian f z = 0
    · rw [hP]
      simpa using hcos
    · have hnorm_z : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have h1mz : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      have hPsq : 0 < ‖Complex.preSchwarzian f z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hP)
      have hterm : 0 < (1 - ‖z‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z‖ ^ 2 := by
        positivity
      linarith

/-- If a function's derivative on the unit disc agrees with the extremal derivative
$\exp(-2 e^{-i\alpha}\cos\alpha \log(1 - \zeta z))$ for some unimodular $\zeta$, then equality
holds throughout the unit disc in the quadratic real-part pre-Schwarzian inequality. -/
theorem theorem_2_1_ii_eq_of_deriv_eq {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z = Complex.exp (-(2 * Complex.exp (-(Complex.I * α)) * Real.cos α) *
        Complex.log (1 - ζ * z))) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 - Real.cos α + (1 - ‖z‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z‖ ^ 2 =
        (1 + Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have h4cos : 0 < 4 * Real.cos α := by positivity
  have hd_eq : Set.EqOn (deriv f) (deriv (robertsonExtremal α ζ)) (Metric.ball 0 1) := by
    intro w hw
    rw [hd w hw, (hasDerivAt_robertsonExtremal hζ hw).deriv]
  intro z hz
  have hP : Complex.preSchwarzian f z =
      2 * ζ * Complex.exp (-(Complex.I * α)) * Real.cos α / (1 - ζ * z) := by
    rw [Complex.preSchwarzian_apply, hd_eq hz,
      (hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
      ← Complex.preSchwarzian_apply, preSchwarzian_robertsonExtremal hζ hz]
  have hne : 1 - ζ * z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane' hζ hz)
  set a : ℂ := 2 * Complex.exp (-(Complex.I * α)) * Real.cos α
  have hP' : Complex.preSchwarzian f z = a * ζ / (1 - ζ * z) := by
    rw [hP]; dsimp only [a]; ring
  have hden : a + z * Complex.preSchwarzian f z = a / (1 - ζ * z) := by
    rw [hP', eq_div_iff hne, add_mul, mul_div_assoc', div_mul_cancel₀ _ hne]
    ring
  have hnorm_eq : ‖a + z * Complex.preSchwarzian f z‖ = ‖Complex.preSchwarzian f z‖ := by
    rw [hden, hP', norm_div, norm_div, norm_mul a ζ, hζ, mul_one]
  have hdiff0 : ‖a + z * Complex.preSchwarzian f z‖ ^ 2 - ‖Complex.preSchwarzian f z‖ ^ 2 = 0 := by
    rw [hnorm_eq, sub_self]
  have hid := norm_sq_denom_sub_norm_sq_eq α z (Complex.preSchwarzian f z)
  change ‖a + z * Complex.preSchwarzian f z‖ ^ 2 - ‖Complex.preSchwarzian f z‖ ^ 2 = _ at hid
  rw [hdiff0] at hid
  have hre1 : (1 + Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re =
      1 + (Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re := by
    simp
  rw [hre1]
  apply mul_right_cancel₀ h4cos.ne'
  have hmul_lhs :
      (1 - Real.cos α + (1 - ‖z‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z‖ ^ 2) *
        (4 * Real.cos α) =
      4 * Real.cos α - 4 * Real.cos α ^ 2 + (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian f z‖ ^ 2 := by
    field_simp [h4cos.ne']
  rw [hmul_lhs]
  linarith

/-- Equality characterization in the quadratic real-part pre-Schwarzian inequality: for
$f \in \mathcal{S}_\alpha$, equality holds at some point of the unit disc if and only if
$f'(z) = \exp(-2 e^{-i\alpha}\cos\alpha \log(1 - \zeta z))$ throughout the unit disc for some
$\zeta$ with `‖ζ‖ = 1` (in which case equality holds at every point of the unit disc). -/
theorem theorem_2_1_ii_strict_unless {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f) :
    (∃ z₀ ∈ Metric.ball (0 : ℂ) 1,
      1 - Real.cos α + (1 - ‖z₀‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z₀‖ ^ 2 =
        (1 + Complex.exp (Complex.I * α) * (z₀ * Complex.preSchwarzian f z₀)).re) ↔
    (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f z = Complex.exp (-(2 * Complex.exp (-(Complex.I * α)) * Real.cos α) *
        Complex.log (1 - ζ * z))) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have h4cos : 0 < 4 * Real.cos α := by positivity
  constructor
  · rintro ⟨z₀, hz₀, heq⟩
    have hre1 : (1 + Complex.exp (Complex.I * α) * (z₀ * Complex.preSchwarzian f z₀)).re =
        1 + (Complex.exp (Complex.I * α) * (z₀ * Complex.preSchwarzian f z₀)).re := by
      simp
    rw [hre1] at heq
    have hmul :
        (1 - Real.cos α + (1 - ‖z₀‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z₀‖ ^ 2) *
          (4 * Real.cos α) =
        (1 + (Complex.exp (Complex.I * α) * (z₀ * Complex.preSchwarzian f z₀)).re) *
          (4 * Real.cos α) := by
      rw [heq]
    have hmul_lhs :
        (1 - Real.cos α + (1 - ‖z₀‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z₀‖ ^ 2) *
          (4 * Real.cos α) =
        4 * Real.cos α - 4 * Real.cos α ^ 2 +
          (1 - ‖z₀‖ ^ 2) * ‖Complex.preSchwarzian f z₀‖ ^ 2 := by
      field_simp [h4cos.ne']
    rw [hmul_lhs] at hmul
    have hid := norm_sq_denom_sub_norm_sq_eq α z₀ (Complex.preSchwarzian f z₀)
    have hsq_eq :
        ‖2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z₀ * Complex.preSchwarzian f z₀‖ ^ 2 =
          ‖Complex.preSchwarzian f z₀‖ ^ 2 := by
      linarith
    have hnorm_eq :
        ‖2 * Complex.exp (-(Complex.I * α)) * Real.cos α + z₀ * Complex.preSchwarzian f z₀‖ =
          ‖Complex.preSchwarzian f z₀‖ := by
      nlinarith [norm_nonneg (Complex.preSchwarzian f z₀),
        norm_nonneg (2 * Complex.exp (-(Complex.I * α)) * Real.cos α +
          z₀ * Complex.preSchwarzian f z₀)]
    have hden0 := robertsonSchurMap_denom_ne_zero hα hf hz₀
    have hphi_norm : ‖robertsonSchurMap α f z₀‖ = 1 := by
      rw [robertsonSchurMap_apply, norm_div, hnorm_eq, div_self]
      rw [← hnorm_eq]
      exact norm_ne_zero_iff.mpr hden0
    obtain ⟨hS_diff, hS_le⟩ := isSchurClass_iff.mp (isSchurClass_robertsonSchurMap hα hf)
    have hmax : IsMaxOn (norm ∘ robertsonSchurMap α f) (Metric.ball 0 1) z₀ := by
      intro w hw
      change ‖robertsonSchurMap α f w‖ ≤ ‖robertsonSchurMap α f z₀‖
      rw [hphi_norm]
      exact hS_le w hw
    have hconst : Set.EqOn (robertsonSchurMap α f) (fun _ ↦ robertsonSchurMap α f z₀)
        (Metric.ball 0 1) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hS_diff hz₀ hmax
    set ζ : ℂ := robertsonSchurMap α f z₀
    refine ⟨ζ, hphi_norm, fun z hz ↦ ?_⟩
    set a : ℂ := 2 * Complex.exp (-(Complex.I * α)) * Real.cos α
    have hd_f' : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
      hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
    have hG_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (fun u ↦ deriv f u * Complex.exp (a * Complex.log (1 - ζ * u))) 0 w := by
      intro w hw
      have hslit := one_sub_mul_mem_slitPlane' hphi_norm hw
      have hne1 : 1 - ζ * w ≠ 0 := Complex.slitPlane_ne_zero hslit
      have hne_df : deriv f w ≠ 0 := hf.isLocallyUnivalent.deriv_ne_zero hw
      have hd1 : HasDerivAt (deriv f) (deriv (deriv f) w) w :=
        (hd_f'.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hlin : HasDerivAt (fun u ↦ 1 - ζ * u) (-ζ) w := by
        simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub ((hasDerivAt_id w).const_mul ζ)
      have hexp : HasDerivAt (fun u ↦ Complex.exp (a * Complex.log (1 - ζ * u)))
          (Complex.exp (a * Complex.log (1 - ζ * w)) * (a * (-ζ / (1 - ζ * w)))) w :=
        ((hlin.clog hslit).const_mul a).cexp
      refine (hd1.fun_mul hexp).congr_deriv ?_
      have hPw : Complex.preSchwarzian f w = a * ζ / (1 - ζ * w) := by
        have h := preSchwarzian_eq_robertsonSchurMap hα hf hw
        rw [hconst hw] at h
        rw [h]
        dsimp only [a]
        ring
      rw [Complex.preSchwarzian_apply] at hPw
      have hdd : deriv (deriv f) w = deriv f w * (a * ζ / (1 - ζ * w)) := by
        rw [← hPw, mul_div_cancel₀ _ hne_df]
      rw [hdd]
      field_simp [hne1]
      ring
    have hG_diff : DifferentiableOn ℂ
        (fun u ↦ deriv f u * Complex.exp (a * Complex.log (1 - ζ * u))) (Metric.ball 0 1) :=
      fun w hw ↦ (hG_deriv w hw).differentiableAt.differentiableWithinAt
    have hG_const := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      hG_diff (fun w hw ↦ (hG_deriv w hw).deriv) hz (mem_ball_self one_pos)
    simp only [hf.isNormalizedAnalytic.deriv_zero, mul_zero, sub_zero, Complex.log_one,
      Complex.exp_zero, mul_one] at hG_const
    have heq_mul : deriv f z * Complex.exp (a * Complex.log (1 - ζ * z)) = 1 := hG_const
    rw [show -a * Complex.log (1 - ζ * z) = -(a * Complex.log (1 - ζ * z)) by ring,
      Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_left heq_mul
  · rintro ⟨ζ, hζ, hd⟩
    exact ⟨0, mem_ball_self one_pos,
      theorem_2_1_ii_eq_of_deriv_eq hα hζ hd 0 (mem_ball_self one_pos)⟩

/-- Sharp repaired hyperbolic pre-Schwarzian characterization of the Robertson class, restoring the
rotation factor $e^{-i\alpha}$ on the conjugated term. -/
theorem theorem_2_1_i_iff_iii_repaired {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ}
    (hA : Complex.IsNormalizedAnalytic f) (hU : Complex.IsLocallyUnivalent f) :
    IsRobertson α f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
            2 * Complex.exp (-(Complex.I * α)) * Real.cos α * starRingEnd ℂ z‖ ≤
          2 * Real.cos α := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have h4cos : 0 < 4 * Real.cos α := by positivity
  rw [theorem_2_1_i_iff_ii hα hA hU]
  refine forall₂_congr fun z hz ↦ ?_
  have hnorm_z : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hre1 : (1 + Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re =
      1 + (Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re := by
    simp
  rw [hre1]
  have hstep1 :
      1 - Real.cos α + (1 - ‖z‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
        1 + (Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re ↔
      (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian f z‖ ^ 2 -
        4 * Real.cos α * (Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re -
        4 * Real.cos α ^ 2 ≤ 0 := by
    rw [← mul_le_mul_iff_right₀ h4cos]
    have hmul_lhs :
        4 * Real.cos α *
          (1 - Real.cos α + (1 - ‖z‖ ^ 2) / (4 * Real.cos α) * ‖Complex.preSchwarzian f z‖ ^ 2) =
        4 * Real.cos α - 4 * Real.cos α ^ 2 +
          (1 - ‖z‖ ^ 2) * ‖Complex.preSchwarzian f z‖ ^ 2 := by
      field_simp [h4cos.ne']
    rw [hmul_lhs]
    constructor <;> intro h <;> linarith
  rw [hstep1]
  have hid := norm_sq_hyperbolic_sub_sq_eq α z (Complex.preSchwarzian f z)
  set N : ℝ :=
    ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
        2 * Complex.exp (-(Complex.I * α)) * Real.cos α * starRingEnd ℂ z‖
  change N ^ 2 - (2 * Real.cos α) ^ 2 = _ at hid
  constructor
  · intro hle
    have hsq : N ^ 2 ≤ (2 * Real.cos α) ^ 2 := by nlinarith
    nlinarith [norm_nonneg (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
      2 * Complex.exp (-(Complex.I * α)) * Real.cos α * starRingEnd ℂ z)]
  · intro hle
    have hN : 0 ≤ N := norm_nonneg _
    have hsq : N ^ 2 - (2 * Real.cos α) ^ 2 ≤ 0 := by nlinarith
    nlinarith

/-- Disproof of the literal unrotated hyperbolic pre-Schwarzian inequality for every nonzero
$\alpha \in (-\pi/2, \pi/2)$, witnessed by `robertsonExtremal α 1` at `z = 1 / 2`. -/
theorem theorem_2_1_iii_literal_false {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (hα0 : α ≠ 0) :
    ∃ f : ℂ → ℂ, IsRobertson α f ∧ ∃ z ∈ Metric.ball (0 : ℂ) 1,
      2 * Real.cos α <
        ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z -
          (2 * Real.cos α : ℂ) * starRingEnd ℂ z‖ := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hsin_ne : Real.sin α ≠ 0 := by
    rcases lt_or_gt_of_ne hα0 with hneg | hpos
    · have h1 : 0 < -α := neg_pos.mpr hneg
      have h2 : -α < Real.pi := by linarith [hα.1, Real.pi_pos]
      have hsin_pos : 0 < Real.sin (-α) := Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [Real.sin_neg] at hsin_pos
      linarith
    · have h2 : α < Real.pi := by linarith [hα.2, Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos h2).ne'
  have hcos_lt : Real.cos α < 1 := by
    have hcs := Real.cos_sq_add_sin_sq α
    have hsin_sq : 0 < Real.sin α ^ 2 := sq_pos_of_ne_zero hsin_ne
    nlinarith
  refine ⟨robertsonExtremal α 1, isRobertson_robertsonExtremal hα norm_one, (1 / 2 : ℂ), ?_, ?_⟩
  · rw [mem_ball_zero_iff]
    norm_num
  · have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; norm_num
    rw [preSchwarzian_robertsonExtremal norm_one hz]
    have hnorm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hconj_half : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
    rw [hnorm_half, hconj_half]
    have hval :
        ((1 - (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) *
            (2 * 1 * Complex.exp (-(Complex.I * α)) * Real.cos α / (1 - 1 * (1 / 2))) -
          (2 * Real.cos α : ℂ) * (1 / 2) =
        (Real.cos α : ℂ) * (3 * Complex.exp (-(Complex.I * α)) - 1) := by
      push_cast
      ring
    rw [hval, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcos.le]
    have h3norm_sq : ‖3 * Complex.exp (-(Complex.I * α)) - 1‖ ^ 2 = 10 - 6 * Real.cos α := by
      have hcs := Real.cos_sq_add_sin_sq α
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
        exp_neg_I_mul_re, exp_neg_I_mul_im]
      linear_combination 9 * hcs
    have h2_lt : (2 : ℝ) < ‖3 * Complex.exp (-(Complex.I * α)) - 1‖ := by
      nlinarith [norm_nonneg (3 * Complex.exp (-(Complex.I * α)) - 1)]
    nlinarith

/-! ### Corollaries for $\alpha \in (-\pi/2, 0]$ and $\mathcal{S}_0 = \mathcal{C}$ -/

/-- For every $\alpha \in (-\pi/2, 0)$, the literal right-hand side constant
$1 - (2 e^{-i\alpha}\cos\alpha)/2$ has nonzero imaginary part $\sin\alpha\cos\alpha$. -/
theorem corollary_2_1_literal_rhs_nonreal {α : ℝ} (hα : α ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    (1 - 2 * Complex.exp (-(Complex.I * α)) * Real.cos α / 2).im = Real.sin α * Real.cos α ∧
    (1 - 2 * Complex.exp (-(Complex.I * α)) * Real.cos α / 2).im ≠ 0 := by
  have him :
      (1 - 2 * Complex.exp (-(Complex.I * α)) * Real.cos α / 2).im = Real.sin α * Real.cos α := by
    have heq : 1 - 2 * Complex.exp (-(Complex.I * α)) * Real.cos α / 2 =
        1 - Complex.exp (-(Complex.I * α)) * Real.cos α := by ring
    rw [heq]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      exp_neg_I_mul_re, exp_neg_I_mul_im]
    ring
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨hα.1, hα.2.trans (by positivity)⟩
  have hsin : Real.sin α < 0 := by
    have h1 : 0 < -α := neg_pos.mpr hα.2
    have h2 : -α < Real.pi := by linarith [hα.1, Real.pi_pos]
    have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [Real.sin_neg] at hs
    linarith
  exact ⟨him, by rw [him]; exact mul_ne_zero hsin.ne hcos.ne'⟩

/-- For every $\alpha \in (-\pi/2, 0)$, the unrotated quantity $\mathrm{Re}(1 + z P_f(z))$ can take
strictly negative values for functions in `IsRobertson α` (witnessed by `robertsonExtremal α 1`).
-/
theorem corollary_2_1_unrotated_re_false {α : ℝ} (hα : α ∈ Set.Ioo (-(Real.pi / 2)) 0) :
    ∃ f : ℂ → ℂ, IsRobertson α f ∧ ∃ z ∈ Metric.ball (0 : ℂ) 1,
      (1 + z * Complex.preSchwarzian f z).re < 0 := by
  have hα' : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hα.1, hα.2.trans (by positivity)⟩
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα'
  have hsin : Real.sin α < 0 := by
    have h1 : 0 < -α := neg_pos.mpr hα.2
    have h2 : -α < Real.pi := by linarith [hα.1, Real.pi_pos]
    have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
    rw [Real.sin_neg] at hs
    linarith
  have hsc : Real.sin α * Real.cos α < 0 := mul_neg_of_neg_of_pos hsin hcos
  set t : ℝ := 1 / (-(Real.sin α * Real.cos α))
  set w : ℂ := ⟨-1 / 4, t⟩
  have h1pw_ne : 1 + w ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [w, Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    norm_num at hre
  set z : ℂ := w / (1 + w)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    dsimp only [z]
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h1pw_ne)]
    have hsq : ‖w‖ ^ 2 < ‖1 + w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [w, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      norm_num
    nlinarith [norm_nonneg w, norm_nonneg (1 + w)]
  refine ⟨robertsonExtremal α 1, isRobertson_robertsonExtremal hα' norm_one, z, hz, ?_⟩
  rw [preSchwarzian_robertsonExtremal norm_one hz]
  have h1mz : 1 - z = 1 / (1 + w) := by
    dsimp only [z]
    field_simp [h1pw_ne]
    ring
  have hzdiv : z / (1 - z) = w := by
    rw [h1mz]
    dsimp only [z]
    field_simp [h1pw_ne]
  have hexpr :
      1 + z * (2 * 1 * Complex.exp (-(Complex.I * α)) * Real.cos α / (1 - 1 * z)) =
        1 + 2 * Complex.exp (-(Complex.I * α)) * Real.cos α * w := by
    rw [mul_one, one_mul, show z * (2 * Complex.exp (-(Complex.I * α)) * Real.cos α / (1 - z)) =
      2 * Complex.exp (-(Complex.I * α)) * Real.cos α * (z / (1 - z)) by ring, hzdiv]
  rw [hexpr]
  have ht_mul : Real.sin α * Real.cos α * t = -1 := by
    dsimp only [t]
    rw [mul_one_div, div_neg, div_self hsc.ne]
  have hre : (1 + 2 * Complex.exp (-(Complex.I * α)) * Real.cos α * w).re =
      1 - (1 / 2) * Real.cos α ^ 2 + 2 * (Real.sin α * Real.cos α * t) := by
    simp only [w, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      exp_neg_I_mul_re, exp_neg_I_mul_im]
    ring
  rw [hre, ht_mul]
  nlinarith [sq_nonneg (Real.cos α)]

/-- Characterization of the convex analytic class via the quadratic real-part pre-Schwarzian
inequality on the unit disc. -/
theorem eq_2_3_iff {f : ℂ → ℂ} (hA : Complex.IsNormalizedAnalytic f)
    (hU : Complex.IsLocallyUnivalent f) :
    Complex.IsConvexAnalytic f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) / 4 * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
          (1 + z * Complex.preSchwarzian f z).re := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by positivity⟩
  rw [← isRobertson_zero_iff_isConvexAnalytic, theorem_2_1_i_iff_ii h0 hA hU]
  simp only [Real.cos_zero, sub_self, mul_one, zero_add, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul]

/-- Specialization of the quadratic real-part pre-Schwarzian inequality to $\alpha = 0$. -/
theorem corollary_2_1_at_zero {f : ℂ → ℂ} (hf : IsRobertson 0 f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) / 4 * ‖Complex.preSchwarzian f z‖ ^ 2 ≤
      (1 + z * Complex.preSchwarzian f z).re :=
  (eq_2_3_iff hf.isNormalizedAnalytic hf.isLocallyUnivalent).mp
    (isRobertson_zero_iff_isConvexAnalytic.mp hf) z hz

/-- Weakened $\alpha = 0$ quadratic real-part inequality with `‖z * Complex.preSchwarzian f z‖ ^ 2`
on the left-hand side. -/
theorem corollary_2_1_at_zero_mul {f : ℂ → ℂ} (hf : IsRobertson 0 f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) / 4 * ‖z * Complex.preSchwarzian f z‖ ^ 2 ≤
      (1 + z * Complex.preSchwarzian f z).re := by
  have hbase := corollary_2_1_at_zero hf hz
  have hnorm_z : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz : 0 ≤ (1 - ‖z‖ ^ 2) / 4 := by nlinarith [norm_nonneg z]
  have hmul_le : ‖z * Complex.preSchwarzian f z‖ ^ 2 ≤ ‖Complex.preSchwarzian f z‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg z])
  exact (mul_le_mul_of_nonneg_left hmul_le h1mz).trans hbase

/-- True rotated weakening of the quadratic real-part pre-Schwarzian inequality replacing
`‖Complex.preSchwarzian f z‖ ^ 2` by `‖z * Complex.preSchwarzian f z‖ ^ 2`. -/
theorem corollary_2_1_rotated {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - Real.cos α + (1 - ‖z‖ ^ 2) / (4 * Real.cos α) * ‖z * Complex.preSchwarzian f z‖ ^ 2 ≤
      (1 + Complex.exp (Complex.I * α) * (z * Complex.preSchwarzian f z)).re := by
  have hbase :=
    (theorem_2_1_i_iff_ii hα hf.isNormalizedAnalytic hf.isLocallyUnivalent).mp hf z hz
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hnorm_z : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hcoeff : 0 ≤ (1 - ‖z‖ ^ 2) / (4 * Real.cos α) := by
    have h1mz : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    positivity
  have hmul_le : ‖z * Complex.preSchwarzian f z‖ ^ 2 ≤ ‖Complex.preSchwarzian f z‖ ^ 2 := by
    rw [norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg z])
  linarith [mul_le_mul_of_nonneg_left hmul_le hcoeff]

/-- Hyperbolic pre-Schwarzian characterization of the convex analytic class on the unit disc. -/
theorem eq_2_4_iff {f : ℂ → ℂ} (hA : Complex.IsNormalizedAnalytic f)
    (hU : Complex.IsLocallyUnivalent f) :
    Complex.IsConvexAnalytic f ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z - 2 * starRingEnd ℂ z‖ ≤ 2 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by positivity⟩
  rw [← isRobertson_zero_iff_isConvexAnalytic, theorem_2_1_i_iff_iii_repaired h0 hA hU]
  simp only [Real.cos_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one,
    Complex.ofReal_one]

/-- Specialization of the hyperbolic pre-Schwarzian inequality to $\alpha = 0$. -/
theorem corollary_2_2 {f : ℂ → ℂ} (hf : IsRobertson 0 f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.preSchwarzian f z - 2 * starRingEnd ℂ z‖ ≤ 2 :=
  (eq_2_4_iff hf.isNormalizedAnalytic hf.isLocallyUnivalent).mp
    (isRobertson_zero_iff_isConvexAnalytic.mp hf) z hz

end Papers.arxiv_2511_16702
