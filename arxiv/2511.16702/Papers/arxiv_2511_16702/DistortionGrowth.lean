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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_16702.Defs
public import Papers.arxiv_2511_16702.Extremals

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Distortion and Growth Bounds for the Robertson Class

Formalizes the analysis of Theorem 2.2 (`Th-4.2`) for the Robertson class $\mathcal{S}_\alpha$
under standard Lean axioms:

- `Papers.arxiv_2511_16702.theorem_2_2_literal_false`,
  `Papers.arxiv_2511_16702.not_theorem_2_2_literal`: disproof of all four literal bounds of
  Theorem 2.2 when $f''(0) = 0$ is omitted, witnessed by $f(z) = z / (1 - z) \in \mathcal{S}_0$.
- `Papers.arxiv_2511_16702.theorem_2_2_lower_distortion_false_with_deriv2_zero`,
  `Papers.arxiv_2511_16702.not_theorem_2_2_lower_distortion_with_deriv2_zero`: disproof of the
  claimed lower distortion bound $(1 + |z|^2)^{-\cos\alpha} \le |f'(z)|$ for $\alpha \neq 0$ even
  when $f''(0) = 0$, witnessed by `robertsonOddExtremal (π / 3) (-I)`.
- `Papers.arxiv_2511_16702.theorem_2_2_radial_re_bounds`,
  `Papers.arxiv_2511_16702.theorem_2_2_repaired_distortion_with_deriv2_zero`,
  `Papers.arxiv_2511_16702.theorem_2_2_upper_growth_with_deriv2_zero`: pointwise sharp radial
  pre-Schwarzian bounds and valid repaired two-sided distortion and upper growth bounds for all
  $\alpha \in (-\pi/2, \pi/2)$ under $f''(0) = 0$ (sharp at $\alpha = 0$).
- `Papers.arxiv_2511_16702.theorem_2_2_at_zero_distortion`,
  `Papers.arxiv_2511_16702.theorem_2_2_at_zero_growth`,
  `Papers.arxiv_2511_16702.theorem_2_2_at_zero_sharp`: complete sharp distortion and growth
  bounds at $\alpha = 0$ with $f''(0) = 0$, with equality witnessed by `robertsonOddExtremal 0 1`
  and `robertsonOddExtremal 0 (-1)`.
-/

public section

namespace Papers.arxiv_2511_16702

open Complex PaperLib Filter Metric Set Topology
open scoped Real

/-! ### Private calculus and elementary real helpers -/

private lemma hasDerivAt_ofReal_mul (u : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t :=
  (((hasDerivAt_id t).ofReal_comp).mul_const u).congr_deriv (one_mul u)

private lemma radial_unit_ray {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    ‖z / (‖z‖ : ℂ)‖ = 1 ∧ (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z ∧
      ∀ t ∈ Icc (0 : ℝ) ‖z‖, (t : ℂ) * (z / (‖z‖ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hu : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
  refine ⟨hu, by field_simp [ofReal_ne_zero.mpr hr_pos.ne'], fun t ht ↦ ?_⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu, mul_one]
  exact ht.2.trans_lt (mem_ball_zero_iff.mp hz)

private lemma hasDerivAt_log_norm_deriv {f : ℂ → ℂ} {u : ℂ} {ρ : ℝ}
    (hf : Complex.IsLocallyUnivalent f) (hρu : (ρ : ℂ) * u ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log ‖deriv f ((t : ℂ) * u)‖)
      ((u * Complex.preSchwarzian f ((ρ : ℂ) * u)).re) ρ := by
  have han : AnalyticAt ℂ f ((ρ : ℂ) * u) :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds hρu)
  have hd_ne : deriv f ((ρ : ℂ) * u) ≠ 0 := hf.deriv_ne_zero hρu
  have hdf : HasDerivAt (deriv f ∘ fun t : ℝ ↦ (t : ℂ) * u)
      (u • deriv (deriv f) ((ρ : ℂ) * u)) ρ :=
    (han.deriv.differentiableAt.hasDerivAt).scomp ρ (hasDerivAt_ofReal_mul u ρ)
  have hlog_sq : HasDerivAt (fun t : ℝ ↦ Real.log (‖deriv f ((t : ℂ) * u)‖ ^ 2))
      (2 * inner ℝ (deriv f ((ρ : ℂ) * u)) (u • deriv (deriv f) ((ρ : ℂ) * u)) /
        ‖deriv f ((ρ : ℂ) * u)‖ ^ 2) ρ :=
    hdf.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd_ne))
  have hev : (fun t : ℝ ↦ Real.log ‖deriv f ((t : ℂ) * u)‖) =ᶠ[𝓝 ρ]
      (fun t : ℝ ↦ Real.log (‖deriv f ((t : ℂ) * u)‖ ^ 2) / 2) := by
    filter_upwards with t
    rw [Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  refine ((hlog_sq.div_const 2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [smul_eq_mul, Complex.inner, ← Complex.normSq_eq_norm_sq, Complex.preSchwarzian_apply]
  have hdiv : u * (deriv (deriv f) ((ρ : ℂ) * u) / deriv f ((ρ : ℂ) * u)) =
      (starRingEnd ℂ (deriv f ((ρ : ℂ) * u)) * (u * deriv (deriv f) ((ρ : ℂ) * u))) /
        (Complex.normSq (deriv f ((ρ : ℂ) * u)) : ℂ) := by
    rw [_root_.div_eq_mul_inv, Complex.inv_def, ofReal_inv]; ring
  rw [hdiv, div_ofReal_re]
  have hns : Complex.normSq (deriv f ((ρ : ℂ) * u)) ≠ 0 := (Complex.normSq_pos.mpr hd_ne).ne'
  field_simp [hns]

private lemma continuous_one_div_one_add_sq : Continuous (fun t : ℝ ↦ (1 : ℝ) / (1 + t ^ 2)) :=
  continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t ↦ by dsimp; positivity)

private lemma integral_one_div_one_add_sq (r : ℝ) :
    (∫ t in (0 : ℝ)..r, (1 : ℝ) / (1 + t ^ 2)) = Real.arctan r := by
  simpa [Real.arctan_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ Real.hasDerivAt_arctan t) (continuous_one_div_one_add_sq.intervalIntegrable 0 r)

private lemma sub_cube_div_three_le_arctan {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 3 ≤ Real.arctan u := by
  rw [← integral_one_div_one_add_sq u]
  have hint_poly : (∫ t in (0 : ℝ)..u, (1 - t ^ 2)) = u - u ^ 3 / 3 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t - t ^ 3 / 3) (f' := fun t : ℝ ↦ 1 - t ^ 2) (a := (0 : ℝ)) (b := u)
      (fun t _ ↦ ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).congr_deriv (by ring))
      ((continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 u)
    simpa using h
  rw [← hint_poly]
  refine intervalIntegral.integral_mono_on hu
    ((continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 u)
    (continuous_one_div_one_add_sq.intervalIntegrable 0 u) fun t _ ↦ ?_
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  nlinarith [sq_nonneg (t ^ 2)]

private lemma arctan_sub_le_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.arctan b - Real.arctan a ≤ (b - a) / (1 + a ^ 2) := by
  have hint : ∀ x y : ℝ, Real.arctan y - Real.arctan x = ∫ t in x..y, (1 : ℝ) / (1 + t ^ 2) :=
    fun x y ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Real.hasDerivAt_arctan t)
      (continuous_one_div_one_add_sq.intervalIntegrable x y)).symm
  have hconst : ∀ x y : ℝ, (y - x) / (1 + a ^ 2) = ∫ _ in x..y, (1 : ℝ) / (1 + a ^ 2) :=
    fun x y ↦ by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rcases le_total a b with hab | hba
  · rw [hint a b, hconst a b]
    exact intervalIntegral.integral_mono_on hab
      (continuous_one_div_one_add_sq.intervalIntegrable a b) intervalIntegrable_const fun t ht ↦
        one_div_le_one_div_of_le (by positivity) (by nlinarith [ht.1, ha])
  · have hle : (a - b) / (1 + a ^ 2) ≤ Real.arctan a - Real.arctan b := by
      rw [hint b a, hconst b a]
      exact intervalIntegral.integral_mono_on hba intervalIntegrable_const
        (continuous_one_div_one_add_sq.intervalIntegrable b a) fun t ht ↦
          one_div_le_one_div_of_le (by positivity) (by nlinarith [ht.1, ht.2, hb])
    have hneg : (b - a) / (1 + a ^ 2) = -((a - b) / (1 + a ^ 2)) := by ring
    linarith

/-! ### Part 1: Literal disproof of Theorem 2.2 without $f''(0) = 0$ -/

/-- The classical convex map $f(z) = z / (1 - z) \in \mathcal{S}_0$ violates all four unconditioned
distortion and growth bounds (when $f''(0) = 0$ is omitted): upper distortion and upper growth
fail at $z = 1/2$, while lower distortion and lower growth fail at $z = -1/2$. -/
theorem theorem_2_2_literal_false :
    let f : ℂ → ℂ := fun z ↦ z / (1 - z)
    IsRobertson 0 f ∧
      (1 / (1 - ‖(1 / 2 : ℂ)‖ ^ 2) ^ Real.cos 0 < ‖deriv f (1 / 2)‖) ∧
      (‖deriv f (-1 / 2)‖ < 1 / (1 + ‖(-1 / 2 : ℂ)‖ ^ 2) ^ Real.cos 0) ∧
      ((∫ t in (0 : ℝ)..‖(1 / 2 : ℂ)‖, 1 / (1 - t ^ 2) ^ Real.cos 0) < ‖f (1 / 2)‖) ∧
      (‖f (-1 / 2)‖ < ∫ t in (0 : ℝ)..‖(-1 / 2 : ℂ)‖, 1 / (1 + t ^ 2) ^ Real.cos 0) := by
  intro f
  have hRob : IsRobertson 0 f := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    refine (isRobertson_robertsonExtremal h0 norm_one).congr fun z hz ↦ ?_
    have hne : 1 - z ≠ 0 := by
      intro h0z
      have : z = 1 := (sub_eq_zero.mp h0z).symm
      rw [this, mem_ball_zero_iff, norm_one] at hz; exact lt_irrefl 1 hz
    simp only [robertsonExtremal_apply, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero,
      neg_one_mul, one_mul, div_one, Complex.exp_neg, Complex.exp_log hne, f]
    field_simp [hne]; ring
  have hderiv_f : ∀ z : ℂ, 1 - z ≠ 0 → deriv f z = 1 / (1 - z) ^ 2 := fun z hne ↦ by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)
    exact (((hasDerivAt_id z).fun_div h1 hne).congr_deriv (by
      dsimp [id]; field_simp [hne]; ring)).deriv
  have hn_half : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hn_nhalf : ‖(-1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  refine ⟨hRob, ?_, ?_, ?_, ?_⟩
  · rw [hderiv_f (1 / 2) (by norm_num), hn_half, Real.cos_zero, Real.rpow_one]; norm_num
  · rw [hderiv_f (-1 / 2) (by norm_num), hn_nhalf, Real.cos_zero, Real.rpow_one]; norm_num
  · have hf_val : ‖f (1 / 2)‖ = 1 := by
      rw [show f (1 / 2) = 1 by dsimp [f]; norm_num, norm_one]
    rw [hf_val, hn_half]; simp only [Real.cos_zero, Real.rpow_one]
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / (1 - t ^ 2)) (uIcc 0 (1 / 2)) := by
      rw [uIcc_of_le (by norm_num)]
      exact continuousOn_const.div (continuousOn_const.sub (continuousOn_pow 2))
        (fun t ht ↦ by dsimp; nlinarith [ht.1, ht.2])
    have hle : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), 1 / (1 - t ^ 2)) ≤ 2 / 3 := by
      rw [show (2 / 3 : ℝ) = ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (4 / 3 : ℝ) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      refine intervalIntegral.integral_mono_on (by norm_num) hcont.intervalIntegrable
        intervalIntegrable_const fun t ht ↦ ?_
      rw [div_le_div_iff₀ (by nlinarith [ht.1, ht.2]) (by norm_num)]; nlinarith [ht.1, ht.2]
    linarith
  · have hf_val : ‖f (-1 / 2)‖ = 1 / 3 := by
      rw [show f (-1 / 2) = (-1 / 3 : ℂ) by dsimp [f]; norm_num]; norm_num
    rw [hf_val, hn_nhalf]; simp only [Real.cos_zero, Real.rpow_one]
    have hle : (2 / 5 : ℝ) ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), 1 / (1 + t ^ 2) := by
      rw [show (2 / 5 : ℝ) = ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (4 / 5 : ℝ) by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num]
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        (continuous_one_div_one_add_sq.intervalIntegrable 0 (1 / 2)) fun t ht ↦ ?_
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [ht.1, ht.2]
    linarith

/-- Negation of all four universally quantified distortion and growth bounds when $f''(0) = 0$ is
not assumed. -/
theorem not_theorem_2_2_literal :
    (¬ ∀ α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ f : ℂ → ℂ, IsRobertson α f →
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖deriv f z‖ ≤ 1 / (1 - ‖z‖ ^ 2) ^ Real.cos α) ∧
    (¬ ∀ α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ f : ℂ → ℂ, IsRobertson α f →
        ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 / (1 + ‖z‖ ^ 2) ^ Real.cos α ≤ ‖deriv f z‖) ∧
    (¬ ∀ α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ f : ℂ → ℂ, IsRobertson α f →
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖f z‖ ≤ ∫ t in (0 : ℝ)..‖z‖, 1 / (1 - t ^ 2) ^ Real.cos α) ∧
    (¬ ∀ α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ f : ℂ → ℂ, IsRobertson α f →
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          (∫ t in (0 : ℝ)..‖z‖, 1 / (1 + t ^ 2) ^ Real.cos α) ≤ ‖f z‖) := by
  obtain ⟨hRob, h1, h2, h3, h4⟩ := theorem_2_2_literal_false
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hz1 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hz2 : (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  exact ⟨fun H ↦ not_lt_of_ge (H 0 h0_mem _ hRob _ hz1) h1,
    fun H ↦ not_lt_of_ge (H 0 h0_mem _ hRob _ hz2) h2,
    fun H ↦ not_lt_of_ge (H 0 h0_mem _ hRob _ hz1) h3,
    fun H ↦ not_lt_of_ge (H 0 h0_mem _ hRob _ hz2) h4⟩

/-! ### Part 2: Disproof of the Theorem 2.2 lower distortion bound even with $f''(0) = 0$ -/

/-- Even with $f''(0) = 0$, the claimed lower distortion bound
$(1 + |z|^2)^{-\cos\alpha} \le |f'(z)|$ fails for $\alpha \neq 0$: at $\alpha = \pi/3$,
`g := robertsonOddExtremal (π / 3) (-I)` satisfies `IsRobertson (π / 3) g` and `g''(0) = 0`, yet
`|g'(19/20)| < 1 / (1 + (19/20)^2)^{\cos(\pi/3)}`. -/
theorem theorem_2_2_lower_distortion_false_with_deriv2_zero :
    ∃ α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ∃ f : ℂ → ℂ, IsRobertson α f ∧ deriv (deriv f) 0 = 0 ∧
        ∃ z ∈ Metric.ball (0 : ℂ) 1,
          ‖deriv f z‖ < 1 / (1 + ‖z‖ ^ 2) ^ Real.cos α := by
  let α : ℝ := Real.pi / 3
  have hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [α]; linarith [Real.pi_pos], by dsimp [α]; linarith [Real.pi_pos]⟩
  have hζ : ‖(-Complex.I : ℂ)‖ ≤ 1 := by simp
  let g : ℂ → ℂ := robertsonOddExtremal α (-Complex.I)
  let z : ℂ := (19 / 20 : ℂ)
  have hz : z ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; dsimp [z]; norm_num
  refine ⟨α, hα, g, isRobertson_robertsonOddExtremal hα hζ,
    deriv_deriv_robertsonOddExtremal_zero hζ, z, hz, ?_⟩
  let u : ℝ := (19 / 20 : ℝ) ^ 2
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hznorm : ‖z‖ ^ 2 = u := by dsimp [z, u]; norm_num
  have hcos : Real.cos α = 1 / 2 := Real.cos_pi_div_three
  have hsin : Real.sin α = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  set w : ℂ := 1 + (u : ℂ) * Complex.I
  have hw_eq : 1 - (-Complex.I) * z ^ 2 = w := by dsimp [w, z, u]; push_cast; ring
  have hw_re : w.re = 1 := by simp [w]
  have hw_im : w.im = u := by simp [w]
  have hw_norm_sq : ‖w‖ ^ 2 = 1 + u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hw_re, hw_im]; ring
  have hlog_re : (Complex.log w).re = (1 / 2 : ℝ) * Real.log (1 + u ^ 2) := by
    rw [Complex.log_re]
    have h1 : Real.log (1 + u ^ 2) = 2 * Real.log ‖w‖ := by
      rw [← hw_norm_sq, Real.log_pow]; norm_num
    rw [h1]; ring
  have hlog_im : (Complex.log w).im = Real.arctan u := by
    rw [Complex.log_im]
    have hw_ne : w ≠ 0 := by intro h0; rw [h0] at hw_re; simp at hw_re
    have hcos_pos : 0 < Real.cos w.arg := by
      rw [Complex.cos_arg hw_ne]
      exact div_pos (by linarith [hw_re]) (norm_pos_iff.mpr hw_ne)
    have harg_lt : -(Real.pi / 2) < w.arg ∧ w.arg < Real.pi / 2 := by
      have hmem := Complex.neg_pi_lt_arg w
      have hmem2 := Complex.arg_le_pi w
      constructor <;> by_contra hle <;> push Not at hle
      · have : Real.cos w.arg ≤ 0 := by
          rw [← Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
        linarith
      · exact not_lt_of_ge
          (Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hmem2, Real.pi_pos])) hcos_pos
    rw [← show Real.tan w.arg = u by rw [Complex.tan_arg, hw_im, hw_re, div_one],
      Real.arctan_tan harg_lt.1 harg_lt.2]
  have hexp_eq : Complex.exp (-(Complex.I * (α : ℂ))) =
      Complex.cos ((-α : ℝ) : ℂ) + Complex.sin ((-α : ℝ) : ℂ) * Complex.I := by
    rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
  have hexp_re : (Complex.exp (-(Complex.I * (α : ℂ)))).re = 1 / 2 := by
    rw [hexp_eq]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, hcos]
  have hexp_im : (Complex.exp (-(Complex.I * (α : ℂ)))).im = -(Real.sqrt 3 / 2) := by
    rw [hexp_eq]; simp [Complex.sin_ofReal_re, Complex.cos_ofReal_im, hsin]
  have hnorm_dg : ‖deriv g z‖ =
      Real.exp (-(1 / 8 : ℝ) * Real.log (1 + u ^ 2) - (Real.sqrt 3 / 4 : ℝ) * Real.arctan u) := by
    rw [(hasDerivAt_robertsonOddExtremal hζ hz).deriv, hw_eq, Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, hexp_re, hexp_im, hcos, hlog_re, hlog_im]
    ring
  have hrhs_eq : (1 : ℝ) / (1 + ‖z‖ ^ 2) ^ Real.cos α =
      Real.exp (-(1 / 2 : ℝ) * Real.log (1 + u)) := by
    have h1pu_pos : 0 < 1 + u := by linarith
    rw [hznorm, hcos, one_div, ← Real.rpow_neg h1pu_pos.le, Real.rpow_def_of_pos h1pu_pos]
    congr 1; ring
  rw [hnorm_dg, hrhs_eq, Real.exp_lt_exp]
  have hlog_lhs : (1 / 2 : ℝ) * Real.log (1 + u) - (1 / 8 : ℝ) * Real.log (1 + u ^ 2) <
      21 / 80 := by
    rw [show (1 / 2 : ℝ) * Real.log (1 + u) - (1 / 8 : ℝ) * Real.log (1 + u ^ 2) =
        (1 / 8 : ℝ) * Real.log ((1 + u) ^ 4 / (1 + u ^ 2)) by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring]
    have hlt1 : Real.log ((1 + u) ^ 4 / (1 + u ^ 2)) < Real.log ((2 : ℝ) ^ (3 : ℕ)) :=
      Real.log_lt_log (by positivity) (by dsimp [u]; norm_num)
    rw [Real.log_pow] at hlt1; push_cast at hlt1; linarith [Real.log_two_lt_d9]
  have harctan_gt : (65 / 100 : ℝ) < Real.arctan u :=
    lt_of_lt_of_le (by dsimp [u]; norm_num) (sub_cube_div_three_le_arctan hu_pos.le)
  have hsqrt3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  nlinarith [Real.sqrt_nonneg 3]

/-- Negation of the universally quantified lower distortion bound
$(1 + |z|^2)^{-\cos\alpha} \le |f'(z)|$ even under the additional hypothesis $f''(0) = 0$. -/
theorem not_theorem_2_2_lower_distortion_with_deriv2_zero :
    ¬ ∀ α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ f : ℂ → ℂ,
      IsRobertson α f → deriv (deriv f) 0 = 0 →
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          1 / (1 + ‖z‖ ^ 2) ^ Real.cos α ≤ ‖deriv f z‖ := by
  intro H
  obtain ⟨α, hα, f, hf, hf2, z, hz, hlt⟩ := theorem_2_2_lower_distortion_false_with_deriv2_zero
  exact not_lt_of_ge (H α hα f hf hf2 z hz) hlt

/-! ### Part 3: Pointwise sharp radial bounds and repaired distortion/growth with $f''(0) = 0$ -/

private lemma norm_robertsonSchurMap_le_norm_of_deriv2_zero {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    (hf2 : deriv (deriv f) 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖robertsonSchurMap α f z‖ ≤ ‖z‖ := by
  have hS := isSchurClass_iff.mp (isSchurClass_robertsonSchurMap hα hf)
  have h0 : robertsonSchurMap α f 0 = 0 := by
    rw [robertsonSchurMap_zero hf.isNormalizedAnalytic, hf2, zero_div]
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [h0]
  have h0_lt : ‖robertsonSchurMap α f 0‖ < 1 := by rw [h0, norm_zero]; exact one_pos
  have hSchw : Complex.IsSchwarzMap (robertsonSchurMap α f) :=
    Complex.isSchwarzMap_iff.mpr ⟨hS.1, fun w hw ↦
      mem_ball_zero_iff.mpr (norm_robertsonSchurMap_lt_one_of_zero hα hf h0_lt hw), h0⟩
  have hd := hSchw.norm_dslope_le_one hz
  rwa [dslope_of_ne _ hz0, slope_def_field, sub_zero, h0, sub_zero, norm_div,
    div_le_one (norm_pos_iff.mpr hz0)] at hd

private lemma norm_div_one_sub_sub_disk {w : ℂ} {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hw : ‖w‖ ≤ R) :
    ‖w / (1 - w) - ((R ^ 2 / (1 - R ^ 2) : ℝ) : ℂ)‖ ≤ R / (1 - R ^ 2) := by
  have h1mR2_pos : 0 < 1 - R ^ 2 := by nlinarith
  have hw1 : ‖w‖ < 1 := hw.trans_lt hR1
  have h1mw_ne : 1 - w ≠ 0 := by
    intro h0; have : w = 1 := (sub_eq_zero.mp h0).symm
    rw [this, norm_one] at hw1; exact lt_irrefl 1 hw1
  have hdiff : w / (1 - w) - ((R ^ 2 / (1 - R ^ 2) : ℝ) : ℂ) =
      (w - (R ^ 2 : ℂ)) / ((1 - w) * ((1 - R ^ 2 : ℝ) : ℂ)) := by
    have h1mR2_c : ((1 - R ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mR2_pos.ne'
    push_cast at h1mR2_c ⊢; field_simp [h1mw_ne, h1mR2_c]; ring
  rw [hdiff, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mR2_pos.le]
  have hnum_sq : ‖w - (R ^ 2 : ℂ)‖ ^ 2 ≤ (R * ‖1 - w‖) ^ 2 := by
    have h1 : ‖w - (R ^ 2 : ℂ)‖ ^ 2 = ‖w‖ ^ 2 - 2 * R ^ 2 * w.re + R ^ 4 := by
      rw [show (R ^ 2 : ℂ) = ((R ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring
    have h2 : ‖1 - w‖ ^ 2 = 1 - 2 * w.re + ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]; ring
    rw [mul_pow, h1, h2]
    have hident : R ^ 2 * (1 - 2 * w.re + ‖w‖ ^ 2) - (‖w‖ ^ 2 - 2 * R ^ 2 * w.re + R ^ 4) =
        (1 - R ^ 2) * (R ^ 2 - ‖w‖ ^ 2) := by ring
    nlinarith [mul_nonneg h1mR2_pos.le (show 0 ≤ R ^ 2 - ‖w‖ ^ 2 by nlinarith [norm_nonneg w])]
  have hnum : ‖w - (R ^ 2 : ℂ)‖ ≤ R * ‖1 - w‖ := by
    nlinarith [norm_nonneg (w - (R ^ 2 : ℂ)), mul_nonneg hR0 (norm_nonneg (1 - w))]
  rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr h1mw_ne) h1mR2_pos) h1mR2_pos]
  nlinarith

/-- Sharp two-sided radial bounds on $\mathrm{Re}(z P_f(z))$ for $f \in \mathcal{S}_\alpha$ with
$f''(0) = 0$ and $\alpha \in (-\pi/2, \pi/2)$. -/
theorem theorem_2_2_radial_re_bounds {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    (hf2 : deriv (deriv f) 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    -2 * Real.cos α * ‖z‖ ^ 2 * (1 - ‖z‖ ^ 2 * Real.cos α) / (1 - ‖z‖ ^ 4) ≤
        (z * Complex.preSchwarzian f z).re ∧
      (z * Complex.preSchwarzian f z).re ≤
        2 * Real.cos α * ‖z‖ ^ 2 * (1 + ‖z‖ ^ 2 * Real.cos α) / (1 - ‖z‖ ^ 4) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set R : ℝ := ‖z‖ ^ 2
  have hR0 : 0 ≤ R := sq_nonneg _
  have hR1 : R < 1 := by dsimp [R]; nlinarith [norm_nonneg z]
  set w : ℂ := z * robertsonSchurMap α f z
  have hw_le : ‖w‖ ≤ R := by
    dsimp [w, R]
    rw [norm_mul, sq]
    exact mul_le_mul_of_nonneg_left
      (norm_robertsonSchurMap_le_norm_of_deriv2_zero hα hf hf2 hz) (norm_nonneg z)
  have hdisk := norm_div_one_sub_sub_disk hR0 hR1 hw_le
  set c : ℂ := 2 * Complex.exp (-(Complex.I * α)) * Real.cos α
  have hP : z * Complex.preSchwarzian f z = c * (w / (1 - w)) := by
    rw [preSchwarzian_eq_robertsonSchurMap hα hf hz]
    dsimp [c, w]
    ring
  have hnorm_c : ‖c‖ = 2 * Real.cos α := by
    dsimp [c]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hcos.le,
      show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre_c : c.re = 2 * (Real.cos α) ^ 2 := by
    dsimp [c]
    have hexp_re : (Complex.exp (-(Complex.I * (α : ℂ)))).re = Real.cos α := by
      rw [show -(Complex.I * (α : ℂ)) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im, hexp_re]; ring
  have habs : |(z * Complex.preSchwarzian f z).re -
      (c * ((R ^ 2 / (1 - R ^ 2) : ℝ) : ℂ)).re| ≤ 2 * Real.cos α * (R / (1 - R ^ 2)) := by
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hP, ← mul_sub, norm_mul, hnorm_c]
    exact mul_le_mul_of_nonneg_left hdisk (by positivity)
  rw [show (c * ((R ^ 2 / (1 - R ^ 2) : ℝ) : ℂ)).re =
      2 * (Real.cos α) ^ 2 * (R ^ 2 / (1 - R ^ 2)) by
    rw [mul_comm, Complex.re_ofReal_mul, hre_c]; ring, abs_le] at habs
  have hR4 : 1 - R ^ 2 = 1 - ‖z‖ ^ 4 := by dsimp [R]; ring
  exact ⟨by linarith [habs.1, (show 2 * (Real.cos α) ^ 2 * (R ^ 2 / (1 - R ^ 2)) -
        2 * Real.cos α * (R / (1 - R ^ 2)) =
        -2 * Real.cos α * ‖z‖ ^ 2 * (1 - ‖z‖ ^ 2 * Real.cos α) / (1 - ‖z‖ ^ 4) by
      rw [hR4]; dsimp [R]; ring)],
    by linarith [habs.2, (show 2 * (Real.cos α) ^ 2 * (R ^ 2 / (1 - R ^ 2)) +
        2 * Real.cos α * (R / (1 - R ^ 2)) =
        2 * Real.cos α * ‖z‖ ^ 2 * (1 + ‖z‖ ^ 2 * Real.cos α) / (1 - ‖z‖ ^ 4) by
      rw [hR4]; dsimp [R]; ring)]⟩

/-- Valid repaired two-sided distortion bounds for $f \in \mathcal{S}_\alpha$ with $f''(0) = 0$
and $\alpha \in (-\pi/2, \pi/2)$ (sharp at $\alpha = 0$), together with the valid upper distortion
bound $|f'(z)| \le (1 - |z|^2)^{-\cos\alpha}$. -/
theorem theorem_2_2_repaired_distortion_with_deriv2_zero {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    (hf2 : deriv (deriv f) 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ((1 - ‖z‖ ^ 2) ^ (1 - Real.cos α) / (1 + ‖z‖ ^ 2) ^ (1 + Real.cos α)) ^
        (Real.cos α / 2) ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤
        ((1 + ‖z‖ ^ 2) ^ (1 - Real.cos α) / (1 - ‖z‖ ^ 2) ^ (1 + Real.cos α)) ^
          (Real.cos α / 2) ∧
      ‖deriv f z‖ ≤ 1 / (1 - ‖z‖ ^ 2) ^ Real.cos α := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have hcos_le : Real.cos α ≤ 1 := Real.cos_le_one α
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.deriv_zero]
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨hu_norm, hru, hmem⟩ := radial_unit_ray hz hz0
  set u : ℂ := z / (r : ℂ)
  set c : ℝ := Real.cos α
  let L : ℝ → ℝ := fun t ↦ Real.log ‖deriv f ((t : ℂ) * u)‖
  have hL_deriv : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt L ((u * Complex.preSchwarzian f ((t : ℂ) * u)).re) t :=
    fun t ht ↦ hasDerivAt_log_norm_deriv hf.isLocallyUnivalent (hmem t ht)
  have hL_cont : ContinuousOn L (Icc 0 r) :=
    fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt
  have hL0 : L 0 = 0 := by simp [L, hf.isNormalizedAnalytic.deriv_zero]
  let B_low : ℝ → ℝ := fun t ↦
    (c * (1 - c) / 2) * Real.log (1 - t ^ 2) - (c * (1 + c) / 2) * Real.log (1 + t ^ 2)
  let B_up : ℝ → ℝ := fun t ↦
    (c * (1 - c) / 2) * Real.log (1 + t ^ 2) - (c * (1 + c) / 2) * Real.log (1 - t ^ 2)
  have hB_derivs : ∀ t ∈ Icc (0 : ℝ) r,
      HasDerivAt B_low (-2 * c * t * (1 - t ^ 2 * c) / (1 - t ^ 4)) t ∧
        HasDerivAt B_up (2 * c * t * (1 + t ^ 2 * c) / (1 - t ^ 4)) t := by
    intro t ht
    have h1 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have h2 : 1 + t ^ 2 ≠ 0 := by positivity
    have h4 : 1 - t ^ 4 ≠ 0 := by
      have : 1 - t ^ 4 = (1 - t ^ 2) * (1 + t ^ 2) := by ring
      rw [this]; exact mul_ne_zero h1 h2
    have d1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x ^ 2)) (-(2 * t) / (1 - t ^ 2)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_sub 1).log h1
    have d2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x ^ 2)) ((2 * t) / (1 + t ^ 2)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add 1).log h2
    refine ⟨((d1.const_mul _).sub (d2.const_mul _)).congr_deriv ?_,
      ((d2.const_mul _).sub (d1.const_mul _)).congr_deriv ?_⟩
    · field_simp [h1, h2, h4]; ring
    · field_simp [h1, h2, h4]; ring
  have hre_bounds : ∀ t ∈ Ico (0 : ℝ) r,
      -2 * c * t * (1 - t ^ 2 * c) / (1 - t ^ 4) ≤
        (u * Complex.preSchwarzian f ((t : ℂ) * u)).re ∧
      (u * Complex.preSchwarzian f ((t : ℂ) * u)).re ≤
        2 * c * t * (1 + t ^ 2 * c) / (1 - t ^ 4) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · have hP0 : Complex.preSchwarzian f 0 = 0 := by
        rw [Complex.preSchwarzian_apply, hf2, zero_div]
      rw [ofReal_zero, zero_mul, hP0]
      simp
    · have htu_norm : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      have hb := theorem_2_2_radial_re_bounds hα hf hf2 (hmem t ⟨ht.1, ht.2.le⟩)
      have hre_t : ((t : ℂ) * u * Complex.preSchwarzian f ((t : ℂ) * u)).re =
          t * (u * Complex.preSchwarzian f ((t : ℂ) * u)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      rw [htu_norm, hre_t] at hb
      refine ⟨le_of_mul_le_mul_left ?_ ht_pos, le_of_mul_le_mul_left ?_ ht_pos⟩
      · calc t * (-2 * c * t * (1 - t ^ 2 * c) / (1 - t ^ 4))
            = -2 * c * t ^ 2 * (1 - t ^ 2 * c) / (1 - t ^ 4) := by ring
          _ ≤ t * (u * Complex.preSchwarzian f ((t : ℂ) * u)).re := hb.1
      · calc t * (u * Complex.preSchwarzian f ((t : ℂ) * u)).re
            ≤ 2 * c * t ^ 2 * (1 + t ^ 2 * c) / (1 - t ^ 4) := hb.2
          _ = t * (2 * c * t * (1 + t ^ 2 * c) / (1 - t ^ 4)) := by ring
  have h_low := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hB_derivs t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).1.hasDerivWithinAt) (by simp [hL0, B_low]) hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).1) ⟨hr_pos.le, le_rfl⟩
  have h_up := image_le_of_deriv_right_le_deriv_boundary hL_cont
    (fun t ht ↦ (hL_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simp [hL0, B_up])
    (fun t ht ↦ (hB_derivs t ht).2.continuousAt.continuousWithinAt)
    (fun t ht ↦ (hB_derivs t ⟨ht.1, ht.2.le⟩).2.hasDerivWithinAt)
    (fun t ht ↦ (hre_bounds t ht).2) ⟨hr_pos.le, le_rfl⟩
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr2 : 0 < 1 + r ^ 2 := by positivity
  have hdfz_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hf.isLocallyUnivalent.deriv_ne_zero hz)
  have hLr_val : L r = Real.log ‖deriv f z‖ := by dsimp [L, u, r]; rw [hru]
  have hBlow_log : B_low r = Real.log
      (((1 - r ^ 2) ^ (1 - c) / (1 + r ^ 2) ^ (1 + c)) ^ (c / 2)) := by
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_rpow h1mr2, Real.log_rpow h1pr2]; dsimp [B_low]; ring
  have hBup_log : B_up r = Real.log
      (((1 + r ^ 2) ^ (1 - c) / (1 - r ^ 2) ^ (1 + c)) ^ (c / 2)) := by
    rw [Real.log_rpow (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_rpow h1pr2, Real.log_rpow h1mr2]; dsimp [B_up]; ring
  rw [hLr_val, hBlow_log] at h_low
  rw [hLr_val, hBup_log] at h_up
  have hup_res : ‖deriv f z‖ ≤ ((1 + r ^ 2) ^ (1 - c) / (1 - r ^ 2) ^ (1 + c)) ^ (c / 2) :=
    (Real.log_le_log_iff hdfz_pos (by positivity)).mp h_up
  refine ⟨(Real.log_le_log_iff (by positivity) hdfz_pos).mp h_low, hup_res, hup_res.trans ?_⟩
  refine (Real.log_le_log_iff (by positivity) (by positivity)).mp ?_
  rw [← hBup_log, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
    Real.log_rpow h1mr2]
  have hlog_prod : Real.log (1 + r ^ 2) + Real.log (1 - r ^ 2) ≤ 0 := by
    rw [← Real.log_mul h1pr2.ne' h1mr2.ne']
    exact Real.log_nonpos (by nlinarith) (by nlinarith [sq_nonneg (r ^ 2)])
  have hdiff_eq : (B_up r) - (-c * Real.log (1 - r ^ 2)) =
      (c * (1 - c) / 2) * (Real.log (1 + r ^ 2) + Real.log (1 - r ^ 2)) := by dsimp [B_up]; ring
  nlinarith [show 0 ≤ c * (1 - c) / 2 by nlinarith]

/-- Valid upper growth bound for $f \in \mathcal{S}_\alpha$ with $f''(0) = 0$ and
$\alpha \in (-\pi/2, \pi/2)$: $|f(z)| \le \int_0^{|z|} (1 - t^2)^{-\cos\alpha}\,dt$. -/
theorem theorem_2_2_upper_growth_with_deriv2_zero {α : ℝ}
    (hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) {f : ℂ → ℂ} (hf : IsRobertson α f)
    (hf2 : deriv (deriv f) 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ∫ t in (0 : ℝ)..‖z‖, 1 / (1 - t ^ 2) ^ Real.cos α := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.map_zero]
  set r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨hu_norm, hru, hmem⟩ := radial_unit_ray hz hz0
  set u : ℂ := z / (r : ℂ)
  let γ : ℝ → ℂ := fun t ↦ f ((t : ℂ) * u)
  have hγ_deriv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt γ (u * deriv f ((t : ℂ) * u)) t := by
    intro t ht
    rw [uIcc_of_le hr_pos.le] at ht
    have hd := (hf.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
    exact (hd.scomp t (hasDerivAt_ofReal_mul u t)).congr_deriv (by simp [smul_eq_mul])
  have hcont_df : ContinuousOn (fun t : ℝ ↦ u * deriv f ((t : ℂ) * u)) (uIcc 0 r) := by
    rw [uIcc_of_le hr_pos.le]
    have hcd : ContinuousOn (deriv f) (Metric.ball 0 1) :=
      (hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).continuousOn
    refine continuousOn_const.mul (hcd.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn)
      (fun t ht ↦ hmem t ht))
  have hftc : (∫ t in (0 : ℝ)..r, u * deriv f ((t : ℂ) * u)) = f z := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hcont_df.intervalIntegrable
    dsimp [γ] at h
    rw [hru, zero_mul, hf.isNormalizedAnalytic.map_zero, sub_zero] at h
    exact h
  rw [← hftc]
  calc ‖∫ t in (0 : ℝ)..r, u * deriv f ((t : ℂ) * u)‖
      ≤ ∫ t in (0 : ℝ)..r, ‖u * deriv f ((t : ℂ) * u)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hr_pos.le
    _ ≤ ∫ t in (0 : ℝ)..r, 1 / (1 - t ^ 2) ^ Real.cos α := by
        refine intervalIntegral.integral_mono_on hr_pos.le
          (hcont_df.norm.intervalIntegrable) ?_ (fun t ht ↦ ?_)
        · have hcont_rhs :
              ContinuousOn (fun t : ℝ ↦ 1 / (1 - t ^ 2) ^ Real.cos α) (uIcc 0 r) := by
            rw [uIcc_of_le hr_pos.le]
            refine continuousOn_const.div ?_ (fun t ht ↦ ?_)
            · exact (continuousOn_const.sub (continuousOn_pow 2)).rpow_const
                (fun t ht ↦ Or.inl (by dsimp; nlinarith [ht.1, ht.2]))
            · exact (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _).ne'
          exact hcont_rhs.intervalIntegrable
        · rw [norm_mul, hu_norm, one_mul]
          have htu_norm : ‖(t : ℂ) * u‖ = t := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
          have hup := (theorem_2_2_repaired_distortion_with_deriv2_zero hα hf hf2
            (hmem t ht)).2.2
          rwa [htu_norm] at hup

/-! ### Part 4: Complete sharp Theorem 2.2 at $\alpha = 0$ with $f''(0) = 0$ -/

/-- Complete sharp distortion theorem for $f \in \mathcal{S}_0 = \mathcal{C}$ with $f''(0) = 0$:
$(1 + |z|^2)^{-1} \le |f'(z)| \le (1 - |z|^2)^{-1}$. -/
theorem theorem_2_2_at_zero_distortion {f : ℂ → ℂ} (hf : IsRobertson 0 f)
    (hf2 : deriv (deriv f) 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / (1 + ‖z‖ ^ 2) ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ 1 / (1 - ‖z‖ ^ 2) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hrep := theorem_2_2_repaired_distortion_with_deriv2_zero h0 hf hf2 hz
  have h1p : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hlow : 1 / (1 + ‖z‖ ^ 2) ≤ ‖deriv f z‖ := by
    have h1 := hrep.1
    rw [Real.cos_zero, sub_self, Real.rpow_zero, one_div,
      show (1 + (1 : ℝ)) = 2 by norm_num, Real.rpow_two,
      Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h1p.le] at h1
    simpa [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, one_div] using h1
  have hup : ‖deriv f z‖ ≤ 1 / (1 - ‖z‖ ^ 2) := by
    simpa [Real.cos_zero, Real.rpow_one] using hrep.2.2
  exact ⟨hlow, hup⟩

/-- Complete sharp two-sided growth theorem for $f \in \mathcal{S}_0 = \mathcal{C}$ with
$f''(0) = 0$: $\int_0^{|z|} (1 + t^2)^{-1}\,dt \le |f(z)| \le \int_0^{|z|} (1 - t^2)^{-1}\,dt$. -/
theorem theorem_2_2_at_zero_growth {f : ℂ → ℂ} (hf : IsRobertson 0 f)
    (hf2 : deriv (deriv f) 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∫ t in (0 : ℝ)..‖z‖, 1 / (1 + t ^ 2)) ≤ ‖f z‖ ∧
      ‖f z‖ ≤ ∫ t in (0 : ℝ)..‖z‖, 1 / (1 - t ^ 2) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hup : ‖f z‖ ≤ ∫ t in (0 : ℝ)..‖z‖, 1 / (1 - t ^ 2) := by
    simpa [Real.cos_zero, Real.rpow_one] using
      theorem_2_2_upper_growth_with_deriv2_zero h0 hf hf2 hz
  refine ⟨?_, hup⟩
  rw [integral_one_div_one_add_sq]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.isNormalizedAnalytic.map_zero]
  have hconv : Complex.IsConvexAnalytic f := isRobertson_zero_iff_isConvexAnalytic.mp hf
  have hsch : Complex.IsSchlicht f := hconv.isSchlicht
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * f z ∈ f '' Metric.ball 0 1 := by
    intro t ht
    have h0_mem : (0 : ℂ) ∈ f '' Metric.ball 0 1 :=
      ⟨0, mem_ball_self one_pos, hf.isNormalizedAnalytic.map_zero⟩
    have hfz_mem : f z ∈ f '' Metric.ball 0 1 := ⟨z, hz, rfl⟩
    have hcomb := hconv.convex_image_ball h0_mem hfz_mem
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa [Complex.real_smul] using hcomb
  let β : ℝ → ℂ := fun t ↦ Function.invFunOn f (Metric.ball 0 1) ((t : ℂ) * f z)
  have hβ0 : β 0 = 0 := by
    simpa [β, hf.isNormalizedAnalytic.map_zero] using
      hsch.injOn.leftInvOn_invFunOn (mem_ball_self one_pos)
  have hβ1 : β 1 = z := by
    simpa [β] using hsch.injOn.leftInvOn_invFunOn hz
  have hβ_mem : ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht
    obtain ⟨w, hw, hw_eq⟩ := hseg t ht
    change Function.invFunOn f (Metric.ball 0 1) ((t : ℂ) * f z) ∈ Metric.ball 0 1
    rwa [← hw_eq, hsch.injOn.leftInvOn_invFunOn hw]
  have hβ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (f z * (deriv f (β t))⁻¹) t := by
    intro t ht
    have hg_at := TauCeti.hasDerivAt_invFunOn hsch.differentiableOn isOpen_ball hsch.injOn
      (hβ_mem t ht)
    rw [Function.invFunOn_eq (hseg t ht)] at hg_at
    exact (hg_at.scomp t (hasDerivAt_ofReal_mul (f z) t)).congr_deriv (smul_eq_mul _ _)
  let Φ : ℝ → ℝ := fun t ↦ Real.arctan ‖β t‖
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
    Real.continuous_arctan.comp_continuousOn
      (continuous_norm.comp_continuousOn fun t ht ↦
        (hβ_deriv t ht).continuousAt.continuousWithinAt)
  have hliminf : ∀ t ∈ Ico (0 : ℝ) 1, ∀ bnd : ℝ, ‖f z‖ < bnd →
      ∃ᶠ s in 𝓝[>] t, slope Φ t s < bnd := by
    intro t ht bnd hbnd
    have hmem_t := hβ_mem t ⟨ht.1, ht.2.le⟩
    have hden_pos : 0 < 1 + ‖β t‖ ^ 2 := by positivity
    have hlow_t := (theorem_2_2_at_zero_distortion hf hf2 hmem_t).1
    have hnorm_v : ‖f z * (deriv f (β t))⁻¹‖ / (1 + ‖β t‖ ^ 2) ≤ ‖f z‖ := by
      have hdf_pos : 0 < ‖deriv f (β t)‖ :=
        norm_pos_iff.mpr (hf.isLocallyUnivalent.deriv_ne_zero hmem_t)
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_div, div_le_iff₀ (mul_pos hdf_pos hden_pos)]
      have h1 : 1 ≤ ‖deriv f (β t)‖ * (1 + ‖β t‖ ^ 2) := by
        rwa [div_le_iff₀ hden_pos] at hlow_t
      nlinarith [norm_nonneg (f z)]
    have hlim : Tendsto (fun s : ℝ ↦ ‖slope β t s‖ / (1 + ‖β t‖ ^ 2))
        (𝓝[>] t) (𝓝 (‖f z * (deriv f (β t))⁻¹‖ / (1 + ‖β t‖ ^ 2))) :=
      (((hasDerivAt_iff_tendsto_slope.mp (hβ_deriv t ⟨ht.1, ht.2.le⟩)).mono_left
        (nhdsWithin_mono t fun s hs ↦ ne_of_gt hs)).norm).div_const (1 + ‖β t‖ ^ 2)
    refine Filter.Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin,
      hlim.eventually (gt_mem_nhds (hnorm_v.trans_lt hbnd))] with s hs_gt hs_lt
    have hst_pos : 0 < s - t := sub_pos.mpr hs_gt
    have hsl_le : slope Φ t s ≤ ‖slope β t s‖ / (1 + ‖β t‖ ^ 2) := by
      rw [slope_def_field]
      have harc := arctan_sub_le_of_nonneg (norm_nonneg (β t)) (norm_nonneg (β s))
      have h1 : (Φ s - Φ t) / (s - t) ≤ (‖β s‖ - ‖β t‖) / (s - t) / (1 + ‖β t‖ ^ 2) := by
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right harc hst_pos.le
      have h2 : (‖β s‖ - ‖β t‖) / (s - t) ≤ ‖slope β t s‖ := by
        rw [slope_def_module, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hst_pos.le),
          div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (norm_sub_norm_le _ _) (inv_nonneg.mpr hst_pos.le)
      exact h1.trans (div_le_div_of_nonneg_right h2 hden_pos.le)
    exact hsl_le.trans_lt hs_lt
  have hB_cont : ContinuousOn (fun s : ℝ ↦ ‖f z‖ * s) (Icc 0 1) :=
    continuousOn_const.mul continuousOn_id
  have hB_deriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ ‖f z‖ * s) ‖f z‖ (Ici t) t :=
    fun t _ ↦ (((hasDerivAt_id t).const_mul ‖f z‖).congr_deriv (mul_one _)).hasDerivWithinAt
  simpa [Φ, hβ1] using image_le_of_liminf_slope_right_le_deriv_boundary hΦ_cont
    (by simp [Φ, hβ0]) hB_cont hB_deriv hliminf (right_mem_Icc.mpr zero_le_one)

private lemma norm_robertsonOddExtremal_zero_ofReal {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    {φ : ℝ → ℝ} (hφ_nonneg : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ t)
    (hφ_cont : ∀ r ∈ Set.Ico (0 : ℝ) 1, ContinuousOn φ (uIcc 0 r))
    (hderiv : ∀ t ∈ Set.Ico (0 : ℝ) 1, deriv (robertsonOddExtremal 0 ζ) (t : ℂ) = (φ t : ℂ))
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    ‖deriv (robertsonOddExtremal 0 ζ) (r : ℂ)‖ = φ r ∧
      ‖robertsonOddExtremal 0 ζ (r : ℂ)‖ = ∫ t in (0 : ℝ)..r, φ t := by
  refine ⟨by rw [hderiv r hr, Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg r hr)], ?_⟩
  have hγ : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun s : ℝ ↦ robertsonOddExtremal 0 ζ (s : ℂ)) (φ t : ℂ) t := by
    intro t ht
    rw [uIcc_of_le hr.1] at ht
    have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact ht.2.trans_lt hr.2
    have hd := (hasDerivAt_robertsonOddExtremal (α := 0) hζ ht_mem).comp_ofReal
    rwa [← (hasDerivAt_robertsonOddExtremal (α := 0) hζ ht_mem).deriv,
      hderiv t ⟨ht.1, ht.2.trans_lt hr.2⟩] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ
    (Complex.continuous_ofReal.comp_continuousOn (hφ_cont r hr)).intervalIntegrable
  have hval : robertsonOddExtremal 0 ζ (r : ℂ) = ((∫ t in (0 : ℝ)..r, φ t : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal] at hftc
    simpa [robertsonOddExtremal_zero hζ] using hftc.symm
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..r, φ t :=
    intervalIntegral.integral_nonneg hr.1 fun t ht ↦ hφ_nonneg t ⟨ht.1, ht.2.trans_lt hr.2⟩
  rw [hval, Complex.norm_real, Real.norm_of_nonneg hint_nonneg]

/-- Sharpness of all four distortion and growth bounds at $\alpha = 0$ with $f''(0) = 0$:
`robertsonOddExtremal 0 1` attains both upper bounds on $[0, 1)$, and
`robertsonOddExtremal 0 (-1)` attains both lower bounds on $[0, 1)$. -/
theorem theorem_2_2_at_zero_sharp :
    let g_up : ℂ → ℂ := robertsonOddExtremal 0 1
    let g_low : ℂ → ℂ := robertsonOddExtremal 0 (-1)
    IsRobertson 0 g_up ∧ deriv (deriv g_up) 0 = 0 ∧
      IsRobertson 0 g_low ∧ deriv (deriv g_low) 0 = 0 ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1,
        ‖deriv g_up (r : ℂ)‖ = 1 / (1 - ‖(r : ℂ)‖ ^ 2) ∧
          ‖g_up (r : ℂ)‖ = ∫ t in (0 : ℝ)..‖(r : ℂ)‖, 1 / (1 - t ^ 2)) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1,
        ‖deriv g_low (r : ℂ)‖ = 1 / (1 + ‖(r : ℂ)‖ ^ 2) ∧
          ‖g_low (r : ℂ)‖ = ∫ t in (0 : ℝ)..‖(r : ℂ)‖, 1 / (1 + t ^ 2)) := by
  intro g_up g_low
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hζ1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have hζm1 : ‖(-1 : ℂ)‖ ≤ 1 := by simp
  have hderiv_up : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      deriv g_up (t : ℂ) = ((1 / (1 - t ^ 2) : ℝ) : ℂ) := fun t ht ↦ by
    have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    have h1m : (1 - (t : ℂ) ^ 2) ≠ 0 := by
      rw [show (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by nlinarith [ht.1, ht.2])
    rw [(hasDerivAt_robertsonOddExtremal hζ1 ht_mem).deriv]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, Real.cos_zero,
      Complex.ofReal_one, mul_one, neg_one_mul, one_mul, Complex.exp_neg, Complex.exp_log h1m]
    push_cast; rw [one_div]
  have hderiv_low : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      deriv g_low (t : ℂ) = ((1 / (1 + t ^ 2) : ℝ) : ℂ) := fun t ht ↦ by
    have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    have h1p : (1 + (t : ℂ) ^ 2) ≠ 0 := by
      rw [show (1 + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) by push_cast; ring]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    rw [(hasDerivAt_robertsonOddExtremal hζm1 ht_mem).deriv]
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, Real.cos_zero,
      Complex.ofReal_one, mul_one, neg_one_mul, sub_neg_eq_add, Complex.exp_neg,
      Complex.exp_log h1p]
    push_cast; rw [one_div]
  refine ⟨isRobertson_robertsonOddExtremal h0 hζ1, deriv_deriv_robertsonOddExtremal_zero hζ1,
    isRobertson_robertsonOddExtremal h0 hζm1, deriv_deriv_robertsonOddExtremal_zero hζm1,
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
    rw [hr_norm]
    exact norm_robertsonOddExtremal_zero_ofReal hζ1
      (fun t ht ↦ div_nonneg zero_le_one (by nlinarith [ht.1, ht.2]))
      (fun s hs ↦ by
        rw [uIcc_of_le hs.1]
        exact continuousOn_const.div (continuousOn_const.sub (continuousOn_pow 2))
          (fun t ht ↦ by dsimp; nlinarith [ht.1, ht.2, hs.2]))
      hderiv_up hr
  · have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1]
    rw [hr_norm]
    exact norm_robertsonOddExtremal_zero_ofReal hζm1
      (fun t _ ↦ by positivity)
      (fun s _ ↦ continuous_one_div_one_add_sq.continuousOn)
      hderiv_low hr

end Papers.arxiv_2511_16702
