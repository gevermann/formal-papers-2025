module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Utkarsh, Daniel M. Abrams,
   "Information Criteria Fail for Dynamical Systems: Sampling Rate and Dimension Dependence",
   arXiv:2511.14931 (v1), https://arxiv.org/abs/2511.14931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential-Decay Signal Variance Function and Unimodality Theory

This module formalizes the continuous-window signal variance function
$$g(\alpha) = \frac{1 - e^{-2\alpha}}{2\alpha} - \left(\frac{1 - e^{-\alpha}}{\alpha}\right)^2$$
for $\alpha \neq 0$, extended continuously by $g(0) = 0$, under standard Lean axioms. In the
analysis of Akaike Information Criterion (AIC) model selection for noisy exponential relaxation
$x(t) = x_0 e^{-\lambda t} + \eta$, $x_0^2 g(\lambda t_{\max})$ represents the continuous-time
variance of the deterministic signal over an observation window $[0, t_{\max}]$.

We establish its interval-integral variance identity, hyperbolic factorization, strict positivity
on $(0, \infty)$, short-window ($g(\alpha) / \alpha^2 \to 1 / 12$ as $\alpha \to 0$) and
long-window ($\alpha g(\alpha) \to 1 / 2$ as $\alpha \to \infty$) asymptotics, global continuity,
the exact-square derivative of $\alpha \mapsto \alpha g(\alpha)$, strict monotonicity of
$\alpha \mapsto \alpha^2 \ln(1 + r g(\alpha))$ on $(0, \infty)$ for $r > 0$, and exact global
unimodality of $g$ on $[0, \infty)$ with a unique global maximum at $\alpha_* \in (3, 4)$.

## Main declarations

* `Papers.arxiv_2511_14931.signalVarianceG`: the dimensionless exponential-decay variance
  function $g : \mathbb{R} \to \mathbb{R}$ with $g(0) = 0$.
* `Papers.arxiv_2511_14931.signalVarianceG_eq_intervalIntegral` and
  `Papers.arxiv_2511_14931.signalVarianceG_window_integral`: representation of $g(\alpha)$ and
  $x_0^2 g(\lambda t_{\max})$ as continuous window variances.
* `Papers.arxiv_2511_14931.signalVarianceG_two_mul_eq_sinh_cosh` and
  `Papers.arxiv_2511_14931.signalVarianceG_pos`: hyperbolic factorization and strict positivity
  of $g(\alpha)$ for $\alpha > 0$.
* `Papers.arxiv_2511_14931.tendsto_signalVarianceG_div_sq_zero`,
  `Papers.arxiv_2511_14931.continuous_signalVarianceG`, and
  `Papers.arxiv_2511_14931.tendsto_mul_signalVarianceG_atTop`: short-window limit, global
  continuity, and long-window limit.
* `Papers.arxiv_2511_14931.hasDerivAt_mul_signalVarianceG` and
  `Papers.arxiv_2511_14931.strictMonoOn_sq_mul_log_one_add_signalVarianceG`: exact-square
  derivative of $\alpha g(\alpha)$ and strict monotonicity of $\alpha^2 \ln(1 + r g(\alpha))$.
* `Papers.arxiv_2511_14931.signalVarianceGPeak` and
  `Papers.arxiv_2511_14931.signalVarianceGMax`: the unique critical point $\alpha_* \in (3, 4)$
  and global maximum $g(\alpha_*) \in (3 / 50, 1 / 8)$ on $[0, \infty)$, with strict monotonicity
  on $[0, \alpha_*]$ (`strictMonoOn_signalVarianceG_Icc`) and strict antitonicity on
  $[\alpha_*, \infty)$ (`strictAntiOn_signalVarianceG_Ici`).

## Source correspondence

* `Utkarsh.tex` (`arXiv:2511.14931v1`), Section III
  `\label{sec:dimdep}` and Appendix B `\label{app:dimdep}`
  (lines 311--361): definition of $g(\alpha)$, short-window asymptotic
  $g(\alpha) \approx \alpha^2 / 12$, long-window asymptotic $g(\alpha) \approx 1 / (2\alpha)$,
  unimodality underlying the two-crossover regime in Case 2 ($M N = C$), and strict monotonicity
  underlying the single-crossover regime in Case 3 ($M / N = C$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_14931

/-! ### 1. Definition, integral representation, and basic identities -/

/-- The dimensionless continuous-window variance function of unit-amplitude exponential decay,
defined by
$$g(\alpha) = \frac{1 - e^{-2\alpha}}{2\alpha} - \left(\frac{1 - e^{-\alpha}}{\alpha}\right)^2$$
for $\alpha \neq 0$ and extended continuously by $g(0) = 0$. -/
noncomputable def signalVarianceG (α : ℝ) : ℝ :=
  if α = 0 then 0
  else (1 - Real.exp (-2 * α)) / (2 * α) - ((1 - Real.exp (-α)) / α) ^ 2

/-- Definitional unfolding of `signalVarianceG`. -/
lemma signalVarianceG_def (α : ℝ) :
    signalVarianceG α =
      if α = 0 then 0
      else (1 - Real.exp (-2 * α)) / (2 * α) - ((1 - Real.exp (-α)) / α) ^ 2 := by
  rfl

/-- At zero dimensionless window length, `signalVarianceG` vanishes. -/
@[simp, grind =]
lemma signalVarianceG_zero : signalVarianceG 0 = 0 := by
  simp [signalVarianceG]

/-- Formula for `signalVarianceG α` away from `α = 0`. -/
lemma signalVarianceG_of_ne_zero {α : ℝ} (hα : α ≠ 0) :
    signalVarianceG α =
      (1 - Real.exp (-2 * α)) / (2 * α) - ((1 - Real.exp (-α)) / α) ^ 2 := by
  simp [signalVarianceG, hα]

/-- Interval integral of `t ↦ exp (-c * t)` over `[0, b]` for `c ≠ 0`. -/
private lemma intervalIntegral_exp_neg_mul {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    (∫ t in (0 : ℝ)..b, Real.exp (-c * t)) = (1 - Real.exp (-c * b)) / c := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun u ↦ Real.exp (-c * u) / (-c)) (Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun u ↦ -c * u) (-c) t := by
      simpa using (hasDerivAt_id' t).const_mul (-c)
    convert h1.exp.div_const (-c) using 1
    field_simp
  have hint : IntervalIntegrable (fun t ↦ Real.exp (-c * t)) MeasureTheory.volume 0 b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- `signalVarianceG α` equals the continuous variance of `u ↦ exp (-α * u)` on `[0, 1]` for every
real `α` (including `α = 0`). -/
theorem signalVarianceG_eq_intervalIntegral (α : ℝ) :
    signalVarianceG α =
      (∫ u in (0 : ℝ)..1, (Real.exp (-α * u)) ^ 2) -
        (∫ u in (0 : ℝ)..1, Real.exp (-α * u)) ^ 2 := by
  by_cases hα : α = 0
  · subst hα
    simp
  · have h2α : (2 * α : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hα
    have hsq : (fun u : ℝ ↦ (Real.exp (-α * u)) ^ 2) = fun u ↦ Real.exp (-(2 * α) * u) := by
      ext u
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [signalVarianceG_of_ne_zero hα, hsq, intervalIntegral_exp_neg_mul h2α 1,
      intervalIntegral_exp_neg_mul hα 1]
    ring_nf

/-- Over any positive observation window `[0, tmax]`, the temporal variance of the deterministic
exponential-decay trajectory `t ↦ x₀ * exp (-lam * t)` equals
`x₀ ^ 2 * signalVarianceG (lam * tmax)`. -/
theorem signalVarianceG_window_integral {tmax : ℝ} (ht : 0 < tmax) (x₀ lam : ℝ) :
    (1 / tmax) * (∫ t in (0 : ℝ)..tmax, (x₀ * Real.exp (-lam * t)) ^ 2) -
      ((1 / tmax) * (∫ t in (0 : ℝ)..tmax, x₀ * Real.exp (-lam * t))) ^ 2 =
      x₀ ^ 2 * signalVarianceG (lam * tmax) := by
  have ht_ne : tmax ≠ 0 := ht.ne'
  by_cases hlam : lam = 0
  · subst hlam
    simp [ht_ne]
  · have h2lam : (2 * lam : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hlam
    have hlt : lam * tmax ≠ 0 := mul_ne_zero hlam ht_ne
    have hsq : (fun t : ℝ ↦ (x₀ * Real.exp (-lam * t)) ^ 2) =
        fun t ↦ x₀ ^ 2 * Real.exp (-(2 * lam) * t) := by
      ext t
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      ring_nf
    rw [hsq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_exp_neg_mul h2lam tmax, intervalIntegral_exp_neg_mul hlam tmax,
      signalVarianceG_of_ne_zero hlt]
    have hexp1 : -lam * tmax = -(lam * tmax) := by ring
    have hexp2 : -(2 * lam) * tmax = -2 * (lam * tmax) := by ring
    rw [hexp1, hexp2]
    field_simp

/-! ### 2. Hyperbolic factorization, strict positivity, and elementary bounds -/

/-- Hyperbolic factorization of `signalVarianceG (2 * u)` for `u ≠ 0`:
$$g(2u) = \frac{e^{-2u} \sinh u}{u^2} (u \cosh u - \sinh u).$$ -/
theorem signalVarianceG_two_mul_eq_sinh_cosh {u : ℝ} (hu : u ≠ 0) :
    signalVarianceG (2 * u) =
      Real.exp (-2 * u) * Real.sinh u / u ^ 2 * (u * Real.cosh u - Real.sinh u) := by
  have h2u : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hu
  have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
  rw [signalVarianceG_of_ne_zero h2u, Real.sinh_eq, Real.cosh_eq]
  have he2 : Real.exp (-2 * u) = (Real.exp u ^ 2)⁻¹ := by
    rw [show -2 * u = -(u + u) by ring, Real.exp_neg, Real.exp_add, sq]
  have he2' : Real.exp (-(2 * u)) = (Real.exp u ^ 2)⁻¹ := by
    rw [show -(2 * u) = -(u + u) by ring, Real.exp_neg, Real.exp_add, sq]
  have he4 : Real.exp (-2 * (2 * u)) = (Real.exp u ^ 4)⁻¹ := by
    rw [show -2 * (2 * u) = -((u + u) + (u + u)) by ring, Real.exp_neg, Real.exp_add,
      Real.exp_add]
    ring
  rw [he4, he2, he2', Real.exp_neg]
  field_simp
  ring

/-- Auxiliary positivity `0 < u * cosh u - sinh u` for `0 < u`. -/
private lemma mul_cosh_sub_sinh_pos {u : ℝ} (hu : 0 < u) :
    0 < u * Real.cosh u - Real.sinh u := by
  let φ : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t, HasDerivAt φ (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s ↦ s * Real.cosh s)
        (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)
    exact (h1.sub (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
  have hmono : StrictMonoOn φ (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun t ht ↦ ?_
    · exact fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    · rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have h0 : φ 0 = 0 := by simp [φ]
  rw [← h0]
  exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu.le) hu

/-- `signalVarianceG α` is strictly positive for all `α > 0`. -/
theorem signalVarianceG_pos {α : ℝ} (hα : 0 < α) : 0 < signalVarianceG α := by
  have hu : 0 < α / 2 := half_pos hα
  have h2u : 2 * (α / 2) = α := mul_div_cancel₀ α two_ne_zero
  rw [← h2u, signalVarianceG_two_mul_eq_sinh_cosh hu.ne']
  exact mul_pos
    (div_pos (mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr hu)) (sq_pos_of_pos hu))
    (mul_cosh_sub_sinh_pos hu)

/-- `signalVarianceG α` is nonnegative for all `α ≥ 0`. -/
lemma signalVarianceG_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ signalVarianceG α := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp
  · exact (signalVarianceG_pos hpos).le

/-- Elementary upper bound `signalVarianceG α < 1 / (2 * α)` for all `α > 0`. -/
lemma signalVarianceG_lt_inv_two_mul {α : ℝ} (hα : 0 < α) :
    signalVarianceG α < 1 / (2 * α) := by
  rw [signalVarianceG_of_ne_zero hα.ne']
  have hsq : 0 ≤ ((1 - Real.exp (-α)) / α) ^ 2 := sq_nonneg _
  have hexp : 0 < Real.exp (-2 * α) / (2 * α) :=
    div_pos (Real.exp_pos _) (by positivity)
  have hdiv : (1 - Real.exp (-2 * α)) / (2 * α) =
      1 / (2 * α) - Real.exp (-2 * α) / (2 * α) := sub_div 1 (Real.exp (-2 * α)) (2 * α)
  linarith

/-! ### 3. Short-window and long-window asymptotics and global continuity -/

/-- Cubic Taylor remainder quotient `(exp x - (1 + x + x^2 / 2 + x^3 / 6)) / x^3`. -/
private noncomputable def expCubicRem (x : ℝ) : ℝ :=
  (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) / x ^ 3

/-- The cubic Taylor remainder quotient `expCubicRem x` tends to `0` as `x → 0`. -/
private lemma tendsto_expCubicRem_zero :
    Filter.Tendsto expCubicRem (nhds 0) (nhds 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using continuous_norm.tendsto (0 : ℝ))
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with x hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
  rw [Real.norm_eq_abs, expCubicRem]
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have hb := Real.exp_bound hx (n := 4) (by positivity)
    have hsum : (∑ m ∈ Finset.range 4, x ^ m / (m.factorial : ℝ)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hsum] at hb
    norm_num [Nat.factorial] at hb
    have hpos3 : 0 < |x| ^ 3 := pow_pos (abs_pos.mpr hx0) 3
    rw [abs_div, abs_pow, div_le_iff₀ hpos3]
    have hpow4 : |x| ^ 4 = |x| * |x| ^ 3 := by ring
    rw [hpow4] at hb
    nlinarith [abs_nonneg x]

/-- Short-window quadratic scaling: `signalVarianceG α / α ^ 2 → 1 / 12` as `α → 0` (`α ≠ 0`). -/
theorem tendsto_signalVarianceG_div_sq_zero :
    Filter.Tendsto (fun α ↦ signalVarianceG α / α ^ 2)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 / 12)) := by
  let F : ℝ → ℝ := fun α ↦
    2 / 3 + 4 * expCubicRem (-2 * α) - 1 / 4 -
      (2 - α) * (1 / 6 + expCubicRem (-α)) -
      α ^ 2 * (1 / 6 + expCubicRem (-α)) ^ 2
  have hEq : (fun α ↦ signalVarianceG α / α ^ 2) =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ] F := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    rw [Set.mem_compl_singleton_iff] at hα
    have h2α : (-2 * α) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero (by norm_num) hα)
    have h1α : (-α) ^ 3 ≠ 0 := pow_ne_zero 3 (neg_ne_zero.mpr hα)
    have he1 : Real.exp (-α) =
        1 - α + α ^ 2 / 2 - α ^ 3 / 6 - α ^ 3 * expCubicRem (-α) := by
      have h := div_mul_cancel₀
        (Real.exp (-α) - (1 + (-α) + (-α) ^ 2 / 2 + (-α) ^ 3 / 6)) h1α
      simp only [expCubicRem] at h ⊢
      linarith [show (-α) ^ 2 = α ^ 2 by ring, show (-α) ^ 3 = -α ^ 3 by ring]
    have he2 : Real.exp (-2 * α) =
        1 - 2 * α + 2 * α ^ 2 - 4 / 3 * α ^ 3 - 8 * α ^ 3 * expCubicRem (-2 * α) := by
      have h := div_mul_cancel₀
        (Real.exp (-2 * α) - (1 + (-2 * α) + (-2 * α) ^ 2 / 2 + (-2 * α) ^ 3 / 6)) h2α
      simp only [expCubicRem] at h ⊢
      linarith [show (-2 * α) ^ 2 = 4 * α ^ 2 by ring,
        show (-2 * α) ^ 3 = -8 * α ^ 3 by ring]
    rw [signalVarianceG_of_ne_zero hα, he1, he2]
    dsimp only [F]
    field_simp
    ring
  refine Filter.Tendsto.congr' hEq.symm ?_
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have hid : Filter.Tendsto (fun α : ℝ ↦ α) (nhds 0) (nhds 0) := continuous_id'.tendsto 0
  have hrem1 : Filter.Tendsto (fun α ↦ expCubicRem (-α)) (nhds 0) (nhds 0) :=
    tendsto_expCubicRem_zero.comp (by simpa using continuous_neg.tendsto (0 : ℝ))
  have hrem2 : Filter.Tendsto (fun α ↦ expCubicRem (-2 * α)) (nhds 0) (nhds 0) := by
    have hlin : Filter.Tendsto (fun α : ℝ ↦ -2 * α) (nhds 0) (nhds (-2 * (0 : ℝ))) :=
      tendsto_const_nhds.mul hid
    rw [mul_zero] at hlin
    exact tendsto_expCubicRem_zero.comp hlin
  have hlim : (2 / 3 + 4 * (0 : ℝ) - 1 / 4 - (2 - 0) * (1 / 6 + 0) -
      0 ^ 2 * (1 / 6 + 0) ^ 2) = 1 / 12 := by norm_num
  rw [← hlim]
  exact (((tendsto_const_nhds.add (tendsto_const_nhds.mul hrem2)).sub tendsto_const_nhds).sub
    ((tendsto_const_nhds.sub hid).mul (tendsto_const_nhds.add hrem1))).sub
    ((hid.pow 2).mul ((tendsto_const_nhds.add hrem1).pow 2))

/-- `signalVarianceG` is globally continuous on `ℝ`. -/
theorem continuous_signalVarianceG : Continuous signalVarianceG := by
  rw [continuous_iff_continuousAt]
  intro α
  by_cases hα : α = 0
  · subst hα
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, signalVarianceG_zero]
    have hmul : Filter.Tendsto
        (fun x ↦ (signalVarianceG x / x ^ 2) * x ^ 2)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((1 / 12 : ℝ) * 0 ^ 2)) :=
      tendsto_signalVarianceG_div_sq_zero.mul
        (((continuous_id'.pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    rw [zero_pow two_ne_zero, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Set.mem_compl_singleton_iff] at hx
    exact div_mul_cancel₀ (signalVarianceG x) (pow_ne_zero 2 hx)
  · have hEq :
        (fun x ↦ (1 - Real.exp (-2 * x)) / (2 * x) - ((1 - Real.exp (-x)) / x) ^ 2) =ᶠ[nhds α]
        signalVarianceG := by
      filter_upwards [isOpen_ne.mem_nhds hα] with x hx
      exact (signalVarianceG_of_ne_zero hx).symm
    have hcont : ContinuousAt
        (fun x ↦ (1 - Real.exp (-2 * x)) / (2 * x) - ((1 - Real.exp (-x)) / x) ^ 2) α := by
      have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
      fun_prop (disch := assumption)
    exact hcont.congr hEq

/-- Long-window linear scaling: `α * signalVarianceG α → 1 / 2` as `α → +∞`. -/
theorem tendsto_mul_signalVarianceG_atTop :
    Filter.Tendsto (fun α ↦ α * signalVarianceG α) Filter.atTop (nhds (1 / 2)) := by
  have hEq :
      (fun α ↦ (1 - Real.exp (-2 * α)) / 2 - (1 - Real.exp (-α)) ^ 2 * α⁻¹) =ᶠ[Filter.atTop]
      (fun α ↦ α * signalVarianceG α) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    rw [signalVarianceG_of_ne_zero hα.ne']
    have hne : α ≠ 0 := hα.ne'
    field_simp
  refine Filter.Tendsto.congr' hEq ?_
  have hexp1 : Filter.Tendsto (fun α ↦ Real.exp (-α)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hexp2 : Filter.Tendsto (fun α ↦ Real.exp (-2 * α)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun α : ℝ ↦ -(2 * α)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hlin' : Filter.Tendsto (fun α : ℝ ↦ -2 * α) Filter.atTop Filter.atBot :=
      hlin.congr fun α ↦ by ring
    exact Real.tendsto_exp_atBot.comp hlin'
  have hlim : (1 - (0 : ℝ)) / 2 - (1 - 0) ^ 2 * 0 = 1 / 2 := by norm_num
  rw [← hlim]
  exact ((tendsto_const_nhds.sub hexp2).div_const 2).sub
    (((tendsto_const_nhds.sub hexp1).pow 2).mul tendsto_inv_atTop_zero)

/-- Long-window decay: `signalVarianceG α → 0` as `α → +∞`. -/
theorem tendsto_signalVarianceG_atTop :
    Filter.Tendsto signalVarianceG Filter.atTop (nhds 0) := by
  have hEq : (fun α ↦ (α * signalVarianceG α) * α⁻¹) =ᶠ[Filter.atTop] signalVarianceG := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    have hne : α ≠ 0 := hα.ne'
    field_simp
  have hlim : Filter.Tendsto (fun α ↦ (α * signalVarianceG α) * α⁻¹) Filter.atTop
      (nhds ((1 / 2 : ℝ) * 0)) :=
    tendsto_mul_signalVarianceG_atTop.mul tendsto_inv_atTop_zero
  rw [mul_zero] at hlim
  exact hlim.congr' hEq

/-! ### 4. Exact-square derivative of `α * g(α)` and strict monotonicity -/

/-- For every `α > 0`, the derivative of `x ↦ x * signalVarianceG x` at `α` is the exact square
`((1 - (1 + α) * exp (-α)) / α) ^ 2`. -/
theorem hasDerivAt_mul_signalVarianceG {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun x ↦ x * signalVarianceG x)
      (((1 - (1 + α) * Real.exp (-α)) / α) ^ 2) α := by
  let h : ℝ → ℝ := fun x ↦ (1 - Real.exp (-2 * x)) / 2 - (1 - Real.exp (-x)) ^ 2 / x
  have hEq : h =ᶠ[nhds α] fun x ↦ x * signalVarianceG x := by
    filter_upwards [Ioi_mem_nhds hα] with x hx
    have hx_ne : x ≠ 0 := hx.ne'
    dsimp only [h]
    rw [signalVarianceG_of_ne_zero hx_ne]
    field_simp
  have hd1 : HasDerivAt (fun x ↦ (1 - Real.exp (-2 * x)) / 2) (Real.exp (-2 * α)) α := by
    have ha : HasDerivAt (fun x ↦ -2 * x) (-2) α := by
      simpa using (hasDerivAt_id' α).const_mul (-2)
    exact ((ha.exp.const_sub 1).div_const 2).congr_deriv (by ring)
  have hd2_num : HasDerivAt (fun x ↦ (1 - Real.exp (-x)) ^ 2)
      (2 * (1 - Real.exp (-α)) * Real.exp (-α)) α := by
    have ha : HasDerivAt (fun x ↦ -x) (-1) α := (hasDerivAt_id' α).neg
    have hb : HasDerivAt (fun x ↦ 1 - Real.exp (-x)) (Real.exp (-α)) α :=
      (ha.exp.const_sub 1).congr_deriv (by ring)
    exact (hb.pow 2).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x ↦ (1 - Real.exp (-x)) ^ 2 / x)
      ((2 * (1 - Real.exp (-α)) * Real.exp (-α) * α - (1 - Real.exp (-α)) ^ 2 * 1) / α ^ 2) α :=
    hd2_num.div (hasDerivAt_id' α) hα.ne'
  have hd : HasDerivAt h (((1 - (1 + α) * Real.exp (-α)) / α) ^ 2) α := by
    refine (hd1.sub hd2).congr_deriv ?_
    have hne : α ≠ 0 := hα.ne'
    have he2 : Real.exp (-2 * α) = Real.exp (-α) ^ 2 := by
      rw [show -2 * α = -α + -α by ring, Real.exp_add, sq]
    rw [he2]
    field_simp
    ring
  exact hd.congr_of_eventuallyEq hEq.symm

/-- `α ↦ α * signalVarianceG α` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_mul_signalVarianceG :
    StrictMonoOn (fun α ↦ α * signalVarianceG α) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuous_id.mul continuous_signalVarianceG).continuousOn fun α hα ↦ ?_
  rw [interior_Ioi] at hα
  rw [(hasDerivAt_mul_signalVarianceG hα).deriv]
  have hexp : (1 + α) * Real.exp (-α) < 1 := by
    have h1 : α + 1 < Real.exp α := Real.add_one_lt_exp hα.ne'
    calc
      (1 + α) * Real.exp (-α) = (α + 1) * Real.exp (-α) := by ring
      _ < Real.exp α * Real.exp (-α) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add]; simp
  exact sq_pos_of_pos (div_pos (sub_pos.mpr hexp) hα)

/-- `t ↦ log (1 + t) / t` is strictly decreasing on `(0, ∞)`. -/
private lemma strictAntiOn_log_one_add_div :
    StrictAntiOn (fun t ↦ Real.log (1 + t) / t) (Set.Ioi 0) := by
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s ↦ Real.log (1 + s) / s)
        (((1 + t)⁻¹ * t - Real.log (1 + t) * 1) / t ^ 2) t := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith
    have hd_log : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id' t).const_add (1 : ℝ)).log h1t
    exact hd_log.div (hasDerivAt_id' t) ht.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ fun t ht ↦ ?_
  · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioi, Set.mem_Ioi] at ht
    rw [(hderiv t ht).deriv]
    have h1t_pos : 0 < 1 + t := by linarith
    have hlog_pos : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    have hexp : -Real.log (1 + t) + 1 < (1 + t)⁻¹ := by
      calc
        -Real.log (1 + t) + 1 < Real.exp (-Real.log (1 + t)) :=
          Real.add_one_lt_exp (neg_ne_zero.mpr hlog_pos.ne')
        _ = (1 + t)⁻¹ := by rw [Real.exp_neg, Real.exp_log h1t_pos]
    have hnum : (1 + t)⁻¹ * t - Real.log (1 + t) * 1 < 0 := by
      have h1 : (1 + t)⁻¹ * t = 1 - (1 + t)⁻¹ := by
        have hne : 1 + t ≠ 0 := h1t_pos.ne'
        field_simp
        ring
      linarith
    exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos ht)

/-- Auxiliary strict monotonicity of `α ↦ α * log (1 + r * signalVarianceG α)` on `(0, ∞)`
for `r > 0`. -/
private lemma strictMonoOn_mul_log_one_add_signalVarianceG {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun α ↦ α * Real.log (1 + r * signalVarianceG α)) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  rw [Set.mem_Ioi] at hα₁ hα₂
  let u₁ := r * (α₁ * signalVarianceG α₁)
  let u₂ := r * (α₂ * signalVarianceG α₂)
  have hu₁_pos : 0 < u₁ := mul_pos hr (mul_pos hα₁ (signalVarianceG_pos hα₁))
  have hu₁₂ : u₁ < u₂ := mul_lt_mul_of_pos_left (strictMonoOn_mul_signalVarianceG hα₁ hα₂ hlt) hr
  have ht₁_pos : 0 < u₁ / α₁ := div_pos hu₁_pos hα₁
  have ht₂_pos : 0 < u₁ / α₂ := div_pos hu₁_pos hα₂
  have ht_lt : u₁ / α₂ < u₁ / α₁ := div_lt_div_of_pos_left hu₁_pos hα₁ hlt
  have hstep1 : α₁ * Real.log (1 + u₁ / α₁) < α₂ * Real.log (1 + u₁ / α₂) := by
    have hanti := strictAntiOn_log_one_add_div ht₂_pos ht₁_pos ht_lt
    have heq1 : u₁ * (Real.log (1 + u₁ / α₁) / (u₁ / α₁)) = α₁ * Real.log (1 + u₁ / α₁) := by
      have hne1 : u₁ ≠ 0 := hu₁_pos.ne'
      have hneα1 : α₁ ≠ 0 := hα₁.ne'
      field_simp
    have heq2 : u₁ * (Real.log (1 + u₁ / α₂) / (u₁ / α₂)) = α₂ * Real.log (1 + u₁ / α₂) := by
      have hne1 : u₁ ≠ 0 := hu₁_pos.ne'
      have hneα2 : α₂ ≠ 0 := hα₂.ne'
      field_simp
    rw [← heq1, ← heq2]
    exact mul_lt_mul_of_pos_left hanti hu₁_pos
  have hstep2 : α₂ * Real.log (1 + u₁ / α₂) < α₂ * Real.log (1 + u₂ / α₂) := by
    refine mul_lt_mul_of_pos_left ?_ hα₂
    exact Real.log_lt_log (by positivity) (by linarith [div_lt_div_of_pos_right hu₁₂ hα₂])
  have hrw1 : u₁ / α₁ = r * signalVarianceG α₁ := by
    dsimp only [u₁]
    have hne : α₁ ≠ 0 := hα₁.ne'
    field_simp
  have hrw2 : u₂ / α₂ = r * signalVarianceG α₂ := by
    dsimp only [u₂]
    have hne : α₂ ≠ 0 := hα₂.ne'
    field_simp
  dsimp only
  rw [← hrw1, ← hrw2]
  exact hstep1.trans hstep2

/-- For every `r > 0`, `α ↦ α ^ 2 * log (1 + r * signalVarianceG α)` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_sq_mul_log_one_add_signalVarianceG {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun α ↦ α ^ 2 * Real.log (1 + r * signalVarianceG α)) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hα₁_pos : 0 < α₁ := hα₁
  have hK_pos : 0 < α₁ * Real.log (1 + r * signalVarianceG α₁) :=
    mul_pos hα₁_pos (Real.log_pos (by linarith [mul_pos hr (signalVarianceG_pos hα₁_pos)]))
  have hK_lt := strictMonoOn_mul_log_one_add_signalVarianceG hr hα₁ hα₂ hlt
  calc
    α₁ ^ 2 * Real.log (1 + r * signalVarianceG α₁) =
        α₁ * (α₁ * Real.log (1 + r * signalVarianceG α₁)) := by ring
    _ < α₂ * (α₂ * Real.log (1 + r * signalVarianceG α₂)) :=
        mul_lt_mul'' hlt hK_lt hα₁_pos.le hK_pos.le
    _ = α₂ ^ 2 * Real.log (1 + r * signalVarianceG α₂) := by ring

/-- For every `r > 0`, `α ^ 2 * log (1 + r * signalVarianceG α) → +∞` as `α → +∞`. -/
theorem tendsto_sq_mul_log_one_add_signalVarianceG_atTop {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun α ↦ α ^ 2 * Real.log (1 + r * signalVarianceG α))
      Filter.atTop Filter.atTop := by
  let c : ℝ := 1 * Real.log (1 + r * signalVarianceG 1)
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [one_mul]
    exact Real.log_pos (by linarith [mul_pos hr (signalVarianceG_pos zero_lt_one)])
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Filter.tendsto_id.atTop_mul_const hc_pos)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with α hα
  have hK : c ≤ α * Real.log (1 + r * signalVarianceG α) :=
    (strictMonoOn_mul_log_one_add_signalVarianceG hr).monotoneOn
      (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr (by linarith)) hα
  calc
    α * c ≤ α * (α * Real.log (1 + r * signalVarianceG α)) :=
      mul_le_mul_of_nonneg_left hK (by linarith)
    _ = α ^ 2 * Real.log (1 + r * signalVarianceG α) := by ring

/-- For any `r : ℝ`, `α ^ 2 * log (1 + r * signalVarianceG α) → 0` as `α → 0⁺`. -/
theorem tendsto_sq_mul_log_one_add_signalVarianceG_nhdsWithin_zero (r : ℝ) :
    Filter.Tendsto (fun α ↦ α ^ 2 * Real.log (1 + r * signalVarianceG α))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have h1 : Filter.Tendsto (fun α ↦ 1 + r * signalVarianceG α) (nhds 0) (nhds 1) := by
    have hc : Continuous (fun α ↦ 1 + r * signalVarianceG α) :=
      continuous_const.add (continuous_const.mul continuous_signalVarianceG)
    simpa using hc.tendsto 0
  have hlog : Filter.Tendsto (fun α ↦ Real.log (1 + r * signalVarianceG α)) (nhds 0) (nhds 0) := by
    simpa using h1.log one_ne_zero
  simpa using ((continuous_id'.pow 2).tendsto (0 : ℝ)).mul hlog

/-! ### 5. Exact unimodality of `signalVarianceG` on `(0, ∞)` and global peak -/

/-- Numerator function governing the sign of `deriv signalVarianceG` on `(0, ∞)`:
$$P(\alpha) = (4 - \alpha) e^{2\alpha} - (8 + 4\alpha) e^\alpha + (2\alpha^2 + 5\alpha + 4).$$ -/
private noncomputable def derivNumP (α : ℝ) : ℝ :=
  (4 - α) * Real.exp (2 * α) - (8 + 4 * α) * Real.exp α + (2 * α ^ 2 + 5 * α + 4)

/-- For every `α > 0`, `HasDerivAt signalVarianceG (derivNumP α / (2 * α ^ 3 * exp (2 * α))) α`. -/
private lemma hasDerivAt_signalVarianceG {α : ℝ} (hα : 0 < α) :
    HasDerivAt signalVarianceG (derivNumP α / (2 * α ^ 3 * Real.exp (2 * α))) α := by
  have hEq : (fun x ↦ (x * signalVarianceG x) / x) =ᶠ[nhds α] signalVarianceG := by
    filter_upwards [Ioi_mem_nhds hα] with x hx
    exact mul_div_cancel_left₀ (signalVarianceG x) hx.ne'
  have hdiv := (hasDerivAt_mul_signalVarianceG hα).div (hasDerivAt_id' α) hα.ne'
  refine (hdiv.congr_of_eventuallyEq hEq.symm).congr_deriv ?_
  rw [signalVarianceG_of_ne_zero hα.ne', derivNumP]
  have hne : α ≠ 0 := hα.ne'
  have hexp_ne : Real.exp α ≠ 0 := Real.exp_ne_zero α
  have he2 : Real.exp (2 * α) = Real.exp α ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hen1 : Real.exp (-α) = (Real.exp α)⁻¹ := Real.exp_neg α
  have hen2 : Real.exp (-2 * α) = (Real.exp α ^ 2)⁻¹ := by
    rw [show -2 * α = -(α + α) by ring, Real.exp_neg, Real.exp_add, sq]
  rw [he2, hen1, hen2]
  field_simp
  ring

/-- Sign-change profile of a function `F` on `(0, ∞)` with a unique positive zero at `r > 0`:
`F > 0` on `(0, r)`, `F r = 0`, and `F < 0` on `(r, ∞)`. -/
private structure IsPosToNegSignChange (F : ℝ → ℝ) (r : ℝ) : Prop where
  r_pos : 0 < r
  pos_on_Ioo : ∀ x ∈ Set.Ioo 0 r, 0 < F x
  zero_at : F r = 0
  neg_on_Ioi : ∀ x ∈ Set.Ioi r, F x < 0

/-- Inductive step for unique positive roots: if `F` is continuous, `F 0 ≥ 0`, `F(x) → -∞` as
`x → +∞`, and `F'` has a single positive-to-negative sign change at `r > 0`, then `F` has a
single positive-to-negative sign change at some `r' > r`. -/
private lemma exists_signChange_of_deriv {F F' : ℝ → ℝ} {r : ℝ}
    (hcont : Continuous F) (h0 : 0 ≤ F 0)
    (hatBot : Filter.Tendsto F Filter.atTop Filter.atBot)
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt F (F' x) x)
    (hr : IsPosToNegSignChange F' r) :
    ∃ r', r < r' ∧ IsPosToNegSignChange F r' := by
  have hmono_Icc : StrictMonoOn F (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hderiv x hx.1).deriv]
    exact hr.pos_on_Ioo x hx
  have hpos_Ioc : ∀ x ∈ Set.Ioc 0 r, 0 < F x := by
    intro x hx
    exact lt_of_le_of_lt h0 (hmono_Icc ⟨le_rfl, hr.r_pos.le⟩ ⟨hx.1.le, hx.2⟩ hx.1)
  have hFr_pos : 0 < F r := hpos_Ioc r ⟨hr.r_pos, le_rfl⟩
  have hanti_Ici : StrictAntiOn F (Set.Ici r) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici r) hcont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    rw [(hderiv x (hr.r_pos.trans hx)).deriv]
    exact hr.neg_on_Ioi x hx
  obtain ⟨M, hFM, hrM⟩ : ∃ M, F M < 0 ∧ r < M :=
    ((hatBot.eventually (Filter.eventually_lt_atBot 0)).and (Filter.eventually_gt_atTop r)).exists
  have h0_mem : (0 : ℝ) ∈ Set.Icc (F M) (F r) := ⟨hFM.le, hFr_pos.le⟩
  obtain ⟨r', hr'_mem, hFr'⟩ :=
    intermediate_value_Icc' hrM.le hcont.continuousOn h0_mem
  have hr_lt_r' : r < r' := by
    refine lt_of_le_of_ne hr'_mem.1 ?_
    intro heq
    rw [← heq] at hFr'
    exact hFr_pos.ne' hFr'
  refine ⟨r', hr_lt_r', hr.r_pos.trans hr_lt_r', ?_, hFr', ?_⟩
  · intro x hx
    by_cases hxr : x ≤ r
    · exact hpos_Ioc x ⟨hx.1, hxr⟩
    · push Not at hxr
      rw [← hFr']
      exact hanti_Ici (Set.mem_Ici.mpr hxr.le) (Set.mem_Ici.mpr hr_lt_r'.le) hx.2
  · intro x hx
    rw [← hFr']
    exact hanti_Ici (Set.mem_Ici.mpr hr_lt_r'.le)
      (Set.mem_Ici.mpr (hr_lt_r'.trans hx).le) hx

/-- Quadratic lower bound `1 + α + α^2 / 2 ≤ exp α` for `α ≥ 0`. -/
private lemma quadratic_le_exp_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    1 + α + α ^ 2 / 2 ≤ Real.exp α := by
  have h := Real.sum_le_exp_of_nonneg hα 3
  have hsum : (∑ i ∈ Finset.range 3, α ^ i / (i.factorial : ℝ)) = 1 + α + α ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Helper limit `-exp (c * α) → -∞` as `α → +∞` for `c > 0`. -/
private lemma tendsto_neg_exp_const_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun α ↦ -Real.exp (c * α)) Filter.atTop Filter.atBot :=
  Filter.tendsto_neg_atTop_atBot.comp
    (Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hc))

/-- Derivative rule for `(a - b * x) * exp x`. -/
private lemma hasDerivAt_sub_mul_exp_one (a b α : ℝ) :
    HasDerivAt (fun x ↦ (a - b * x) * Real.exp x)
      ((a - b - b * α) * Real.exp α) α := by
  have hlin : HasDerivAt (fun x ↦ a - b * x) (-b) α :=
    (((hasDerivAt_id' α).const_mul b).const_sub a).congr_deriv (by ring)
  exact (hlin.mul (Real.hasDerivAt_exp α)).congr_deriv (by ring)

/-- Derivative rule for `(a + b * x) * exp x`. -/
private lemma hasDerivAt_add_mul_exp_one (a b α : ℝ) :
    HasDerivAt (fun x ↦ (a + b * x) * Real.exp x)
      ((a + b + b * α) * Real.exp α) α := by
  have hlin : HasDerivAt (fun x ↦ a + b * x) b α :=
    (((hasDerivAt_id' α).const_mul b).const_add a).congr_deriv (by ring)
  exact (hlin.mul (Real.hasDerivAt_exp α)).congr_deriv (by ring)

/-- Derivative rule for `(a - b * x) * exp (2 * x)`. -/
private lemma hasDerivAt_sub_mul_exp_two (a b α : ℝ) :
    HasDerivAt (fun x ↦ (a - b * x) * Real.exp (2 * x))
      ((2 * a - b - 2 * b * α) * Real.exp (2 * α)) α := by
  have hlin : HasDerivAt (fun x ↦ a - b * x) (-b) α :=
    (((hasDerivAt_id' α).const_mul b).const_sub a).congr_deriv (by ring)
  have hexp : HasDerivAt (fun x ↦ Real.exp (2 * x)) (2 * Real.exp (2 * α)) α :=
    (((hasDerivAt_id' α).const_mul 2).exp).congr_deriv (by ring)
  exact (hlin.mul hexp).congr_deriv (by ring)

/-- `derivNumP` has a unique positive-to-negative sign change in `(0, ∞)`. -/
private lemma exists_signChange_derivNumP :
    ∃ r, IsPosToNegSignChange derivNumP r := by
  let Q2 : ℝ → ℝ := fun α ↦ (4 - 8 * α) * Real.exp α
  let Q1 : ℝ → ℝ := fun α ↦ (12 - 8 * α) * Real.exp α - 4
  let Q : ℝ → ℝ := fun α ↦ (20 - 8 * α) * Real.exp α - (20 + 4 * α)
  let P3 : ℝ → ℝ := fun α ↦ (20 - 8 * α) * Real.exp (2 * α) - (20 + 4 * α) * Real.exp α
  let P2 : ℝ → ℝ := fun α ↦ (12 - 4 * α) * Real.exp (2 * α) - (16 + 4 * α) * Real.exp α + 4
  let P1 : ℝ → ℝ :=
    fun α ↦ (7 - 2 * α) * Real.exp (2 * α) - (12 + 4 * α) * Real.exp α + (4 * α + 5)
  have hQ2 : IsPosToNegSignChange Q2 (1 / 2) := by
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · intro x hx
      exact mul_pos (by linarith [hx.2]) (Real.exp_pos x)
    · simp [Q2]
      norm_num
    · intro x hx
      rw [Set.mem_Ioi] at hx
      exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos x)
  have hQ1_bot : Filter.Tendsto Q1 Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atBot_mono' Filter.atTop ?_ (tendsto_neg_exp_const_mul_atTop zero_lt_one)
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with α hα
    dsimp only [Q1]
    rw [one_mul]
    nlinarith [Real.exp_pos α]
  obtain ⟨r1, _, hQ1⟩ := exists_signChange_of_deriv (by fun_prop) (by simp [Q1]; norm_num) hQ1_bot
    (fun x _ ↦ ((hasDerivAt_sub_mul_exp_one 12 8 x).sub_const 4).congr_deriv
      (by dsimp only [Q2]; ring)) hQ2
  have hQ_bot : Filter.Tendsto Q Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atBot_mono' Filter.atTop ?_ (tendsto_neg_exp_const_mul_atTop zero_lt_one)
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ)] with α hα
    dsimp only [Q]
    rw [one_mul]
    nlinarith [Real.exp_pos α]
  obtain ⟨r2, _, hQ⟩ := exists_signChange_of_deriv (by fun_prop) (by simp [Q]) hQ_bot
    (fun x _ ↦ by
      have hd1 := hasDerivAt_sub_mul_exp_one 20 8 x
      have hd2 : HasDerivAt (fun t ↦ 20 + 4 * t) 4 x :=
        (((hasDerivAt_id' x).const_mul 4).const_add 20).congr_deriv (by ring)
      exact (hd1.sub hd2).congr_deriv (by dsimp only [Q1]; ring)) hQ1
  have hP3 : IsPosToNegSignChange P3 r2 := by
    have hP3_eq : ∀ x, P3 x = Real.exp x * Q x := by
      intro x
      dsimp only [P3, Q]
      rw [two_mul, Real.exp_add]
      ring
    refine ⟨hQ.r_pos, ?_, ?_, ?_⟩
    · intro x hx; rw [hP3_eq]; exact mul_pos (Real.exp_pos x) (hQ.pos_on_Ioo x hx)
    · rw [hP3_eq, hQ.zero_at, mul_zero]
    · intro x hx; rw [hP3_eq]; exact mul_neg_of_pos_of_neg (Real.exp_pos x) (hQ.neg_on_Ioi x hx)
  have hP2_bot : Filter.Tendsto P2 Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atBot_mono' Filter.atTop ?_
      (tendsto_neg_exp_const_mul_atTop zero_lt_two)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with α hα
    dsimp only [P2]
    have hq := quadratic_le_exp_of_nonneg (by linarith : 0 ≤ α)
    nlinarith [Real.exp_pos (2 * α)]
  obtain ⟨r3, _, hP2⟩ := exists_signChange_of_deriv (by fun_prop) (by simp [P2]; norm_num) hP2_bot
    (fun x _ ↦ by
      have hd1 := hasDerivAt_sub_mul_exp_two 12 4 x
      have hd2 := hasDerivAt_add_mul_exp_one 16 4 x
      exact ((hd1.sub hd2).add_const 4).congr_deriv (by dsimp only [P3]; ring)) hP3
  have hP1_bot : Filter.Tendsto P1 Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atBot_mono' Filter.atTop ?_
      (tendsto_neg_exp_const_mul_atTop zero_lt_two)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with α hα
    dsimp only [P1]
    have hq := quadratic_le_exp_of_nonneg (by linarith : 0 ≤ α)
    nlinarith [Real.exp_pos (2 * α)]
  obtain ⟨r4, _, hP1⟩ := exists_signChange_of_deriv (by fun_prop) (by simp [P1]; norm_num) hP1_bot
    (fun x _ ↦ by
      have hd1 := hasDerivAt_sub_mul_exp_two 7 2 x
      have hd2 := hasDerivAt_add_mul_exp_one 12 4 x
      have hd3 : HasDerivAt (fun t ↦ 4 * t + 5) 4 x :=
        (((hasDerivAt_id' x).const_mul 4).add_const 5).congr_deriv (by ring)
      exact ((hd1.sub hd2).add hd3).congr_deriv (by dsimp only [P2]; ring)) hP2
  have hP0_bot : Filter.Tendsto derivNumP Filter.atTop Filter.atBot := by
    refine Filter.tendsto_atBot_mono' Filter.atTop ?_
      (tendsto_neg_exp_const_mul_atTop zero_lt_two)
    filter_upwards [Filter.eventually_ge_atTop (5 : ℝ)] with α hα
    dsimp only [derivNumP]
    have hq := quadratic_le_exp_of_nonneg (by linarith : 0 ≤ α)
    nlinarith [Real.exp_pos (2 * α)]
  obtain ⟨r5, _, hP0⟩ := exists_signChange_of_deriv
    (by unfold derivNumP; fun_prop)
    (by simp [derivNumP]; norm_num) hP0_bot
    (fun x _ ↦ by
      have hd1 : HasDerivAt (fun t ↦ (4 - t) * Real.exp (2 * t))
          ((7 - 2 * x) * Real.exp (2 * x)) x := by
        have h : HasDerivAt (fun t ↦ (4 - 1 * t) * Real.exp (2 * t))
            ((7 - 2 * x) * Real.exp (2 * x)) x :=
          (hasDerivAt_sub_mul_exp_two 4 1 x).congr_deriv (by ring)
        simpa only [one_mul] using h
      have hd2 := hasDerivAt_add_mul_exp_one 8 4 x
      have hd3 : HasDerivAt (fun t ↦ 2 * t ^ 2 + 5 * t + 4) (4 * x + 5) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x :=
          (((hasDerivAt_id' x).pow 2).const_mul 2).congr_deriv (by ring)
        have hlin : HasDerivAt (fun t : ℝ ↦ 5 * t) 5 x :=
          ((hasDerivAt_id' x).const_mul 5).congr_deriv (by ring)
        exact ((hsq.add hlin).add_const 4).congr_deriv (by ring)
      exact ((hd1.sub hd2).add hd3).congr_deriv (by dsimp only [P1]; ring)) hP1
  exact ⟨r5, hP0⟩

/-- The unique positive critical point $\alpha_* \in (3, 4)$ at which `signalVarianceG` attains its
global maximum on `[0, ∞)`. -/
noncomputable def signalVarianceGPeak : ℝ :=
  Classical.choose exists_signChange_derivNumP

/-- Sign-change specification for `signalVarianceGPeak`. -/
private lemma signalVarianceGPeak_spec :
    IsPosToNegSignChange derivNumP signalVarianceGPeak :=
  Classical.choose_spec exists_signChange_derivNumP

/-- The global maximum value `g(α_*)` of `signalVarianceG` on `[0, ∞)`. -/
noncomputable def signalVarianceGMax : ℝ :=
  signalVarianceG signalVarianceGPeak

/-- Definitional unfolding of `signalVarianceGMax`. -/
lemma signalVarianceGMax_def :
    signalVarianceGMax = signalVarianceG signalVarianceGPeak := by
  rfl

/-- Elementary lower bound `8 < exp 3`. -/
private lemma eight_lt_exp_three : (8 : ℝ) < Real.exp 3 := by
  have hpow : (2 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
    pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
  have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]

/-- `derivNumP 3 > 0`. -/
private lemma derivNumP_three_pos : 0 < derivNumP 3 := by
  have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3 : (19.9 : ℝ) < Real.exp 3 := by
    have hpow : (2.71 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
    have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [show (19.9 : ℝ) < 2.71 ^ 3 by norm_num]
  have he6 : Real.exp (2 * (3 : ℝ)) = Real.exp 3 ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hrew : derivNumP 3 = (Real.exp 3 - 10) ^ 2 - 63 := by
    rw [derivNumP, he6]
    ring
  rw [hrew]
  nlinarith

/-- `derivNumP 4 < 0`. -/
private lemma derivNumP_four_neg : derivNumP 4 < 0 := by
  have he4 : (16 : ℝ) < Real.exp 4 := by
    have hpow : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 :=
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    have hexp4 : Real.exp 1 ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  rw [derivNumP]
  nlinarith

/-- The unique positive critical point `signalVarianceGPeak` lies strictly in `(3, 4)`. -/
theorem signalVarianceGPeak_mem_Ioo : signalVarianceGPeak ∈ Set.Ioo 3 4 := by
  have hspec := signalVarianceGPeak_spec
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 := hspec.zero_at
      rw [heq] at h0
      linarith [derivNumP_three_pos]
    · exact absurd derivNumP_three_pos (not_lt.mpr (hspec.neg_on_Ioi 3 hlt).le)
  · by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have h0 := hspec.zero_at
      rw [← heq] at h0
      linarith [derivNumP_four_neg]
    · exact absurd (hspec.pos_on_Ioo 4 ⟨by norm_num, hlt⟩) (not_lt.mpr derivNumP_four_neg.le)

/-- `signalVarianceGPeak` is strictly positive. -/
theorem signalVarianceGPeak_pos : 0 < signalVarianceGPeak :=
  signalVarianceGPeak_spec.r_pos

/-- At `signalVarianceGPeak`, the derivative of `signalVarianceG` vanishes. -/
theorem deriv_signalVarianceG_peak : deriv signalVarianceG signalVarianceGPeak = 0 := by
  rw [(hasDerivAt_signalVarianceG signalVarianceGPeak_pos).deriv,
    signalVarianceGPeak_spec.zero_at, zero_div]

/-- `signalVarianceG` is strictly increasing on `[0, signalVarianceGPeak]`. -/
theorem strictMonoOn_signalVarianceG_Icc :
    StrictMonoOn signalVarianceG (Set.Icc 0 signalVarianceGPeak) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 signalVarianceGPeak)
    continuous_signalVarianceG.continuousOn fun α hα ↦ ?_
  rw [interior_Icc] at hα
  rw [(hasDerivAt_signalVarianceG hα.1).deriv]
  exact div_pos (signalVarianceGPeak_spec.pos_on_Ioo α hα)
    (mul_pos (mul_pos zero_lt_two (pow_pos hα.1 3)) (Real.exp_pos (2 * α)))

/-- `signalVarianceG` is strictly decreasing on `[signalVarianceGPeak, ∞)`. -/
theorem strictAntiOn_signalVarianceG_Ici :
    StrictAntiOn signalVarianceG (Set.Ici signalVarianceGPeak) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici signalVarianceGPeak)
    continuous_signalVarianceG.continuousOn fun α hα ↦ ?_
  rw [interior_Ici] at hα
  have hα_pos : 0 < α := signalVarianceGPeak_pos.trans hα
  rw [(hasDerivAt_signalVarianceG hα_pos).deriv]
  exact div_neg_of_neg_of_pos (signalVarianceGPeak_spec.neg_on_Ioi α hα)
    (mul_pos (mul_pos zero_lt_two (pow_pos hα_pos 3)) (Real.exp_pos (2 * α)))

/-- Strict global maximum property on `[0, ∞)`: `signalVarianceG α < signalVarianceGMax` for every
`α ≥ 0` with `α ≠ signalVarianceGPeak`. -/
theorem signalVarianceG_lt_signalVarianceGMax_of_ne {α : ℝ} (hα : 0 ≤ α)
    (hne : α ≠ signalVarianceGPeak) :
    signalVarianceG α < signalVarianceGMax := by
  rw [signalVarianceGMax_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_signalVarianceG_Icc ⟨hα, hlt.le⟩
      ⟨signalVarianceGPeak_pos.le, le_rfl⟩ hlt
  · exact strictAntiOn_signalVarianceG_Ici (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hgt.le) hgt

/-- Global upper bound `signalVarianceG α ≤ signalVarianceGMax` for all `α ≥ 0`. -/
theorem signalVarianceG_le_signalVarianceGMax {α : ℝ} (hα : 0 ≤ α) :
    signalVarianceG α ≤ signalVarianceGMax := by
  by_cases hne : α = signalVarianceGPeak
  · rw [hne, signalVarianceGMax_def]
  · exact (signalVarianceG_lt_signalVarianceGMax_of_ne hα hne).le

/-- Quantitative lower bound `3 / 50 < signalVarianceGMax`. -/
theorem signalVarianceGMax_gt_three_fiftieths : (3 : ℝ) / 50 < signalVarianceGMax := by
  have h3_lt_max : signalVarianceG 3 < signalVarianceGMax :=
    signalVarianceG_lt_signalVarianceGMax_of_ne (by norm_num)
      signalVarianceGPeak_mem_Ioo.1.ne
  refine lt_trans ?_ h3_lt_max
  let u : ℝ := Real.exp (-3)
  have he3_lt : Real.exp 3 < 27 := by
    have hpow : Real.exp 1 ^ 3 < (3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
    have hexp3 : Real.exp 1 ^ 3 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [show (3 : ℝ) ^ 3 = 27 by norm_num]
  have hu_eq : u = (Real.exp 3)⁻¹ := Real.exp_neg 3
  have hu_lt : u < 1 / 8 := by
    rw [hu_eq, one_div]
    exact inv_strictAnti₀ (by norm_num) eight_lt_exp_three
  have hu_gt : 1 / 27 < u := by
    rw [hu_eq, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 3) he3_lt
  have hg3 : signalVarianceG 3 = (1 + 4 * u - 5 * u ^ 2) / 18 := by
    rw [signalVarianceG_of_ne_zero (by norm_num)]
    have he6 : Real.exp (-2 * (3 : ℝ)) = u ^ 2 := by
      dsimp only [u]
      rw [show -2 * (3 : ℝ) = -3 + -3 by norm_num, Real.exp_add, sq]
    rw [he6]
    dsimp only [u]
    ring
  rw [hg3]
  have hprod : 0 < (u - 1 / 27) * (1 / 8 - u) := mul_pos (by linarith) (by linarith)
  nlinarith

/-- Quantitative upper bound `signalVarianceGMax < 1 / 8`. -/
theorem signalVarianceGMax_lt_one_eighth : signalVarianceGMax < 1 / 8 := by
  let α := signalVarianceGPeak
  have hIoo : α ∈ Set.Ioo 3 4 := signalVarianceGPeak_mem_Ioo
  have hα_pos : 0 < α := by linarith [hIoo.1]
  rw [signalVarianceGMax_def, signalVarianceG_of_ne_zero hα_pos.ne']
  have h1 : (1 - Real.exp (-2 * α)) / (2 * α) < 1 / 6 := by
    have ha : (1 - Real.exp (-2 * α)) / (2 * α) < 1 / (2 * α) := by
      have hexp : 0 < Real.exp (-2 * α) / (2 * α) := div_pos (Real.exp_pos _) (by positivity)
      rw [sub_div]
      linarith
    have hb : 1 / (2 * α) < 1 / 6 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith [hIoo.1])
    exact ha.trans hb
  have he_neg_α : Real.exp (-α) < 1 / 8 := by
    calc
      Real.exp (-α) < Real.exp (-3) := Real.exp_lt_exp.mpr (by linarith [hIoo.1])
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ < 1 / 8 := by rw [one_div]; exact inv_strictAnti₀ (by norm_num) eight_lt_exp_three
  have h2 : (7 / 32 : ℝ) < (1 - Real.exp (-α)) / α := by
    have hnum : (7 / 8 : ℝ) < 1 - Real.exp (-α) := by linarith
    calc
      (7 / 32 : ℝ) = (7 / 8) / 4 := by norm_num
      _ < (7 / 8) / α := div_lt_div_of_pos_left (by norm_num) hα_pos hIoo.2
      _ < (1 - Real.exp (-α)) / α := div_lt_div_of_pos_right hnum hα_pos
  have h2_sq : (49 / 1024 : ℝ) < ((1 - Real.exp (-α)) / α) ^ 2 := by
    have hsq := pow_lt_pow_left₀ h2 (by norm_num) (two_ne_zero)
    linarith [show (7 / 32 : ℝ) ^ 2 = 49 / 1024 by norm_num]
  linarith

end Papers.arxiv_2511_14931

end
