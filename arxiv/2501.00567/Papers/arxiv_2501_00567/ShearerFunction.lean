module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anders Martinsson, Raphael Steiner, "Local
   Shearer bound", arXiv:2501.00567, https://arxiv.org/abs/2501.00567. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anders Martinsson and Raphael Steiner,
"Local Shearer bound", arXiv:2501.00567 (v1), https://arxiv.org/abs/2501.00567.
Original paper copyright (c) 2024 Anders Martinsson and Raphael Steiner, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2501_00567/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shearer's Function and Analytic Estimates

This module defines Shearer's function $f : \mathbb{R} \to \mathbb{R}$, extending the classical
formula
$$f(x) = \frac{(1 - x) + x \ln x}{(x - 1)^2}$$
continuously across $x = 0$ and $x = 1$ (and constantly as $1$ for $x \le 0$), establishes its
integral representation
$$f(x) = \int_0^1 \frac{s}{s + (1 - s) x}\,ds \qquad (x \ge 0),$$
and proves all analytic properties and perturbation estimates required for the weighted local
Shearer bound and its fractional-coloring corollaries.

## Main declarations

* `Papers.arxiv_2501_00567.shearerFunc`, `Papers.arxiv_2501_00567.shearerFunc_def`,
  `Papers.arxiv_2501_00567.shearerFunc_zero`,
  `Papers.arxiv_2501_00567.shearerFunc_of_nonpos`,
  `Papers.arxiv_2501_00567.shearerFunc_one`,
  `Papers.arxiv_2501_00567.shearerFunc_of_pos_of_ne_one`:
  definition and pointwise values of Shearer's function.
* `Papers.arxiv_2501_00567.shearerFunc_eq_integral`: integral representation on $[0, \infty)$.
* `Papers.arxiv_2501_00567.shearerFunc_pos`, `Papers.arxiv_2501_00567.shearerFunc_nonneg`,
  `Papers.arxiv_2501_00567.shearerFunc_le_one`,
  `Papers.arxiv_2501_00567.shearerFunc_mem_Ioc`,
  `Papers.arxiv_2501_00567.continuousOn_shearerFunc`,
  `Papers.arxiv_2501_00567.continuous_shearerFunc`,
  `Papers.arxiv_2501_00567.eq_shearerFunc_of_continuousOn`: range in $(0, 1]$, global
  continuity, and uniqueness of the continuous extension from $[0, \infty) \setminus \{0, 1\}$
  to $[0, \infty)$.
* `Papers.arxiv_2501_00567.strictAntiOn_shearerFunc`,
  `Papers.arxiv_2501_00567.antitoneOn_shearerFunc`,
  `Papers.arxiv_2501_00567.convexOn_shearerFunc`: strict decrease and convexity on $[0, \infty)$.
* `Papers.arxiv_2501_00567.hasDerivAt_shearerFunc_integral`,
  `Papers.arxiv_2501_00567.differentiableAt_shearerFunc`,
  `Papers.arxiv_2501_00567.contDiffOn_shearerFunc`,
  `Papers.arxiv_2501_00567.deriv_shearerFunc_neg`,
  `Papers.arxiv_2501_00567.shearerFunc_ode`,
  `Papers.arxiv_2501_00567.abs_mul_deriv_shearerFunc_le_quarter`,
  `Papers.arxiv_2501_00567.abs_mul_deriv_shearerFunc_lt_one`,
  `Papers.arxiv_2501_00567.shearerFunc_ge_add_deriv_mul`: continuous differentiability on
  $(0, \infty)$, the differential equation $x(x - 1)f'(x) + (x + 1)f(x) = 1$, derivative bounds
  $|xf'(x)| \le 1/4 < 1$, and the supporting-line inequality.
* `Papers.arxiv_2501_00567.tendsto_shearerFunc_div_log_div`,
  `Papers.arxiv_2501_00567.tendsto_inv_shearerFunc_div_div_log`: asymptotic equivalence
  $f(x) \sim (\ln x)/x$ as $x \to \infty$.
* `Papers.arxiv_2501_00567.exp_le_one_add_add_two_sq`,
  `Papers.arxiv_2501_00567.shearerFunc_mul_exp_ge`,
  `Papers.arxiv_2501_00567.shearerFunc_step_lower_bound`: quadratic exponential bound and
  inductive perturbation lower bounds.

## Source correspondence

* `arXiv:2501.00567v1`, Section 2 (`\label{sec:proof}`, `main.tex` lines 179–188): definition and
  fundamental properties of $f$.
* `arXiv:2501.00567v1`, Section 2 (`\label{thm:aux}` proof, `main.tex` lines 277–296): quadratic
  exponential estimate, multiplicative perturbation bound, and ODE cancellation step.

## Formalization Notes

* In `arXiv:2501.00567v1`, Section 2 (`main.tex` lines 286–287), the displayed inequality drops
  the cross-term $-\varepsilon(w(v) + w(N_G(v)))(x z f'(x) - 2\varepsilon^2)$ by marking
  $x z f'(x) - 2\varepsilon^2 < 0$. When $w(N_G(v)) > w(v)$ (so $x > 1$), one has
  $z = \varepsilon(w(v) - w(N_G(v))) < 0$ while $f'(x) < 0$, making $x z f'(x) > 0$; for small
  $\varepsilon > 0$ this makes $x z f'(x) - 2\varepsilon^2 > 0$, reversing that step. Using
  $|x f'(x)| < 1$ and $|z| \le \varepsilon$, the cross-term has magnitude at most $\varepsilon^2$
  (after accounting for $-2\varepsilon(w(v) + w(N_G(v)))\varepsilon^2 \le 0$), so replacing
  $-2\varepsilon^2$ by $-3\varepsilon^2$ in `Papers.arxiv_2501_00567.shearerFunc_step_lower_bound`
  yields a valid unconditional lower bound for all $w_v > 0$ and $w_N \ge 0$ with $w_v + w_N \le 1$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2501_00567

/-! ### Definition and basic values -/

/-- Shearer's function $f : \mathbb{R} \to \mathbb{R}$, equal to $1$ on $(-\infty, 0]$, $1/2$ at
$1$, and $((1 - x) + x \ln x) / (x - 1)^2$ for $x > 0$ with $x \ne 1$. -/
noncomputable def shearerFunc (x : ℝ) : ℝ :=
  if x ≤ 0 then 1
  else if x = 1 then 1 / 2
  else ((1 - x) + x * Real.log x) / (x - 1) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2501_00567.shearerFunc`. -/
theorem shearerFunc_def (x : ℝ) :
    shearerFunc x =
      if x ≤ 0 then 1
      else if x = 1 then 1 / 2
      else ((1 - x) + x * Real.log x) / (x - 1) ^ 2 :=
  rfl

@[simp, grind =]
theorem shearerFunc_zero : shearerFunc 0 = 1 := by
  simp [shearerFunc_def]

/-- For every $x \le 0$, `shearerFunc x` equals $1$. -/
theorem shearerFunc_of_nonpos {x : ℝ} (hx : x ≤ 0) : shearerFunc x = 1 := by
  simp [shearerFunc_def, hx]

@[simp, grind =]
theorem shearerFunc_one : shearerFunc 1 = 1 / 2 := by
  simp [shearerFunc_def]

/-- For $x > 0$ with $x \ne 1$, `shearerFunc x` is given by $((1 - x) + x \ln x) / (x - 1)^2$. -/
theorem shearerFunc_of_pos_of_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    shearerFunc x = ((1 - x) + x * Real.log x) / (x - 1) ^ 2 := by
  have hnotle : ¬ x ≤ 0 := not_le.mpr hx
  simp [shearerFunc_def, hnotle, hx1]

/-! ### Integral representation -/

private lemma shearerDenom_pos_of_pos {x s : ℝ} (hx : 0 < x) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < s + (1 - s) * x := by
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · simpa using hx
  · have h1s : 0 ≤ (1 - s) * x := mul_nonneg (sub_nonneg.mpr hs.2) hx.le
    linarith

private lemma shearerDenom_pos_of_nonneg {x s : ℝ} (hx : 0 ≤ x) (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 < s + (1 - s) * x := by
  have h1s : 0 ≤ (1 - s) * x := mul_nonneg (sub_nonneg.mpr hs.2) hx
  linarith [hs.1]

private lemma continuousOn_shearerIntegrand {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun s : ℝ ↦ s / (s + (1 - s) * x)) (Icc 0 1) := by
  refine continuousOn_id.div ?_ (fun s hs ↦ (shearerDenom_pos_of_pos hx hs).ne')
  fun_prop

private lemma intervalIntegrable_shearerIntegrand {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun s : ℝ ↦ s / (s + (1 - s) * x)) volume 0 1 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · refine (intervalIntegrable_const (c := (1 : ℝ))).congr ?_
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    simp [hs.1.ne']
  · exact (continuousOn_shearerIntegrand hx_pos).intervalIntegrable_of_Icc zero_le_one

/-- For every $x \ge 0$, Shearer's function admits the integral representation
`shearerFunc x = ∫ s in (0 : ℝ)..1, s / (s + (1 - s) * x)`. -/
theorem shearerFunc_eq_integral {x : ℝ} (hx : 0 ≤ x) :
    shearerFunc x = ∫ s in (0 : ℝ)..1, s / (s + (1 - s) * x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [shearerFunc_zero]
    have hcongr : ∫ s in (0 : ℝ)..1, s / (s + (1 - s) * 0) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
      rw [uIoc_of_le zero_le_one] at hs
      simp [hs.1.ne']
    rw [hcongr]
    simp
  · by_cases hx1 : x = 1
    · subst hx1
      rw [shearerFunc_one]
      have hcongr : ∫ s in (0 : ℝ)..1, s / (s + (1 - s) * 1) = ∫ s in (0 : ℝ)..1, s := by
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        ring
      rw [hcongr]
      have hderiv_id : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) s s := by
        intro s _
        exact ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_id
        continuousOn_id.intervalIntegrable]
      norm_num
    · rw [shearerFunc_of_pos_of_ne_one hx_pos hx1]
      let F : ℝ → ℝ := fun s ↦
        ((s + (1 - s) * x) - x * Real.log (s + (1 - s) * x)) / (1 - x) ^ 2
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt F (s / (s + (1 - s) * x)) s := by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        have hu_pos : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx_pos hs
        have hu_deriv : HasDerivAt (fun t : ℝ ↦ t + (1 - t) * x) (1 - x) s :=
          ((hasDerivAt_id s).add
            (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const x)).congr_deriv
            (by ring)
        have hlog_deriv :
            HasDerivAt (fun t : ℝ ↦ Real.log (t + (1 - t) * x))
              ((1 - x) / (s + (1 - s) * x)) s :=
          hu_deriv.log hu_pos.ne'
        have hnum_deriv :
            HasDerivAt (fun t : ℝ ↦ (t + (1 - t) * x) - x * Real.log (t + (1 - t) * x))
              ((1 - x) - x * ((1 - x) / (s + (1 - s) * x))) s :=
          hu_deriv.sub (hlog_deriv.const_mul x)
        have hF_deriv := hnum_deriv.div_const ((1 - x) ^ 2)
        refine hF_deriv.congr_deriv ?_
        have hu_ne : s + (1 - s) * x ≠ 0 := hu_pos.ne'
        rw [div_eq_div_iff (pow_ne_zero 2 h1x) hu_ne]
        calc
          ((1 - x) - x * ((1 - x) / (s + (1 - s) * x))) * (s + (1 - s) * x)
            = (1 - x) * (s + (1 - s) * x) -
                x * (((1 - x) / (s + (1 - s) * x)) * (s + (1 - s) * x)) := by ring
          _ = (1 - x) * (s + (1 - s) * x) - x * (1 - x) := by rw [div_mul_cancel₀ _ hu_ne]
          _ = s * (1 - x) ^ 2 := by ring
      have hint := intervalIntegrable_shearerIntegrand hx
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [F, sub_zero, one_mul, zero_add, sub_self, zero_mul, add_zero, Real.log_one,
        mul_zero]
      ring

/-! ### Range, continuity, and unique continuous extension -/

/-- Shearer's function is strictly positive everywhere on $\mathbb{R}$. -/
theorem shearerFunc_pos (x : ℝ) : 0 < shearerFunc x := by
  by_cases hx : x ≤ 0
  · rw [shearerFunc_of_nonpos hx]
    exact zero_lt_one
  · push Not at hx
    rw [shearerFunc_eq_integral hx.le]
    refine intervalIntegral.integral_pos zero_lt_one (continuousOn_shearerIntegrand hx) ?_ ?_
    · intro s hs
      exact div_nonneg hs.1.le (shearerDenom_pos_of_pos hx ⟨hs.1.le, hs.2⟩).le
    · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      norm_num

/-- Shearer's function is nonnegative everywhere on $\mathbb{R}$. -/
theorem shearerFunc_nonneg (x : ℝ) : 0 ≤ shearerFunc x :=
  (shearerFunc_pos x).le

/-- Shearer's function is bounded above by $1$ everywhere on $\mathbb{R}$. -/
theorem shearerFunc_le_one (x : ℝ) : shearerFunc x ≤ 1 := by
  by_cases hx : x ≤ 0
  · rw [shearerFunc_of_nonpos hx]
  · push Not at hx
    calc
      shearerFunc x = ∫ s in (0 : ℝ)..1, s / (s + (1 - s) * x) :=
        shearerFunc_eq_integral hx.le
      _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (intervalIntegrable_shearerIntegrand hx.le) intervalIntegrable_const fun s hs ↦ ?_
        have hden : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx hs
        rw [div_le_one hden]
        have h1s : 0 ≤ (1 - s) * x := mul_nonneg (sub_nonneg.mpr hs.2) hx.le
        linarith
      _ = 1 := by simp

/-- For every $x \in \mathbb{R}$, `shearerFunc x` lies in $(0, 1]$. -/
theorem shearerFunc_mem_Ioc (x : ℝ) : shearerFunc x ∈ Set.Ioc 0 1 :=
  ⟨shearerFunc_pos x, shearerFunc_le_one x⟩

/-- Shearer's function is continuous on $[0, \infty)$. -/
theorem continuousOn_shearerFunc : ContinuousOn shearerFunc (Set.Ici 0) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hdom : ContinuousOn (fun x : ℝ ↦ ∫ s, s / (s + (1 - s) * x) ∂μ) (Ici 0) := by
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
    · intro x hx
      have hint := intervalIntegrable_shearerIntegrand hx
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
      exact hint.aestronglyMeasurable
    · intro x hx
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
      have hden : 0 < s + (1 - s) * x := shearerDenom_pos_of_nonneg hx hs
      have hnonneg : 0 ≤ s / (s + (1 - s) * x) := div_nonneg hs.1.le hden.le
      rw [Real.norm_of_nonneg hnonneg, div_le_one hden]
      have h1s : 0 ≤ (1 - s) * x := mul_nonneg (sub_nonneg.mpr hs.2) hx
      linarith
    · exact integrableOn_const (hs := by simp)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦ ?_)
      refine continuousOn_const.div ?_ (fun x hx ↦ (shearerDenom_pos_of_nonneg hx hs).ne')
      fun_prop
  refine hdom.congr fun x hx ↦ ?_
  rw [shearerFunc_eq_integral hx, intervalIntegral.integral_of_le zero_le_one]

/-- Shearer's function is continuous on all of $\mathbb{R}$. -/
theorem continuous_shearerFunc : Continuous shearerFunc := by
  have heq : shearerFunc = fun x : ℝ ↦ shearerFunc (max x 0) := by
    ext x
    by_cases hx : x ≤ 0
    · rw [max_eq_right hx, shearerFunc_of_nonpos hx, shearerFunc_zero]
    · push Not at hx
      rw [max_eq_left hx.le]
  rw [heq]
  exact continuousOn_shearerFunc.comp_continuous (continuous_id.max continuous_const)
    fun x ↦ le_max_right x 0

/-- `shearerFunc` is the unique continuous function on $[0, \infty)$ agreeing with
$x \mapsto ((1 - x) + x \ln x) / (x - 1)^2$ on $[0, \infty) \setminus \{0, 1\}$. -/
theorem eq_shearerFunc_of_continuousOn {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (hval : ∀ x ∈ Set.Ici (0 : ℝ) \ ({0, 1} : Set ℝ),
      g x = ((1 - x) + x * Real.log x) / (x - 1) ^ 2)
    {x : ℝ} (hx : 0 ≤ x) : g x = shearerFunc x := by
  have heq_on : ∀ y ∈ Set.Ici (0 : ℝ) \ ({0, 1} : Set ℝ), g y = shearerFunc y := by
    intro y hy
    have hy0 : y ≠ 0 := fun h ↦ hy.2 (by simp [h])
    have hy1 : y ≠ 1 := fun h ↦ hy.2 (by simp [h])
    have hy_pos : 0 < y := lt_of_le_of_ne hy.1 hy0.symm
    rw [hval y hy, shearerFunc_of_pos_of_ne_one hy_pos hy1]
  by_cases hx0 : x = 0
  · subst hx0
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    have hu_mem : ∀ n, u n ∈ Set.Ici (0 : ℝ) \ ({0, 1} : Set ℝ) := by
      intro n
      have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hu_pos : 0 < u n := div_pos zero_lt_one hn
      have hu_lt_one : u n < 1 := (div_lt_one hn).mpr hn1
      refine ⟨hu_pos.le, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hu_pos.ne', hu_lt_one.ne⟩
    have hu_tendsto : Tendsto u atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        |>.congr fun n ↦ by simp [u]; ring_nf
    have hu_nhds : Tendsto u atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
        (Eventually.of_forall fun n ↦ (hu_mem n).1)
    have hg_lim := (hg 0 le_rfl).tendsto.comp hu_nhds
    have hf_lim := (continuousOn_shearerFunc 0 le_rfl).tendsto.comp hu_nhds
    have hg_eq_f : g ∘ u = shearerFunc ∘ u := funext fun n ↦ heq_on (u n) (hu_mem n)
    rw [hg_eq_f] at hg_lim
    exact tendsto_nhds_unique hg_lim hf_lim
  · by_cases hx1 : x = 1
    · subst hx1
      let u : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
      have hu_mem : ∀ n, u n ∈ Set.Ici (0 : ℝ) \ ({0, 1} : Set ℝ) := by
        intro n
        have hn_den : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn_den
        have hu_gt_one : 1 < u n := by dsimp [u]; linarith
        have hu_pos : 0 < u n := zero_lt_one.trans hu_gt_one
        refine ⟨hu_pos.le, ?_⟩
        simp only [mem_insert_iff, mem_singleton_iff, not_or]
        exact ⟨hu_pos.ne', hu_gt_one.ne'⟩
      have hu_tendsto : Tendsto u atTop (𝓝 1) := by
        rw [← add_zero (1 : ℝ)]
        exact tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      have hu_nhds : Tendsto u atTop (𝓝[Ici 0] 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto
          (Eventually.of_forall fun n ↦ (hu_mem n).1)
      have hg_lim := (hg 1 zero_le_one).tendsto.comp hu_nhds
      have hf_lim := (continuousOn_shearerFunc 1 zero_le_one).tendsto.comp hu_nhds
      have hg_eq_f : g ∘ u = shearerFunc ∘ u := funext fun n ↦ heq_on (u n) (hu_mem n)
      rw [hg_eq_f] at hg_lim
      exact tendsto_nhds_unique hg_lim hf_lim
    · exact heq_on x ⟨hx, by simp [hx0, hx1]⟩

/-! ### Convexity and strict monotone decrease -/

private lemma strictAntiOn_shearerFunc_Ioi : StrictAntiOn shearerFunc (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rw [shearerFunc_eq_integral hx'.le, shearerFunc_eq_integral hy'.le]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_shearerIntegrand hy') (continuousOn_shearerIntegrand hx') ?_ ?_
  · intro s hs
    have hux : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx' ⟨hs.1.le, hs.2⟩
    have huy : 0 < s + (1 - s) * y := shearerDenom_pos_of_pos hy' ⟨hs.1.le, hs.2⟩
    have hle : s + (1 - s) * x ≤ s + (1 - s) * y := by
      nlinarith [hs.2]
    exact div_le_div_of_nonneg_left hs.1.le hux hle
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have hux : 0 < (1 / 2 : ℝ) + (1 - 1 / 2) * x := by linarith
    have huy : 0 < (1 / 2 : ℝ) + (1 - 1 / 2) * y := by linarith
    exact div_lt_div_of_pos_left (by norm_num) hux (by linarith)

/-- Shearer's function is strictly monotonically decreasing on $[0, \infty)$. -/
theorem strictAntiOn_shearerFunc : StrictAntiOn shearerFunc (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hy_pos : 0 < y := hxy
    have hmid_pos : 0 < y / 2 := half_pos hy_pos
    have hlt : shearerFunc y < shearerFunc (y / 2) :=
      strictAntiOn_shearerFunc_Ioi hmid_pos hy_pos (half_lt_self hy_pos)
    exact hlt.trans_le ((shearerFunc_le_one (y / 2)).trans_eq shearerFunc_zero.symm)
  · exact strictAntiOn_shearerFunc_Ioi hx_pos (hx_pos.trans hxy) hxy

/-- Shearer's function is monotonically nonincreasing on $[0, \infty)$. -/
theorem antitoneOn_shearerFunc : AntitoneOn shearerFunc (Set.Ici 0) :=
  strictAntiOn_shearerFunc.antitoneOn

/-- Shearer's function is convex on $[0, \infty)$. -/
theorem convexOn_shearerFunc : ConvexOn ℝ (Set.Ici 0) shearerFunc := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcomb : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  change shearerFunc (a * x + b * y) ≤ a * shearerFunc x + b * shearerFunc y
  rw [shearerFunc_eq_integral hcomb, shearerFunc_eq_integral hx, shearerFunc_eq_integral hy,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((intervalIntegrable_shearerIntegrand hx).const_mul a)
      ((intervalIntegrable_shearerIntegrand hy).const_mul b)]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_shearerIntegrand hcomb))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (((intervalIntegrable_shearerIntegrand hx).const_mul a).add
        ((intervalIntegrable_shearerIntegrand hy).const_mul b)))
    measurableSet_Ioc fun s hs ↦ ?_
  have hux : 0 < s + (1 - s) * x := shearerDenom_pos_of_nonneg hx hs
  have huy : 0 < s + (1 - s) * y := shearerDenom_pos_of_nonneg hy hs
  have hucomb : 0 < s + (1 - s) * (a * x + b * y) := shearerDenom_pos_of_nonneg hcomb hs
  have hcomb_eq : s + (1 - s) * (a * x + b * y) =
      a * (s + (1 - s) * x) + b * (s + (1 - s) * y) := by
    calc
      s + (1 - s) * (a * x + b * y) = (a + b) * s + (1 - s) * (a * x + b * y) := by
        rw [hab, one_mul]
      _ = a * (s + (1 - s) * x) + b * (s + (1 - s) * y) := by ring
  suffices hdiff : 0 ≤ a * (s / (s + (1 - s) * x)) + b * (s / (s + (1 - s) * y)) -
      s / (s + (1 - s) * (a * x + b * y)) by linarith
  have hident : a * (s / (s + (1 - s) * x)) + b * (s / (s + (1 - s) * y)) -
      s / (s + (1 - s) * (a * x + b * y)) =
      s * a * b * ((s + (1 - s) * x) - (s + (1 - s) * y)) ^ 2 /
        ((s + (1 - s) * x) * (s + (1 - s) * y) * (s + (1 - s) * (a * x + b * y))) := by
    have hux_ne := hux.ne'
    have huy_ne := huy.ne'
    have hucomb_ne := hucomb.ne'
    field_simp [hux_ne, huy_ne, hucomb_ne]
    rw [hcomb_eq, eq_sub_of_add_eq' hab]
    ring
  rw [hident]
  have hs_pos : 0 ≤ s := hs.1.le
  positivity

/-! ### Continuous differentiability, differential equation, and derivative bounds -/

private lemma continuousOn_shearerDerivIntegrand {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun s : ℝ ↦ s * (1 - s) / (s + (1 - s) * x) ^ 2) (Icc 0 1) := by
  refine (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div ?_ ?_
  · exact ((continuousOn_id.add
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)).pow 2)
  · intro s hs
    exact pow_ne_zero 2 (shearerDenom_pos_of_pos hx hs).ne'

private lemma intervalIntegrable_shearerDerivIntegrand {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun s : ℝ ↦ s * (1 - s) / (s + (1 - s) * x) ^ 2) volume 0 1 :=
  (continuousOn_shearerDerivIntegrand hx).intervalIntegrable_of_Icc zero_le_one

/-- For every $x > 0$, `shearerFunc` is differentiable at $x$ with derivative
$- \int_0^1 \frac{s(1 - s)}{(s + (1 - s)x)^2}\,ds$. -/
theorem hasDerivAt_shearerFunc_integral {x : ℝ} (hx : 0 < x) :
    HasDerivAt shearerFunc (-∫ s in (0 : ℝ)..1, s * (1 - s) / (s + (1 - s) * x) ^ 2) x := by
  let F : ℝ → ℝ → ℝ := fun y s ↦ s / (s + (1 - s) * y)
  let F' : ℝ → ℝ → ℝ := fun y s ↦ -(s * (1 - s) / (s + (1 - s) * y) ^ 2)
  let c : ℝ := min 1 (x / 2)
  have hc : 0 < c := lt_min zero_lt_one (half_pos hx)
  let U : Set ℝ := Metric.ball x (x / 2)
  have hU_nhds : U ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hx)
  have hy_ge : ∀ y ∈ U, x / 2 ≤ y := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    linarith
  have hden_ge : ∀ y ∈ U, ∀ s ∈ Ioc (0 : ℝ) 1, c ≤ s + (1 - s) * y := by
    intro y hy s hs
    have hy' : x / 2 ≤ y := hy_ge y hy
    have hc1 : c ≤ 1 := min_le_left 1 (x / 2)
    have hc2 : c ≤ x / 2 := min_le_right 1 (x / 2)
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    nlinarith [hs.1]
  have hparam :=
    intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ ↦ 1 / c ^ 2) (s := U) (x₀ := x) (μ := volume) (a := 0) (b := 1)
      hU_nhds ?_ ?_ ?_ ?_ ?_ ?_
  · have hneg : ∫ s in (0 : ℝ)..1, F' x s =
        -∫ s in (0 : ℝ)..1, s * (1 - s) / (s + (1 - s) * x) ^ 2 := by
      simp only [F', intervalIntegral.integral_neg]
    rw [hneg] at hparam
    refine hparam.2.congr_of_eventuallyEq ?_
    filter_upwards [hU_nhds] with y hy
    exact shearerFunc_eq_integral (by linarith [hy_ge y hy, hx])
  · filter_upwards [hU_nhds] with y hy
    have hint := intervalIntegrable_shearerIntegrand (x := y) (by linarith [hy_ge y hy, hx])
    rw [intervalIntegrable_iff] at hint
    exact hint.aestronglyMeasurable
  · exact intervalIntegrable_shearerIntegrand hx.le
  · have hint := (intervalIntegrable_shearerDerivIntegrand hx).neg
    rw [intervalIntegrable_iff] at hint
    exact hint.aestronglyMeasurable
  · refine ae_of_all _ fun s hs y hy ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hden_c : c ≤ s + (1 - s) * y := hden_ge y hy s hs
    have hden_pos : 0 < s + (1 - s) * y := lt_of_lt_of_le hc hden_c
    have hs1 : s * (1 - s) ≤ 1 := by nlinarith [hs.1, hs.2]
    have hs0 : 0 ≤ s * (1 - s) := mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)
    simp only [F', norm_neg, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs0 (sq_nonneg _))]
    calc
      s * (1 - s) / (s + (1 - s) * y) ^ 2 ≤ 1 / (s + (1 - s) * y) ^ 2 :=
        div_le_div_of_nonneg_right hs1 (sq_nonneg _)
      _ ≤ 1 / c ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hden_c 2)
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun s hs y hy ↦ ?_
    rw [uIoc_of_le zero_le_one] at hs
    have hden_pos : 0 < s + (1 - s) * y := lt_of_lt_of_le hc (hden_ge y hy s hs)
    have hlin : HasDerivAt (fun z : ℝ ↦ s + (1 - s) * z) (1 - s) y :=
      ((hasDerivAt_const y s).add ((hasDerivAt_id y).const_mul (1 - s))).congr_deriv (by ring)
    have hquot := (hasDerivAt_const y s).div hlin hden_pos.ne'
    refine hquot.congr_deriv ?_
    simp only [F']
    ring

/-- Shearer's function is differentiable at every $x > 0$. -/
theorem differentiableAt_shearerFunc {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ shearerFunc x :=
  (hasDerivAt_shearerFunc_integral hx).differentiableAt

/-- Shearer's function is continuously differentiable ($C^1$) on $(0, \infty)$. -/
theorem contDiffOn_shearerFunc : ContDiffOn ℝ 1 shearerFunc (Set.Ioi 0) := by
  let f : ℝ → ℝ → ℝ := fun x s ↦ s / (s + (1 - s) * x)
  have hf : ContDiffOn ℝ 1 f.uncurry (Set.Ioi (0 : ℝ) ×ˢ [[(0 : ℝ), 1]]) := by
    rw [uIcc_of_le zero_le_one]
    refine contDiffOn_snd.div ?_ ?_
    · exact contDiffOn_snd.add ((contDiffOn_const.sub contDiffOn_snd).mul contDiffOn_fst)
    · rintro ⟨x, s⟩ ⟨hx, hs⟩
      exact (shearerDenom_pos_of_pos hx hs).ne'
  have hint : ContDiffOn ℝ 1 (fun x ↦ ∫ s in (0 : ℝ)..1, f x s) (Set.Ioi 0) :=
    hf.parametric_intervalIntegral isOpen_Ioi
  exact hint.congr fun x hx ↦ shearerFunc_eq_integral (le_of_lt hx)

/-- The derivative of Shearer's function is strictly negative on $(0, \infty)$. -/
theorem deriv_shearerFunc_neg {x : ℝ} (hx : 0 < x) : deriv shearerFunc x < 0 := by
  rw [(hasDerivAt_shearerFunc_integral hx).deriv, neg_lt_zero]
  refine intervalIntegral.integral_pos zero_lt_one (continuousOn_shearerDerivIntegrand hx) ?_ ?_
  · intro s hs
    exact div_nonneg (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2)) (sq_nonneg _)
  · refine ⟨1 / 2, by norm_num, ?_⟩
    have hden : 0 < (1 / 2 : ℝ) + (1 - 1 / 2) * x := by linarith
    positivity

/-- For every $x > 0$, Shearer's function satisfies the first-order linear differential equation
$x(x - 1) f'(x) + (x + 1) f(x) = 1$. -/
theorem shearerFunc_ode {x : ℝ} (hx : 0 < x) :
    x * (x - 1) * deriv shearerFunc x + (x + 1) * shearerFunc x = 1 := by
  rw [(hasDerivAt_shearerFunc_integral hx).deriv, shearerFunc_eq_integral hx.le]
  have hmul1 : x * (x - 1) * (-∫ s in (0 : ℝ)..1, s * (1 - s) / (s + (1 - s) * x) ^ 2) =
      ∫ s in (0 : ℝ)..1, -(x * (x - 1)) * (s * (1 - s) / (s + (1 - s) * x) ^ 2) := by
    rw [mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
  have hmul2 : (x + 1) * (∫ s in (0 : ℝ)..1, s / (s + (1 - s) * x)) =
      ∫ s in (0 : ℝ)..1, (x + 1) * (s / (s + (1 - s) * x)) :=
    (intervalIntegral.integral_const_mul (x + 1) _).symm
  rw [hmul1, hmul2, ← intervalIntegral.integral_add
    ((intervalIntegrable_shearerDerivIntegrand hx).const_mul (-(x * (x - 1))))
    ((intervalIntegrable_shearerIntegrand hx.le).const_mul (x + 1))]
  let G : ℝ → ℝ := fun s ↦ s ^ 2 / (s + (1 - s) * x)
  have hG_deriv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G
        (-(x * (x - 1)) * (s * (1 - s) / (s + (1 - s) * x) ^ 2) +
          (x + 1) * (s / (s + (1 - s) * x))) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    have hu_pos : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx hs
    have hs2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s :=
      (hasDerivAt_pow 2 s).congr_deriv (by ring)
    have hu : HasDerivAt (fun t : ℝ ↦ t + (1 - t) * x) (1 - x) s :=
      ((hasDerivAt_id s).add
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const x)).congr_deriv (by ring)
    refine (hs2.div hu hu_pos.ne').congr_deriv ?_
    have hu_ne := hu_pos.ne'
    field_simp [hu_ne]
    ring
  have hint := ((intervalIntegrable_shearerDerivIntegrand hx).const_mul (-(x * (x - 1)))).add
    ((intervalIntegrable_shearerIntegrand hx.le).const_mul (x + 1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint]
  simp [G]

/-- For every $x > 0$, $|x f'(x)| \le 1 / 4$. -/
theorem abs_mul_deriv_shearerFunc_le_quarter {x : ℝ} (hx : 0 < x) :
    |x * deriv shearerFunc x| ≤ 1 / 4 := by
  rw [(hasDerivAt_shearerFunc_integral hx).deriv, mul_neg, abs_neg,
    ← intervalIntegral.integral_const_mul]
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, x * (s * (1 - s) / (s + (1 - s) * x) ^ 2) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    exact mul_nonneg hx.le
      (div_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg _))
  rw [abs_of_nonneg hnonneg]
  have hq : (1 / 4 : ℝ) = ∫ _ in (0 : ℝ)..1, (1 / 4 : ℝ) := by simp
  rw [hq]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrable_shearerDerivIntegrand hx).const_mul x) intervalIntegrable_const
    fun s hs ↦ ?_
  have hu_pos : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx hs
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hu_pos)]
  have hsq : 0 ≤ (s - (1 - s) * x) ^ 2 := sq_nonneg _
  linarith

/-- For every $x > 0$, $|x f'(x)| < 1$. -/
theorem abs_mul_deriv_shearerFunc_lt_one {x : ℝ} (hx : 0 < x) :
    |x * deriv shearerFunc x| < 1 := by
  linarith [abs_mul_deriv_shearerFunc_le_quarter hx]

/-- Supporting-line inequality for Shearer's convex function: for all $x > 0$ and $y \ge 0$,
$f(x) + f'(x)(y - x) \le f(y)$. -/
theorem shearerFunc_ge_add_deriv_mul {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    shearerFunc x + deriv shearerFunc x * (y - x) ≤ shearerFunc y := by
  rw [shearerFunc_eq_integral hx.le, (hasDerivAt_shearerFunc_integral hx).deriv,
    shearerFunc_eq_integral hy]
  have hmul : (-∫ s in (0 : ℝ)..1, s * (1 - s) / (s + (1 - s) * x) ^ 2) * (y - x) =
      ∫ s in (0 : ℝ)..1, -(y - x) * (s * (1 - s) / (s + (1 - s) * x) ^ 2) := by
    rw [mul_comm, mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
  rw [hmul, ← intervalIntegral.integral_add (intervalIntegrable_shearerIntegrand hx.le)
    ((intervalIntegrable_shearerDerivIntegrand hx).const_mul (-(y - x)))]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((intervalIntegrable_shearerIntegrand hx.le).add
        ((intervalIntegrable_shearerDerivIntegrand hx).const_mul (-(y - x)))))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_shearerIntegrand hy))
    measurableSet_Ioc fun s hs ↦ ?_
  have hux : 0 < s + (1 - s) * x := shearerDenom_pos_of_pos hx ⟨hs.1.le, hs.2⟩
  have huy : 0 < s + (1 - s) * y := shearerDenom_pos_of_nonneg hy hs
  suffices hdiff : 0 ≤ s / (s + (1 - s) * y) -
      (s / (s + (1 - s) * x) + -(y - x) * (s * (1 - s) / (s + (1 - s) * x) ^ 2)) by linarith
  have hident : s / (s + (1 - s) * y) -
      (s / (s + (1 - s) * x) + -(y - x) * (s * (1 - s) / (s + (1 - s) * x) ^ 2)) =
      s * (1 - s) ^ 2 * (y - x) ^ 2 / ((s + (1 - s) * y) * (s + (1 - s) * x) ^ 2) := by
    have hux_ne := hux.ne'
    have huy_ne := huy.ne'
    field_simp [hux_ne, huy_ne]
    ring
  rw [hident]
  have hs0 : 0 ≤ s := hs.1.le
  positivity

/-! ### Asymptotics and perturbation estimates -/

/-- As $x \to \infty$, `shearerFunc x / (Real.log x / x)` tends to $1$. -/
theorem tendsto_shearerFunc_div_log_div :
    Filter.Tendsto (fun x : ℝ ↦ shearerFunc x / (Real.log x / x)) Filter.atTop (nhds 1) := by
  let g : ℝ → ℝ := fun x ↦ (1 / (1 - x⁻¹)) ^ 2 - (1 / (1 - x⁻¹)) * (Real.log x)⁻¹
  have hg_lim : Tendsto g atTop (𝓝 1) := by
    have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h1sub : Tendsto (fun x : ℝ ↦ 1 - x⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1sub
    have hquot : Tendsto (fun x : ℝ ↦ 1 / (1 - x⁻¹)) atTop (𝓝 (1 / 1)) :=
      tendsto_const_nhds.div h1sub one_ne_zero
    rw [div_one] at hquot
    have hlog_inv : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hlim := (hquot.pow 2).sub (hquot.mul hlog_inv)
    simpa [g] using hlim
  refine hg_lim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hx_gt_one : 1 < x := by linarith
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hx1_ne : x - 1 ≠ 0 := (sub_pos.mpr hx_gt_one).ne'
  have h1xinv_ne : 1 - x⁻¹ ≠ 0 := by
    intro h
    have : x⁻¹ = 1 := by linarith
    have : x = 1 := inv_eq_one.mp this
    linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt_one
  have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
  rw [shearerFunc_of_pos_of_ne_one hx_pos hx_gt_one.ne']
  simp only [g]
  field_simp [hx_ne, hx1_ne, h1xinv_ne, hlog_ne]
  ring

/-- As $x \to \infty$, `(1 / shearerFunc x) / (x / Real.log x)` tends to $1$. -/
theorem tendsto_inv_shearerFunc_div_div_log :
    Filter.Tendsto (fun x : ℝ ↦ (1 / shearerFunc x) / (x / Real.log x)) Filter.atTop (nhds 1) := by
  have hinv := tendsto_shearerFunc_div_log_div.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hx_gt_one : 1 < x := by linarith
  have hf_ne : shearerFunc x ≠ 0 := (shearerFunc_pos x).ne'
  have hlog_ne : Real.log x ≠ 0 := (Real.log_pos hx_gt_one).ne'
  have hx_ne : x ≠ 0 := hx_pos.ne'
  field_simp [hf_ne, hlog_ne, hx_ne]

/-- For every $z \in [-1, 1]$, $\exp(z) \le 1 + z + 2 z^2$. -/
theorem exp_le_one_add_add_two_sq {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    Real.exp z ≤ 1 + z + 2 * z ^ 2 := by
  have habs : |z| ≤ 1 := abs_le.mpr hz
  have hbound := Real.exp_bound habs (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, sq_abs]
    at hbound
  norm_num at hbound
  have hle : Real.exp z - (1 + z) ≤ z ^ 2 * (3 / 4) := (abs_le.mp hbound).2
  nlinarith [sq_nonneg z]

/-- Multiplicative perturbation lower bound for Shearer's function: for $x > 0$, $0 \le \varepsilon
< 1$, and $|z| \le \varepsilon$, one has
$f(x) + x z f'(x) - 2\varepsilon^2 \le f(x e^z)$. -/
theorem shearerFunc_mul_exp_ge {x z ε : ℝ} (hx : 0 < x) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hz : |z| ≤ ε) :
    shearerFunc x + x * z * deriv shearerFunc x - 2 * ε ^ 2 ≤
      shearerFunc (x * Real.exp z) := by
  have hy_nonneg : 0 ≤ x * Real.exp z := mul_nonneg hx.le (Real.exp_pos z).le
  have hconv := shearerFunc_ge_add_deriv_mul hx hy_nonneg
  have hz1 : z ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hz.trans hε1.le)
  have hexp : Real.exp z - 1 ≤ z + 2 * z ^ 2 := by
    linarith [exp_le_one_add_add_two_sq hz1]
  have hyx : x * Real.exp z - x ≤ x * (z + 2 * z ^ 2) := by
    calc
      x * Real.exp z - x = x * (Real.exp z - 1) := by ring
      _ ≤ x * (z + 2 * z ^ 2) := mul_le_mul_of_nonneg_left hexp hx.le
  have hdf_nonpos : deriv shearerFunc x ≤ 0 := (deriv_shearerFunc_neg hx).le
  have hslope : deriv shearerFunc x * (x * (z + 2 * z ^ 2)) ≤
      deriv shearerFunc x * (x * Real.exp z - x) :=
    mul_le_mul_of_nonpos_left hyx hdf_nonpos
  have hxf' : -1 ≤ x * deriv shearerFunc x :=
    (abs_lt.mp (abs_mul_deriv_shearerFunc_lt_one hx)).1.le
  have hz2 : z ^ 2 ≤ ε ^ 2 := by
    have habs_eps : |z| ≤ |ε| := by rwa [abs_of_nonneg hε0]
    exact sq_le_sq.mpr habs_eps
  have hquad : -2 * ε ^ 2 ≤ 2 * z ^ 2 * (x * deriv shearerFunc x) := by
    nlinarith [sq_nonneg z]
  linarith

/-- One-step lower bound combining `shearerFunc_mul_exp_ge` with the differential equation
`shearerFunc_ode`: for $w_v > 0$, $w_N \ge 0$ with $w_v + w_N \le 1$, and $0 \le \varepsilon < 1$,
$$f\!\left(\frac{w_N}{w_v}\right) - 3\varepsilon^2 \le \varepsilon w_v +
(1 - \varepsilon(w_v + w_N)) f\!\left(\frac{w_N}{w_v} e^{\varepsilon(w_v - w_N)}\right).$$ -/
theorem shearerFunc_step_lower_bound {w_v w_N ε : ℝ} (hw_v : 0 < w_v) (hw_N : 0 ≤ w_N)
    (hsum : w_v + w_N ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    shearerFunc (w_N / w_v) - 3 * ε ^ 2 ≤
      ε * w_v + (1 - ε * (w_v + w_N)) *
        shearerFunc ((w_N / w_v) * Real.exp (ε * (w_v - w_N))) := by
  rcases eq_or_lt_of_le hw_N with rfl | hw_N_pos
  · simp only [zero_div, zero_mul, shearerFunc_zero, add_zero, mul_one]
    nlinarith [sq_nonneg ε]
  · set x : ℝ := w_N / w_v
    set z : ℝ := ε * (w_v - w_N)
    set A : ℝ := ε * (w_v + w_N)
    have hx : 0 < x := div_pos hw_N_pos hw_v
    have hdiff_abs : |w_v - w_N| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hz : |z| ≤ ε := by
      simp only [z, abs_mul, abs_of_nonneg hε0]
      exact mul_le_of_le_one_right hε0 hdiff_abs
    have hstep := shearerFunc_mul_exp_ge hx hε0 hε1 hz
    have hA_nonneg : 0 ≤ A := mul_nonneg hε0 (by linarith)
    have hA_le_eps : A ≤ ε := mul_le_of_le_one_right hε0 hsum
    have h1A_nonneg : 0 ≤ 1 - A := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep h1A_nonneg
    have hode := shearerFunc_ode hx
    have hw_N_eq : w_v * x = w_N := mul_div_cancel₀ w_N hw_v.ne'
    have hcancel : ε * w_v + x * z * deriv shearerFunc x - A * shearerFunc x = 0 := by
      have hz_eq : z = ε * w_v * (1 - x) := by
        simp only [z]
        linear_combination ε * hw_N_eq
      have hA_eq : A = ε * w_v * (1 + x) := by
        simp only [A]
        linear_combination -ε * hw_N_eq
      rw [hz_eq, hA_eq]
      calc
        ε * w_v + x * (ε * w_v * (1 - x)) * deriv shearerFunc x -
            ε * w_v * (1 + x) * shearerFunc x
          = ε * w_v * (1 - (x * (x - 1) * deriv shearerFunc x + (x + 1) * shearerFunc x)) := by
          ring
        _ = 0 := by rw [hode, sub_self, mul_zero]
    have hxf'_abs : |x * deriv shearerFunc x| ≤ 1 :=
      (abs_mul_deriv_shearerFunc_lt_one hx).le
    have hxzf'_le : x * z * deriv shearerFunc x ≤ ε := by
      have habs : |x * z * deriv shearerFunc x| ≤ ε := by
        calc
          |x * z * deriv shearerFunc x| = |z| * |x * deriv shearerFunc x| := by
            rw [show x * z * deriv shearerFunc x = z * (x * deriv shearerFunc x) by ring, abs_mul]
          _ ≤ ε * 1 := mul_le_mul hz hxf'_abs (abs_nonneg _) hε0
          _ = ε := mul_one ε
      exact (abs_le.mp habs).2
    have hcross : A * (x * z * deriv shearerFunc x) ≤ ε ^ 2 := by
      calc
        A * (x * z * deriv shearerFunc x) ≤ A * ε :=
          mul_le_mul_of_nonneg_left hxzf'_le hA_nonneg
        _ ≤ ε * ε := mul_le_mul_of_nonneg_right hA_le_eps hε0
        _ = ε ^ 2 := (sq ε).symm
    have h2A : 0 ≤ 2 * A * ε ^ 2 := by positivity
    nlinarith

end Papers.arxiv_2501_00567

end
