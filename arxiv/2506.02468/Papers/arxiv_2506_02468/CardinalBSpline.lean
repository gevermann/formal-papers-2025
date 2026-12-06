module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puja Sonawane, A. Sathish Kumar, "On
   Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces",
   arXiv:2506.02468, https://arxiv.org/abs/2506.02468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convolution

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Cardinal B-Splines: Regularity, Partition of Unity, and Constant Moments

Formalization of the univariate cardinal $B$-spline kernels $B_n$ from Section 4 of Sonawane and
Sathish Kumar (`arXiv:2506.02468`), defined recursively from $B_0 = \mathbf{1}_{[-1/2, 1/2]}$ by
iterated Lebesgue convolution $B_{n+1} = B_n * B_0$.

## Main declarations

* `cardinalBSpline0`, `cardinalBSpline`: $B_0$ and the recursive family $B_n$ (`n : ℕ`).
* `cardinalBSpline_nonneg`, `cardinalBSpline_le_one`, `cardinalBSpline_even`,
  `cardinalBSpline_eq_zero_of_abs_gt`, `cardinalBSpline_eq_zero_of_abs_ge`,
  `support_cardinalBSpline_subset`, `hasCompactSupport_cardinalBSpline`: bounds and support.
* `cardinalBSpline_succ_eq_intervalIntegral`, `cardinalBSpline_succ_eq_intervalIntegral_sub`,
  `cardinalBSpline_integral`: interval-integral formulas and unit $L^1$ normalization.
* `cardinalBSpline_continuous`, `cardinalBSpline_hasDerivAt`, `cardinalBSpline_deriv_eq`,
  `cardinalBSpline_succ_contDiff`, `cardinalBSpline_contDiff`,
  `cardinalBSpline_bddAbove_iteratedDeriv`: continuity, $C^{n-1}$ smoothness, derivative bounds.
* `sum_cardinalBSpline0_ae_eq_one`, `sum_cardinalBSpline_eq_one`,
  `cardinalBSpline_moment_eq_const`, `cardinalBSpline_moment_zero`,
  `cardinalBSpline_moment_one`: partition of unity, constant moments, and $B_1$, $B_2$ values.

## Source correspondence

* `main.tex`, Section 4 (lines 725–745 and 788): $B_0$ and $B_n$,
  compact support, $C_b^3$ regularity of $B_4$, partition of unity, and constant moments.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Convolution ContDiff

namespace Papers.arxiv_2506_02468

/-! ### Section 1: Definitions and Basic Pointwise Properties -/

/-- The zeroth-order centered cardinal $B$-spline kernel $B_0(x) = \mathbf{1}_{[-1/2, 1/2]}(x)$. -/
@[nolint defsWithUnderscore]
def cardinalBSpline0 (x : ℝ) : ℝ := if |x| ≤ 1 / 2 then 1 else 0

/-- Definitional formula for `cardinalBSpline0`. -/
theorem cardinalBSpline0_def : cardinalBSpline0 = fun x ↦ if |x| ≤ 1 / 2 then 1 else 0 := by rfl

/-- Pointwise evaluation of `cardinalBSpline0`. -/
@[simp, grind =]
theorem cardinalBSpline0_apply (x : ℝ) : cardinalBSpline0 x = if |x| ≤ 1 / 2 then 1 else 0 := by
  rfl

/-- Nonnegativity of `cardinalBSpline0`. -/
theorem cardinalBSpline0_nonneg (x : ℝ) : 0 ≤ cardinalBSpline0 x := by
  rw [cardinalBSpline0_apply]; split_ifs <;> norm_num

/-- Upper bound `cardinalBSpline0 x ≤ 1`. -/
theorem cardinalBSpline0_le_one (x : ℝ) : cardinalBSpline0 x ≤ 1 := by
  rw [cardinalBSpline0_apply]; split_ifs <;> norm_num

/-- Symmetry `cardinalBSpline0 (-x) = cardinalBSpline0 x`. -/
theorem cardinalBSpline0_even (x : ℝ) : cardinalBSpline0 (-x) = cardinalBSpline0 x := by
  simp only [cardinalBSpline0_apply, abs_neg]

/-- `cardinalBSpline0` vanishes outside $[-1/2, 1/2]$. -/
theorem cardinalBSpline0_eq_zero_of_abs_gt {x : ℝ} (hx : 1 / 2 < |x|) : cardinalBSpline0 x = 0 :=
  (cardinalBSpline0_apply x) ▸ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)

/-- Indicator-function form of `cardinalBSpline0` on $[-1/2, 1/2]$. -/
theorem cardinalBSpline0_eq_indicator :
    cardinalBSpline0 = Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ (1 : ℝ)) := by
  ext x; simp only [cardinalBSpline0_apply, Set.indicator_apply, Set.mem_Icc, abs_le]
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 ⟨by linarith [h1.1], h1.2⟩).elim
  · exact (h1 ⟨by linarith [h2.1], h2.2⟩).elim
  · rfl

/-- Measurability of `cardinalBSpline0`. -/
@[fun_prop]
theorem measurable_cardinalBSpline0 : Measurable cardinalBSpline0 :=
  cardinalBSpline0_eq_indicator ▸ measurable_const.indicator measurableSet_Icc

/-- Integrability of `cardinalBSpline0` with respect to Lebesgue measure. -/
theorem integrable_cardinalBSpline0 : Integrable cardinalBSpline0 :=
  cardinalBSpline0_eq_indicator ▸
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))

/-- Compact support of `cardinalBSpline0`. -/
theorem hasCompactSupport_cardinalBSpline0 : HasCompactSupport cardinalBSpline0 :=
  cardinalBSpline0_eq_indicator ▸
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc Set.support_indicator_subset

/-- Unit integral of `cardinalBSpline0`. -/
theorem cardinalBSpline0_integral : ∫ x, cardinalBSpline0 x = 1 := by
  rw [cardinalBSpline0_eq_indicator, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc]; norm_num

/-- The centered cardinal $B$-spline $B_n$ of degree $n$, defined recursively by
$B_0$ and $B_{n+1} = B_n * B_0$ under Lebesgue convolution on $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def cardinalBSpline : ℕ → ℝ → ℝ
  | 0 => cardinalBSpline0
  | n + 1 => MeasureTheory.convolution (cardinalBSpline n) cardinalBSpline0
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume

/-- Function-level definitional identity for `cardinalBSpline 0`. -/
theorem cardinalBSpline_zero_def : cardinalBSpline 0 = cardinalBSpline0 := by rfl

/-- Pointwise evaluation of `cardinalBSpline 0`. -/
@[simp, grind =]
theorem cardinalBSpline_zero (x : ℝ) : cardinalBSpline 0 x = if |x| ≤ 1 / 2 then 1 else 0 := by rfl

/-- Pointwise identification of `cardinalBSpline 0` with `cardinalBSpline0`. -/
theorem cardinalBSpline_zero_apply (x : ℝ) : cardinalBSpline 0 x = cardinalBSpline0 x := by rfl

/-- Function-level recurrence identity for `cardinalBSpline (n + 1)`. -/
theorem cardinalBSpline_succ_def (n : ℕ) :
    cardinalBSpline (n + 1) = MeasureTheory.convolution (cardinalBSpline n) cardinalBSpline0
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume := by rfl

/-- Pointwise recurrence identity for `cardinalBSpline (n + 1)`. -/
@[simp, grind =]
theorem cardinalBSpline_succ (n : ℕ) (x : ℝ) :
    cardinalBSpline (n + 1) x = MeasureTheory.convolution (cardinalBSpline n) cardinalBSpline0
      (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume x := by rfl

/-- Every cardinal $B$-spline $B_n$ is nonnegative everywhere on $\mathbb{R}$. -/
theorem cardinalBSpline_nonneg (n : ℕ) (x : ℝ) : 0 ≤ cardinalBSpline n x := by
  induction n generalizing x with
  | zero => exact cardinalBSpline0_nonneg x
  | succ n ih =>
    rw [cardinalBSpline_succ, convolution_mul]
    exact integral_nonneg fun t ↦ mul_nonneg (ih t) (cardinalBSpline0_nonneg (x - t))

/-- `cardinalBSpline n x` vanishes whenever $|x| > (n + 1) / 2$. -/
theorem cardinalBSpline_eq_zero_of_abs_gt {n : ℕ} {x : ℝ}
    (hx : (n + 1 : ℝ) / 2 < |x|) : cardinalBSpline n x = 0 := by
  induction n generalizing x with
  | zero => exact cardinalBSpline0_eq_zero_of_abs_gt (by simpa using hx)
  | succ n ih =>
    rw [cardinalBSpline_succ, convolution_mul]
    have h0 : ∀ t : ℝ, cardinalBSpline n t * cardinalBSpline0 (x - t) = 0 := fun t ↦ by
      by_cases ht : (n + 1 : ℝ) / 2 < |t|
      · rw [ih ht, zero_mul]
      · have hle : |x| ≤ |t| + |x - t| := by simpa [add_sub_cancel] using abs_add_le t (x - t)
        push_cast at hx
        rw [cardinalBSpline0_eq_zero_of_abs_gt (by linarith [not_lt.mp ht]), mul_zero]
    simp_rw [h0, integral_zero]

/-- Support containment $\mathrm{supp}(B_n) \subseteq [-(n+1)/2, (n+1)/2]$. -/
theorem support_cardinalBSpline_subset (n : ℕ) :
    Function.support (cardinalBSpline n) ⊆ Set.Icc (-((n + 1 : ℝ) / 2)) ((n + 1 : ℝ) / 2) :=
  fun _ hx ↦ abs_le.mp <| not_lt.mp fun hgt ↦ hx (cardinalBSpline_eq_zero_of_abs_gt hgt)

/-- Every cardinal $B$-spline $B_n$ has compact support. -/
theorem hasCompactSupport_cardinalBSpline (n : ℕ) : HasCompactSupport (cardinalBSpline n) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_cardinalBSpline_subset n)

/-- Sliding-window identity $B_{n+1}(x) = \int_{x - 1/2}^{x + 1/2} B_n(t)\,dt$. -/
theorem cardinalBSpline_succ_eq_intervalIntegral (n : ℕ) (x : ℝ) :
    cardinalBSpline (n + 1) x = ∫ t in (x - 1 / 2)..(x + 1 / 2), cardinalBSpline n t := by
  rw [cardinalBSpline_succ, convolution_mul]
  have hfun : (fun t ↦ cardinalBSpline n t * cardinalBSpline0 (x - t)) =
      Set.indicator (Set.Icc (x - 1 / 2) (x + 1 / 2)) (cardinalBSpline n) := by
    ext t; simp only [cardinalBSpline0_apply, Set.indicator_apply, Set.mem_Icc, abs_le]
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact (h2 ⟨by linarith [h1.1], by linarith [h1.2]⟩).elim
    · exact (h1 ⟨by linarith [h2.2], by linarith [h2.1]⟩).elim
    · rw [mul_zero]
  rw [hfun, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]

/-- Symmetric interval-integral identity $B_{n+1}(x) = \int_{-1/2}^{1/2} B_n(x - t)\,dt$. -/
theorem cardinalBSpline_succ_eq_intervalIntegral_sub (n : ℕ) (x : ℝ) :
    cardinalBSpline (n + 1) x = ∫ t in (-1 / 2 : ℝ)..(1 / 2), cardinalBSpline n (x - t) := by
  rw [cardinalBSpline_succ_eq_intervalIntegral, intervalIntegral.integral_comp_sub_left,
    show x - (1 / 2 : ℝ) = x - 1 / 2 by ring, show x - (-1 / 2 : ℝ) = x + 1 / 2 by ring]

/-- Every cardinal $B$-spline $B_n$ is even: $B_n(-x) = B_n(x)$. -/
theorem cardinalBSpline_even (n : ℕ) (x : ℝ) : cardinalBSpline n (-x) = cardinalBSpline n x := by
  induction n generalizing x with
  | zero => exact cardinalBSpline0_even x
  | succ n ih =>
    rw [cardinalBSpline_succ_eq_intervalIntegral, cardinalBSpline_succ_eq_intervalIntegral,
      show -x - 1 / 2 = -(x + 1 / 2) by ring, show -x + 1 / 2 = -(x - 1 / 2) by ring,
      ← intervalIntegral.integral_comp_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ ih t

/-- Every cardinal $B$-spline $B_n$ is integrable on $\mathbb{R}$. -/
theorem integrable_cardinalBSpline (n : ℕ) : Integrable (cardinalBSpline n) := by
  induction n with
  | zero => exact integrable_cardinalBSpline0
  | succ n ih => exact cardinalBSpline_succ_def n ▸
      ih.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) integrable_cardinalBSpline0

/-- Every cardinal $B$-spline $B_n$ has total integral $1$. -/
theorem cardinalBSpline_integral (n : ℕ) : ∫ x, cardinalBSpline n x = 1 := by
  induction n with
  | zero => exact cardinalBSpline0_integral
  | succ n ih =>
    rw [cardinalBSpline_succ_def, integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
        (integrable_cardinalBSpline n) integrable_cardinalBSpline0,
      ContinuousLinearMap.mul_apply', ih, cardinalBSpline0_integral, mul_one]

/-- Every cardinal $B$-spline $B_n$ satisfies $B_n(x) \le 1$ everywhere. -/
theorem cardinalBSpline_le_one (n : ℕ) (x : ℝ) : cardinalBSpline n x ≤ 1 := by
  cases n with
  | zero => exact cardinalBSpline0_le_one x
  | succ n =>
    rw [cardinalBSpline_succ, convolution_mul, ← cardinalBSpline_integral n]
    exact integral_mono_of_nonneg (Eventually.of_forall fun t ↦
        mul_nonneg (cardinalBSpline_nonneg n t) (cardinalBSpline0_nonneg (x - t)))
      (integrable_cardinalBSpline n) (Eventually.of_forall fun t ↦
        mul_le_of_le_one_right (cardinalBSpline_nonneg n t) (cardinalBSpline0_le_one (x - t)))

/-! ### Section 2: Continuity, Differentiability, and Higher Smoothness -/

private lemma cardinalBSpline_succ_eq_primitive_sub (n : ℕ) : cardinalBSpline (n + 1) = fun y ↦
    (∫ t in (0 : ℝ)..(y + 1 / 2), cardinalBSpline n t) -
      (∫ t in (0 : ℝ)..(y - 1 / 2), cardinalBSpline n t) := by
  ext y; rw [cardinalBSpline_succ_eq_intervalIntegral]
  exact (intervalIntegral.integral_interval_sub_left
    ((integrable_cardinalBSpline n).intervalIntegrable)
    ((integrable_cardinalBSpline n).intervalIntegrable)).symm

/-- Every cardinal $B$-spline $B_n$ of order $n \ge 1$ is continuous on $\mathbb{R}$. -/
theorem cardinalBSpline_continuous {n : ℕ} (hn : 1 ≤ n) : Continuous (cardinalBSpline n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cardinalBSpline_succ_eq_primitive_sub]
  have hp := intervalIntegral.continuous_primitive
    (fun _ _ ↦ (integrable_cardinalBSpline m).intervalIntegrable) 0
  exact (hp.comp (continuous_id.add continuous_const)).sub
    (hp.comp (continuous_id.sub continuous_const))

/-- Every cardinal $B$-spline $B_n$ is measurable. -/
@[fun_prop]
theorem measurable_cardinalBSpline (n : ℕ) : Measurable (cardinalBSpline n) := by
  cases n with
  | zero => exact measurable_cardinalBSpline0
  | succ n => exact (cardinalBSpline_continuous (Nat.succ_pos n)).measurable

/-- For $n \ge 1$, continuity extends vanishing to the boundary $|x| \ge (n + 1) / 2$. -/
theorem cardinalBSpline_eq_zero_of_abs_ge {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : (n + 1 : ℝ) / 2 ≤ |x|) : cardinalBSpline n x = 0 := by
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact cardinalBSpline_eq_zero_of_abs_gt hlt
  · have hx_pos : (0 : ℝ) < |x| := lt_of_lt_of_le (by positivity) heq.le
    have hcomp : Tendsto (fun k : ℕ ↦ cardinalBSpline n ((1 + 1 / (k + 1 : ℝ)) * x))
        atTop (𝓝 (cardinalBSpline n x)) :=
      (cardinalBSpline_continuous hn).continuousAt.tendsto.comp <| by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const x
    have hzero : (fun k : ℕ ↦ cardinalBSpline n ((1 + 1 / (k + 1 : ℝ)) * x)) = 0 := by
      ext k; refine cardinalBSpline_eq_zero_of_abs_gt ?_
      have h1 : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
    rw [hzero] at hcomp; exact tendsto_nhds_unique hcomp tendsto_const_nhds

private lemma cardinalBSpline_hasDerivAt_of_continuousAt {n : ℕ} {x : ℝ}
    (hc1 : ContinuousAt (cardinalBSpline n) (x + 1 / 2))
    (hc2 : ContinuousAt (cardinalBSpline n) (x - 1 / 2)) :
    HasDerivAt (cardinalBSpline (n + 1))
      (cardinalBSpline n (x + 1 / 2) - cardinalBSpline n (x - 1 / 2)) x := by
  rw [cardinalBSpline_succ_eq_primitive_sub]
  have hm : ∀ y : ℝ, StronglyMeasurableAtFilter (cardinalBSpline n) (𝓝 y) :=
    fun _ ↦ (measurable_cardinalBSpline n).aestronglyMeasurable.stronglyMeasurableAtFilter
  exact ((intervalIntegral.integral_hasDerivAt_right (a := 0)
    (integrable_cardinalBSpline n).intervalIntegrable (hm _) hc1).comp_add_const x (1 / 2)).sub
    ((intervalIntegral.integral_hasDerivAt_right (a := 0)
    (integrable_cardinalBSpline n).intervalIntegrable (hm _) hc2).comp_sub_const x (1 / 2))

/-- For $n \ge 1$, $B_{n+1}$ is differentiable everywhere with derivative
$B_{n+1}'(x) = B_n(x + 1/2) - B_n(x - 1/2)$. -/
theorem cardinalBSpline_hasDerivAt {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (cardinalBSpline (n + 1))
      (cardinalBSpline n (x + 1 / 2) - cardinalBSpline n (x - 1 / 2)) x :=
  cardinalBSpline_hasDerivAt_of_continuousAt
    (cardinalBSpline_continuous hn).continuousAt (cardinalBSpline_continuous hn).continuousAt

/-- Pointwise derivative formula for `cardinalBSpline (n + 1)` when `1 ≤ n`. -/
theorem cardinalBSpline_deriv_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv (cardinalBSpline (n + 1)) x =
      cardinalBSpline n (x + 1 / 2) - cardinalBSpline n (x - 1 / 2) :=
  (cardinalBSpline_hasDerivAt hn x).deriv

/-- For every `m : ℕ`, `cardinalBSpline (m + 1)` is `C^m` on $\mathbb{R}$. -/
theorem cardinalBSpline_succ_contDiff (m : ℕ) : ContDiff ℝ m (cardinalBSpline (m + 1)) := by
  induction m with
  | zero => rw [Nat.cast_zero, contDiff_zero]; exact cardinalBSpline_continuous (by norm_num)
  | succ m ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (cardinalBSpline_hasDerivAt (Nat.succ_pos m) x).differentiableAt,
      by simp, ?_⟩
    rw [show deriv (cardinalBSpline (m + 1 + 1)) =
        fun x ↦ cardinalBSpline (m + 1) (x + 1 / 2) - cardinalBSpline (m + 1) (x - 1 / 2)
      from funext (cardinalBSpline_deriv_eq (Nat.succ_pos m))]
    exact (ih.comp (contDiff_id.add contDiff_const)).sub (ih.comp (contDiff_id.sub contDiff_const))

/-- For $1 \le n$, $B_n$ belongs to $C^{n-1}(\mathbb{R})$. -/
theorem cardinalBSpline_contDiff {n : ℕ} (hn : 1 ≤ n) : ContDiff ℝ (n - 1) (cardinalBSpline n) := by
  have h := cardinalBSpline_succ_contDiff (n - 1); rwa [Nat.sub_add_cancel hn] at h

/-- Support of any iterated derivative of $B_n$ is contained in $[-(n+1)/2, (n+1)/2]$. -/
theorem support_iteratedDeriv_cardinalBSpline_subset (n q : ℕ) :
    Function.support (iteratedDeriv q (cardinalBSpline n)) ⊆
      Set.Icc (-((n + 1 : ℝ) / 2)) ((n + 1 : ℝ) / 2) := by
  intro x hx; rw [Function.mem_support] at hx; by_contra hnot
  have hev : cardinalBSpline n =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
      (lt_of_not_ge fun hle ↦ hnot (abs_le.mp hle))] with y hy
    exact cardinalBSpline_eq_zero_of_abs_gt hy
  exact hx (by simp [hev.iteratedDeriv_eq q])

/-- Every iterated derivative of $B_n$ has compact support. -/
theorem hasCompactSupport_iteratedDeriv_cardinalBSpline (n q : ℕ) :
    HasCompactSupport (iteratedDeriv q (cardinalBSpline n)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_iteratedDeriv_cardinalBSpline_subset n q)

private def bsplineKnots (n : ℕ) : Finset ℝ :=
  (Finset.range (n + 2)).image (fun k : ℕ ↦ (k : ℝ) - (n + 1 : ℝ) / 2)

private lemma half_notMem_bsplineKnots {n : ℕ} {x : ℝ} (hx : x ∉ bsplineKnots (n + 1)) :
    x + 1 / 2 ∉ bsplineKnots n ∧ x - 1 / 2 ∉ bsplineKnots n := by
  simp only [bsplineKnots, Finset.mem_image, Finset.mem_range, not_exists, not_and] at hx ⊢
  exact ⟨fun k hk heq ↦ hx k (Nat.lt_succ_of_lt hk) (by push_cast; linarith),
    fun k hk heq ↦ hx (k + 1) (Nat.succ_lt_succ hk) (by push_cast; linarith)⟩

private lemma isOpen_compl_bsplineKnots (n : ℕ) : IsOpen (bsplineKnots n : Set ℝ)ᶜ :=
  (bsplineKnots n).finite_toSet.isClosed.isOpen_compl

private lemma cardinalBSpline0_eventuallyEq_const {x : ℝ} (hx : x ∉ bsplineKnots 0) :
    cardinalBSpline 0 =ᶠ[𝓝 x] fun _ ↦ cardinalBSpline 0 x := by
  have hne : |x| ≠ 1 / 2 := fun h ↦ hx <| by
    simp only [bsplineKnots, Finset.mem_image, Finset.mem_range]
    rcases (abs_eq (by positivity : (0 : ℝ) ≤ 1 / 2)).mp h with heq | heq
    · exact ⟨1, by omega, by push_cast; linarith⟩
    · exact ⟨0, by omega, by push_cast; linarith⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> [filter_upwards
      [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt] with y hy;
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt] with y hy] <;>
    · simp only [cardinalBSpline_zero]; split_ifs <;> linarith

private lemma cardinalBSpline_succ_hasDerivAt_notMem_knots {n : ℕ} {x : ℝ}
    (hsm : ContDiffOn ℝ ∞ (cardinalBSpline n) (bsplineKnots n : Set ℝ)ᶜ)
    (hx : x ∉ bsplineKnots (n + 1)) :
    HasDerivAt (cardinalBSpline (n + 1))
      (cardinalBSpline n (x + 1 / 2) - cardinalBSpline n (x - 1 / 2)) x :=
  cardinalBSpline_hasDerivAt_of_continuousAt
    (hsm.continuousOn.continuousAt
      ((isOpen_compl_bsplineKnots n).mem_nhds (half_notMem_bsplineKnots hx).1))
    (hsm.continuousOn.continuousAt
      ((isOpen_compl_bsplineKnots n).mem_nhds (half_notMem_bsplineKnots hx).2))

private lemma cardinalBSpline_contDiffOn_compl_knots (n : ℕ) :
    ContDiffOn ℝ ∞ (cardinalBSpline n) (bsplineKnots n : Set ℝ)ᶜ := by
  induction n with
  | zero => exact fun x hx ↦ (contDiffAt_const.congr_of_eventuallyEq
      (cardinalBSpline0_eventuallyEq_const hx)).contDiffWithinAt
  | succ n ih =>
    rw [contDiffOn_infty_iff_deriv_of_isOpen (isOpen_compl_bsplineKnots (n + 1))]
    refine ⟨fun x hx ↦ (cardinalBSpline_succ_hasDerivAt_notMem_knots ih hx).differentiableAt
        |>.differentiableWithinAt,
      ContDiffOn.congr ?_ fun x hx ↦ (cardinalBSpline_succ_hasDerivAt_notMem_knots ih hx).deriv⟩
    exact (ih.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun _ hx ↦ (half_notMem_bsplineKnots hx).1)).sub
      (ih.comp (contDiff_id.sub contDiff_const).contDiffOn
        (fun _ hx ↦ (half_notMem_bsplineKnots hx).2))

private lemma abs_iteratedDeriv_cardinalBSpline_le_of_notMem (q n : ℕ) {x : ℝ}
    (hx : x ∉ bsplineKnots n) : |iteratedDeriv q (cardinalBSpline n) x| ≤ (2 : ℝ) ^ q := by
  induction q generalizing n x with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, abs_of_nonneg (cardinalBSpline_nonneg n x)]
    exact cardinalBSpline_le_one n x
  | succ q ih =>
    cases n with
    | zero =>
      rw [(cardinalBSpline0_eventuallyEq_const hx).iteratedDeriv_eq (q + 1), iteratedDeriv_const]
      simp
    | succ n =>
      have hsm := cardinalBSpline_contDiffOn_compl_knots n
      have hev : deriv (cardinalBSpline (n + 1)) =ᶠ[𝓝 x]
          fun y ↦ cardinalBSpline n (y + 1 / 2) - cardinalBSpline n (y - 1 / 2) := by
        filter_upwards [(isOpen_compl_bsplineKnots (n + 1)).mem_nhds hx] with y hy
        exact (cardinalBSpline_succ_hasDerivAt_notMem_knots hsm hy).deriv
      have hcd : ∀ {z}, z ∉ bsplineKnots n → ContDiffAt ℝ q (cardinalBSpline n) z := fun hz ↦
        (hsm.contDiffAt ((isOpen_compl_bsplineKnots n).mem_nhds hz)).of_le (by simp)
      have hc1 : ContDiffAt ℝ q (fun y ↦ cardinalBSpline n (y + 1 / 2)) x :=
        (hcd (half_notMem_bsplineKnots hx).1).comp x (contDiffAt_id.add contDiffAt_const)
      have hc2 : ContDiffAt ℝ q (fun y ↦ cardinalBSpline n (y - 1 / 2)) x :=
        (hcd (half_notMem_bsplineKnots hx).2).comp x (contDiffAt_id.sub contDiffAt_const)
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq q, iteratedDeriv_fun_sub hc1 hc2,
        iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]
      calc |iteratedDeriv q (cardinalBSpline n) (x + 1 / 2) -
            iteratedDeriv q (cardinalBSpline n) (x - 1 / 2)|
          ≤ |iteratedDeriv q (cardinalBSpline n) (x + 1 / 2)| +
              |iteratedDeriv q (cardinalBSpline n) (x - 1 / 2)| := abs_sub _ _
        _ ≤ (2 : ℝ) ^ q + (2 : ℝ) ^ q := add_le_add
            (ih n (half_notMem_bsplineKnots hx).1) (ih n (half_notMem_bsplineKnots hx).2)
        _ = (2 : ℝ) ^ (q + 1) := by ring

/-- Every iterated derivative of $B_n$ is uniformly bounded on $\mathbb{R}$. -/
theorem cardinalBSpline_bddAbove_iteratedDeriv (n q : ℕ) :
    BddAbove (Set.range fun x ↦ |iteratedDeriv q (cardinalBSpline n) x|) := by
  let f : ℝ → ℝ := fun x ↦ |iteratedDeriv q (cardinalBSpline n) x|
  have hcompl : BddAbove (f '' (bsplineKnots n : Set ℝ)ᶜ) := ⟨(2 : ℝ) ^ q, by
    rintro _ ⟨x, hx, rfl⟩; exact abs_iteratedDeriv_cardinalBSpline_le_of_notMem q n hx⟩
  rw [show Set.range f = f '' (bsplineKnots n : Set ℝ) ∪ f '' (bsplineKnots n : Set ℝ)ᶜ by
    rw [← Set.image_union, Set.union_compl_self, Set.image_univ]]
  exact ((bsplineKnots n).finite_toSet.image f).bddAbove.union hcompl

/-! ### Section 3: Partition of Unity and Constant Discrete Moments -/

private lemma sum_cardinalBSpline0_eq_one_of_notMem {u : ℝ}
    (hu : u ∉ Set.range fun m : ℤ ↦ (m : ℝ) + 1 / 2) :
    (∑' k : ℤ, cardinalBSpline 0 (u - k)) = 1 := by
  let k₀ : ℤ := ⌊u + 1 / 2⌋
  have hle := Int.floor_le (u + 1 / 2)
  have hlt_top := Int.lt_floor_add_one (u + 1 / 2)
  have hlt_bot : (k₀ : ℝ) < u + 1 / 2 :=
    lt_of_le_of_ne hle fun heq ↦ hu ⟨k₀ - 1, by push_cast; linarith⟩
  have hk₀_abs : |u - k₀| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsingle : ∀ k : ℤ, k ≠ k₀ → cardinalBSpline 0 (u - k) = 0 := fun k hk ↦ by
    apply cardinalBSpline_eq_zero_of_abs_gt; rw [Nat.cast_zero, zero_add]
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast Int.add_one_le_of_lt hlt
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · have : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
  rw [tsum_eq_single k₀ hsingle, cardinalBSpline_zero]
  exact ite_eq_left_iff.mpr fun h ↦ (h hk₀_abs).elim

private lemma ae_notMem_range (f : ℤ → ℝ) :
    ∀ᵐ x : ℝ ∂MeasureTheory.volume, x ∉ Set.range f := by
  rw [ae_iff]; exact measure_mono_null (fun _ hx ↦ not_not.mp hx)
    ((Set.countable_range f).measure_zero _)

private lemma sum_cardinalBSpline0_sub_ae_eq_one (u : ℝ) :
    ∀ᵐ t : ℝ ∂MeasureTheory.volume, (∑' k : ℤ, cardinalBSpline 0 ((u - t) - k)) = 1 := by
  filter_upwards [ae_notMem_range fun m : ℤ ↦ u - ((m : ℝ) + 1 / 2)] with t ht
  exact sum_cardinalBSpline0_eq_one_of_notMem fun ⟨m, hm⟩ ↦ ht ⟨m, by linarith⟩

/-- Almost-everywhere partition of unity $\sum_{k \in \mathbb{Z}} B_0(u - k) = 1$ for $B_0$. -/
theorem sum_cardinalBSpline0_ae_eq_one :
    ∀ᵐ u : ℝ ∂MeasureTheory.volume, (∑' k : ℤ, cardinalBSpline 0 (u - k)) = 1 := by
  filter_upwards [ae_notMem_range fun m : ℤ ↦ (m : ℝ) + 1 / 2] with u hu
  exact sum_cardinalBSpline0_eq_one_of_notMem hu

private def bsplineShiftWindow (n : ℕ) (u : ℝ) : Finset ℤ :=
  Finset.Icc ⌈u - ((n : ℝ) + 3) / 2⌉ ⌊u + ((n : ℝ) + 3) / 2⌋

private lemma abs_shift_gt_of_notMem {n : ℕ} {u t : ℝ} {k : ℤ}
    (ht : |t| ≤ 1 / 2) (hk : k ∉ bsplineShiftWindow n u) :
    ((n : ℝ) + 2) / 2 < |(u - t) - k| := by
  rw [bsplineShiftWindow, Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases abs_le.mp ht with ⟨_, _⟩
  rcases hk with hlt | hgt
  · have := Int.lt_ceil.mp hlt; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  · have := Int.floor_lt.mp hgt; exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

private lemma intervalIntegrable_shift_mul (n j r : ℕ) (u : ℝ) (k : ℤ) : IntervalIntegrable
    (fun t : ℝ ↦ (-t) ^ (r - j) * ((k : ℝ) - (u - t)) ^ j * cardinalBSpline n ((u - t) - k))
    volume (-1 / 2) (1 / 2) := by
  have hbase : IntervalIntegrable (fun t : ℝ ↦ cardinalBSpline n ((u - t) - k))
      volume (-1 / 2) (1 / 2) := by
    have h := ((integrable_cardinalBSpline n).intervalIntegrable
      (a := u - k - 1 / 2) (b := u - k - (-1 / 2))).comp_sub_left (u - k)
    simpa [sub_right_comm] using h.symm
  simpa [mul_assoc] using hbase.continuousOn_mul
    (g := fun t : ℝ ↦ (-t) ^ (r - j) * ((k : ℝ) - (u - t)) ^ j) (by fun_prop)

private lemma bsplineMoment_periodic (n r : ℕ) :
    Function.Periodic
      (fun v : ℝ ↦ ∑' k : ℤ, ((k : ℝ) - v) ^ r * cardinalBSpline n (v - k)) 1 := fun v ↦ by
  dsimp only
  conv_lhs =>
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun k : ℤ ↦ ((k : ℝ) - (v + 1)) ^ r * cardinalBSpline n (v + 1 - k))]
  exact tsum_congr fun k ↦ by simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]; ring_nf

private lemma cardinalBSpline_succ_moment_eq (n r : ℕ) (u : ℝ) :
    (∑' k : ℤ, ((k : ℝ) - u) ^ r * cardinalBSpline (n + 1) (u - k)) =
      (∑ j ∈ Finset.range r, (r.choose j : ℝ) * ∫ t in (-1 / 2 : ℝ)..(1 / 2),
        (-t) ^ (r - j) * ∑' k : ℤ, ((k : ℝ) - (u - t)) ^ j * cardinalBSpline n ((u - t) - k)) +
        ∫ v in (-1 / 2 : ℝ)..(1 / 2),
          ∑' k : ℤ, ((k : ℝ) - v) ^ r * cardinalBSpline n (v - k) := by
  let S := bsplineShiftWindow n u
  rw [tsum_eq_sum (s := S) fun k hk ↦ by
    have hgt : ((n + 1 : ℕ) + 1 : ℝ) / 2 < |u - k| := by
      have h := abs_shift_gt_of_notMem (n := n) (u := u) (t := 0) (by norm_num) hk
      rw [sub_zero] at h; push_cast; linarith
    rw [cardinalBSpline_eq_zero_of_abs_gt hgt, mul_zero]]
  simp_rw [cardinalBSpline_succ_eq_intervalIntegral_sub, sub_right_comm _ _ _,
    ← intervalIntegral.integral_const_mul]
  have hint_k : ∀ k ∈ S, IntervalIntegrable (fun t : ℝ ↦ ((k : ℝ) - u) ^ r *
      cardinalBSpline n ((u - t) - k)) volume (-1 / 2) (1 / 2) := fun k _ ↦ by
    simpa using (intervalIntegrable_shift_mul n 0 0 u k).const_mul (((k : ℝ) - u) ^ r)
  have hswap : (fun t : ℝ ↦ ∑ k ∈ S, ((k : ℝ) - u) ^ r * cardinalBSpline n ((u - t) - k)) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * ((-t) ^ (r - j) *
        ∑ k ∈ S, ((k : ℝ) - (u - t)) ^ j * cardinalBSpline n ((u - t) - k)) := by
    ext t
    have hbin : ∀ k, ((k : ℝ) - u) ^ r * cardinalBSpline n ((u - t) - k) =
        ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) *
          ((-t) ^ (r - j) * ((k : ℝ) - (u - t)) ^ j * cardinalBSpline n ((u - t) - k)) := fun k ↦ by
      rw [show (k : ℝ) - u = ((k : ℝ) - (u - t)) + (-t) by ring, add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hbin]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_j : ∀ j ∈ Finset.range (r + 1), IntervalIntegrable (fun t : ℝ ↦ (r.choose j : ℝ) *
      ((-t) ^ (r - j) * ∑ k ∈ S, ((k : ℝ) - (u - t)) ^ j * cardinalBSpline n ((u - t) - k)))
      volume (-1 / 2) (1 / 2) := fun j _ ↦ by
    convert IntervalIntegrable.sum S fun k _ ↦
      (intervalIntegrable_shift_mul n j r u k).const_mul (r.choose j : ℝ) using 1
    ext t; simp [Finset.mul_sum, mul_assoc]
  rw [← intervalIntegral.integral_finsetSum hint_k, hswap,
    intervalIntegral.integral_finsetSum hint_j, Finset.sum_range_succ]
  have hinner : ∀ j (t : ℝ), t ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2) →
      (∑ k ∈ S, ((k : ℝ) - (u - t)) ^ j * cardinalBSpline n ((u - t) - k)) =
        ∑' k : ℤ, ((k : ℝ) - (u - t)) ^ j * cardinalBSpline n ((u - t) - k) := fun j t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact (tsum_eq_sum fun k hk ↦ by rw [cardinalBSpline_eq_zero_of_abs_gt
      (lt_trans (by linarith) (abs_shift_gt_of_notMem (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩) hk)),
      mul_zero]).symm
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun t ht ↦ by rw [hinner j t ht]
  · have hcongr : Set.EqOn
        (fun t : ℝ ↦ (r.choose r : ℝ) * ((-t) ^ (r - r) *
          ∑ k ∈ S, ((k : ℝ) - (u - t)) ^ r * cardinalBSpline n ((u - t) - k)))
        (fun t : ℝ ↦ ∑' k : ℤ, ((k : ℝ) - (u - t)) ^ r * cardinalBSpline n ((u - t) - k))
        (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := fun t ht ↦ by
      simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, hinner r t ht]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_comp_sub_left
        (fun v : ℝ ↦ ∑' k : ℤ, ((k : ℝ) - v) ^ r * cardinalBSpline n (v - k)) u,
      show u - (1 / 2 : ℝ) = u - 1 / 2 by ring,
      show u - (-1 / 2 : ℝ) = (u - 1 / 2) + 1 by ring,
      (bsplineMoment_periodic n r).intervalIntegral_add_eq (u - 1 / 2) (-1 / 2),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring]

/-- Partition of unity $\sum_{k \in \mathbb{Z}} B_n(u - k) = 1$ for every $n \ge 1$
and every $u \in \mathbb{R}$. -/
theorem sum_cardinalBSpline_eq_one {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    (∑' k : ℤ, cardinalBSpline n (u - k)) = 1 := by
  induction n generalizing u with
  | zero => exact absurd hn (by norm_num)
  | succ n ih =>
    have h0 := cardinalBSpline_succ_moment_eq n 0 u
    simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, zero_add] at h0
    rw [h0]
    cases n with
    | zero =>
      have hcongr : ∀ᵐ v : ℝ ∂volume, v ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
          (∑' k : ℤ, cardinalBSpline 0 (v - k)) = 1 := by
        filter_upwards [sum_cardinalBSpline0_ae_eq_one] with v hv _; exact hv
      rw [intervalIntegral.integral_congr_ae hcongr]; norm_num
    | succ m =>
      have hcongr : Set.EqOn (fun v : ℝ ↦ ∑' k : ℤ, cardinalBSpline (m + 1) (v - k))
          (fun _ ↦ (1 : ℝ)) (Set.uIcc (-1 / 2 : ℝ) (1 / 2)) := fun v _ ↦ ih (Nat.succ_pos m) v
      rw [intervalIntegral.integral_congr hcongr]; norm_num

/-- Every discrete algebraic moment $m_r(B_n, u) = \sum_{k \in \mathbb{Z}} (k - u)^r B_n(u - k)$
of order $r \le n$ is constant in $u \in \mathbb{R}$ whenever $n \ge 1$. -/
theorem cardinalBSpline_moment_eq_const {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r ≤ n) :
    ∃ c : ℝ, ∀ u : ℝ,
      (∑' k : ℤ, ((k : ℝ) - u) ^ r * cardinalBSpline n (u - k)) = c := by
  induction n generalizing r with
  | zero => exact absurd hn (by norm_num)
  | succ n ih =>
    cases n with
    | zero =>
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
      · exact ⟨1, fun u ↦ by simpa using sum_cardinalBSpline_eq_one (n := 1) le_rfl u⟩
      · refine ⟨∫ v in (-1 / 2 : ℝ)..(1 / 2),
            ∑' k : ℤ, ((k : ℝ) - v) ^ 1 * cardinalBSpline 0 (v - k), fun u ↦ ?_⟩
        rw [cardinalBSpline_succ_moment_eq 0 1 u, Finset.sum_range_one]
        have hcongr : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc (-1 / 2 : ℝ) (1 / 2) →
            (-t) ^ (1 - 0) * ∑' k : ℤ,
              ((k : ℝ) - (u - t)) ^ 0 * cardinalBSpline 0 ((u - t) - k) = -t := by
          filter_upwards [sum_cardinalBSpline0_sub_ae_eq_one u] with t hsum _
          simp only [Nat.sub_zero, pow_one, pow_zero, one_mul, hsum, mul_one]
        rw [Nat.choose_zero_right, Nat.cast_one, one_mul,
          intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_neg, integral_id]
        norm_num
    | succ m =>
      have hsub : ∀ j < r, ∃ c : ℝ, ∀ v : ℝ,
          (∑' k : ℤ, ((k : ℝ) - v) ^ j * cardinalBSpline (m + 1) (v - k)) = c :=
        fun j hj ↦ ih (Nat.succ_pos m) (by omega)
      let c' : ℕ → ℝ := fun j ↦ if h : j < r then Classical.choose (hsub j h) else 0
      refine ⟨(∑ j ∈ Finset.range r, (r.choose j : ℝ) *
            ∫ t in (-1 / 2 : ℝ)..(1 / 2), (-t) ^ (r - j) * c' j) +
          ∫ v in (-1 / 2 : ℝ)..(1 / 2),
            ∑' k : ℤ, ((k : ℝ) - v) ^ r * cardinalBSpline (m + 1) (v - k), fun u ↦ ?_⟩
      rw [cardinalBSpline_succ_moment_eq (m + 1) r u]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have hc_spec : ∀ v : ℝ,
          (∑' k : ℤ, ((k : ℝ) - v) ^ j * cardinalBSpline (m + 1) (v - k)) = c' j := fun v ↦ by
        dsimp only [c']; split_ifs; exact Classical.choose_spec (hsub j hjr) v
      simp_rw [hc_spec]

/-- Zeroth discrete algebraic moment of $B_n$ ($n \ge 1$) equals $1$ identically. -/
theorem cardinalBSpline_moment_zero {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    (∑' k : ℤ, ((k : ℝ) - u) ^ 0 * cardinalBSpline n (u - k)) = 1 := by
  simpa using sum_cardinalBSpline_eq_one hn u

/-- First discrete algebraic moment of $B_n$ ($n \ge 1$) vanishes identically by symmetry. -/
theorem cardinalBSpline_moment_one {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    (∑' k : ℤ, ((k : ℝ) - u) ^ 1 * cardinalBSpline n (u - k)) = 0 := by
  obtain ⟨c, hc⟩ := cardinalBSpline_moment_eq_const hn (r := 1) hn
  have hc0 : c = ∑' k : ℤ, (k : ℝ) * cardinalBSpline n (-k) := by
    simpa [sub_zero, pow_one] using (hc 0).symm
  have hneg : c = -c := calc
    c = ∑' k : ℤ, (k : ℝ) * cardinalBSpline n (-k) := hc0
    _ = ∑' k : ℤ, (-k : ℝ) * cardinalBSpline n (k : ℝ) := by
        rw [← (Equiv.neg ℤ).tsum_eq]; exact tsum_congr fun k ↦ by simp
    _ = ∑' k : ℤ, -((k : ℝ) * cardinalBSpline n (-k)) :=
        tsum_congr fun k ↦ by rw [cardinalBSpline_even n k]; ring
    _ = -c := by rw [tsum_neg, ← hc0]
  linarith [hc u]

/-! ### Section 4: Explicit Low-Order Splines ($B_1$ and $B_2$) -/

/-- Explicit tent-function formula $B_1(x) = \max(1 - |x|, 0)$. -/
theorem cardinalBSpline_one_eq (x : ℝ) : cardinalBSpline 1 x = max (1 - |x|) 0 := by
  wlog hx : 0 ≤ x
  · rw [← cardinalBSpline_even 1 x, ← abs_neg x]; exact this (-x) (by linarith)
  rw [abs_of_nonneg hx, cardinalBSpline_succ_eq_intervalIntegral]
  have hint : ∀ a b : ℝ, IntervalIntegrable (cardinalBSpline 0) volume a b :=
    fun _ _ ↦ (integrable_cardinalBSpline 0).intervalIntegrable
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint (x - 1 / 2) (1 / 2)) (hint (1 / 2) (x + 1 / 2))]
    have hleft : ∫ t in (x - 1 / 2)..(1 / 2 : ℝ), cardinalBSpline 0 t = 1 - x := by
      have hcongr : Set.EqOn (cardinalBSpline 0) (fun _ ↦ (1 : ℝ))
          (Set.uIcc (x - 1 / 2) (1 / 2)) := fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith)] at ht; rw [cardinalBSpline_zero]
        exact ite_eq_left_iff.mpr fun h ↦ (h (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)).elim
      rw [intervalIntegral.integral_congr hcongr]
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    have hright : ∫ t in (1 / 2 : ℝ)..(x + 1 / 2), cardinalBSpline 0 t = 0 := by
      have hcongr : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIoc (1 / 2 : ℝ) (x + 1 / 2) →
          cardinalBSpline 0 t = 0 := Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith)] at ht
        exact cardinalBSpline0_eq_zero_of_abs_gt (lt_of_lt_of_le ht.1 (le_abs_self t))
      rw [intervalIntegral.integral_congr_ae hcongr]; simp
    rw [hleft, hright, add_zero, max_eq_left (by linarith)]
  · have hcongr : Set.EqOn (cardinalBSpline 0) (fun _ ↦ (0 : ℝ))
        (Set.uIcc (x - 1 / 2) (x + 1 / 2)) := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact cardinalBSpline0_eq_zero_of_abs_gt (lt_of_lt_of_le (by linarith [ht.1]) (le_abs_self t))
    rw [intervalIntegral.integral_congr hcongr]; simp [max_eq_right (by linarith : 1 - x ≤ 0)]

private lemma intervalIntegrable_tent (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ max (1 - |t|) 0) volume a b :=
  ((continuous_const.sub continuous_abs).max continuous_const).intervalIntegrable a b

private lemma integral_tent_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    ∫ t in a..b, max (1 - |t|) 0 = (b - a) - (b ^ 2 - a ^ 2) / 2 := by
  have hcongr : Set.EqOn (fun t : ℝ ↦ max (1 - |t|) 0) (fun t ↦ 1 - t) (Set.uIcc a b) :=
    fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht; dsimp only
      rw [abs_of_nonneg (by linarith [ht.1]), max_eq_left (by linarith [ht.2])]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (f := fun _ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t)
      intervalIntegrable_const (continuous_id.intervalIntegrable a b)]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_id]

/-- Central value $B_2(0) = 3/4$. -/
theorem cardinalBSpline_two_zero : cardinalBSpline 2 0 = 3 / 4 := by
  rw [cardinalBSpline_succ_eq_intervalIntegral]; simp_rw [cardinalBSpline_one_eq]
  rw [show (0 - 1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, show (0 + 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_tent _ 0) (intervalIntegrable_tent 0 _)]
  have hsym : ∫ t in (-(1 / 2 : ℝ))..0, max (1 - |t|) 0 =
      ∫ t in (0 : ℝ)..(1 / 2), max (1 - |t|) 0 := by
    simpa using (intervalIntegral.integral_comp_neg
      (f := fun t : ℝ ↦ max (1 - |t|) 0) (a := (0 : ℝ)) (b := 1 / 2)).symm
  rw [hsym, ← two_mul, integral_tent_Icc le_rfl (by norm_num) (by norm_num)]; norm_num

/-- Lattice value $B_2(1) = 1/8$. -/
theorem cardinalBSpline_two_one : cardinalBSpline 2 1 = 1 / 8 := by
  rw [cardinalBSpline_succ_eq_intervalIntegral]; simp_rw [cardinalBSpline_one_eq]
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_tent (1 / 2) 1) (intervalIntegrable_tent 1 (3 / 2)),
    integral_tent_Icc (by norm_num) (by norm_num) le_rfl]
  have hcongr : Set.EqOn (fun t : ℝ ↦ max (1 - |t|) 0) (fun _ ↦ 0)
      (Set.uIcc (1 : ℝ) (3 / 2)) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at ht; dsimp only
    rw [abs_of_nonneg (by linarith [ht.1]), max_eq_right (by linarith [ht.1])]
  rw [intervalIntegral.integral_congr hcongr]; norm_num

/-- Lattice value $B_2(-1) = 1/8$. -/
theorem cardinalBSpline_two_neg_one : cardinalBSpline 2 (-1) = 1 / 8 := by
  rw [cardinalBSpline_even 2 1, cardinalBSpline_two_one]

/-- Half-integer value $B_2(1/2) = 1/2$. -/
theorem cardinalBSpline_two_half : cardinalBSpline 2 (1 / 2) = 1 / 2 := by
  rw [cardinalBSpline_succ_eq_intervalIntegral]; simp_rw [cardinalBSpline_one_eq]
  rw [show (1 / 2 - 1 / 2 : ℝ) = 0 by norm_num, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num,
    integral_tent_Icc le_rfl zero_le_one le_rfl]; norm_num

/-- Strict positivity $0 < B_2(1/2)$. -/
theorem cardinalBSpline_two_half_pos : 0 < cardinalBSpline 2 (1 / 2) := by
  rw [cardinalBSpline_two_half]; norm_num

/-- Second discrete algebraic moment of $B_2$ equals $1/4$ identically. -/
theorem cardinalBSpline_two_moment_two (u : ℝ) :
    (∑' k : ℤ, ((k : ℝ) - u) ^ 2 * cardinalBSpline 2 (u - k)) = 1 / 4 := by
  obtain ⟨c, hc⟩ := cardinalBSpline_moment_eq_const (n := 2) (by norm_num) (r := 2) le_rfl
  rw [hc u, ← hc 0]
  have hsum : (∑' k : ℤ, ((k : ℝ) - 0) ^ 2 * cardinalBSpline 2 (0 - k)) =
      ∑ k ∈ ({-1, 0, 1} : Finset ℤ), ((k : ℝ) - 0) ^ 2 * cardinalBSpline 2 (0 - k) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hgt : (2 + 1 : ℝ) / 2 < |(0 : ℝ) - k| := by
      rw [zero_sub, abs_neg]
      rcases (by omega : k ≤ -2 ∨ 2 ≤ k) with hk_neg | hk_pos
      · have : (k : ℝ) ≤ -2 := by exact_mod_cast hk_neg
        linarith [neg_le_abs (k : ℝ)]
      · have : (2 : ℝ) ≤ k := by exact_mod_cast hk_pos
        linarith [le_abs_self (k : ℝ)]
    rw [cardinalBSpline_eq_zero_of_abs_gt hgt, mul_zero]
  rw [hsum, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, sub_zero, zero_sub, neg_neg]
  rw [cardinalBSpline_two_one, cardinalBSpline_two_zero, cardinalBSpline_two_neg_one]; norm_num

end Papers.arxiv_2506_02468

end
