/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07386.StochasticResetting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Conditional Splitting Probabilities and Optimal Resetting Rate

Formalization of the conditional splitting probability analysis of Section 4.3
(`\label{ss:resetting}`) of Sezik, Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi,
*Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*
(arXiv:2508.07386), building on `Papers.«arxiv-2508.07386».StochasticResetting`:

1. **Conditional splitting probabilities (`\label{eq:CSPresetting2}`) & partial monotonicity**:
   `resettingCondSplit`, `resettingCondSplitAtLeastOnce`, coincidence with
   `condSplitPointwise Measure.count`, series normalization, strict positivity, universal
   monotonicity and exact exponential decay ratio for $n \ge 1$, the sharp $n = 0$ vs $n = 1$
   comparison equivalence, and the counterexample at $(1, 4, 2, 0, \mathrm{left}, 9/10)$.
2. **Rare- and frequent-reset limits, non-monotonicity, optimal rate, & mean reset count
   (`main.tex:734--735`, Fig. 8b)**: vanishing of $\Pi(n \mid \sigma L / 2)$ as $r \to 0^+$ and
   $r \to \infty$ for $n \ge 1$, continuity on $(0, \infty)$, non-monotonicity in $r$ and $\alpha$,
   existence of strictly positive global maximizers $r^*(n) > 0$ and $\alpha^*(n) > 0$, closed-form
   conditional mean reset count $\sum_{n=0}^\infty n \Pi(n \mid \sigma L / 2)$, and nontrivial
   dependence on $x_0$ and $\sigma$.
3. **Non-vacuity witnesses**: Figure 7 plotted regime
   `(D = 1/5, r = 2, L = 1, P_r = \delta_{1/5})` (`\alpha = \sqrt{10}`) and caption regime
   `(D = 1, r = 2, L = 1, P_r = \delta_{1/5})` (`\alpha = \sqrt{2}`), verifying the exact
   reversal of `\pi_R^1(0)` vs `\pi_0^{\pm 1}(0)` across the two parameterizations.

## Main declarations

* `Papers.«arxiv-2508.07386».resettingCondSplit`,
  `Papers.«arxiv-2508.07386».resettingCondSplitAtLeastOnce`,
  `Papers.«arxiv-2508.07386».marginalSplit_resettingJoint`,
  `Papers.«arxiv-2508.07386».condSplitPointwise_resettingJoint`,
  `Papers.«arxiv-2508.07386».hasSum_resettingCondSplit`,
  `Papers.«arxiv-2508.07386».resettingCondSplit_zero_add_atLeastOnce_eq_one`,
  `Papers.«arxiv-2508.07386».tsum_resettingCondSplit_eq_one`.
* `Papers.«arxiv-2508.07386».resettingJoint_nonneg`,
  `Papers.«arxiv-2508.07386».resettingCondSplit_pos`,
  `Papers.«arxiv-2508.07386».resettingCondSplit_succ_div_eq`,
  `Papers.«arxiv-2508.07386».resettingCondSplit_succ_eq_one_mul_pow`,
  `Papers.«arxiv-2508.07386».resettingJoint_succ_le_of_one_le`,
  `Papers.«arxiv-2508.07386».resettingCondSplit_succ_le_of_one_le`,
  `Papers.«arxiv-2508.07386».resettingCondSplit_succ_lt_of_one_le`,
  `Papers.«arxiv-2508.07386».resettingJoint_one_le_zero_iff`,
  `Papers.«arxiv-2508.07386».resettingCondSplit_one_le_zero_iff`,
  `Papers.«arxiv-2508.07386».resettingJoint_zero_lt_one_counterexample`,
  `Papers.«arxiv-2508.07386».resettingCondSplit_zero_lt_one_counterexample`.
* `Papers.«arxiv-2508.07386».tendsto_resettingCondSplit_r_nhdsWithin_zero`,
  `Papers.«arxiv-2508.07386».tendsto_resettingCondSplit_r_atTop`,
  `Papers.«arxiv-2508.07386».continuousOn_resettingCondSplit_r`,
  `Papers.«arxiv-2508.07386».exists_isMaxOn_resettingCondSplit_r`,
  `Papers.«arxiv-2508.07386».exists_isMaxOn_resettingCondSplit_alpha`,
  `Papers.«arxiv-2508.07386».not_monotoneOn_resettingCondSplit_r`,
  `Papers.«arxiv-2508.07386».not_antitoneOn_resettingCondSplit_r`,
  `Papers.«arxiv-2508.07386».not_monotoneOn_resettingCondSplit_alpha`,
  `Papers.«arxiv-2508.07386».not_antitoneOn_resettingCondSplit_alpha`,
  `Papers.«arxiv-2508.07386».hasSum_coe_mul_resettingCondSplit`,
  `Papers.«arxiv-2508.07386».tsum_coe_mul_resettingCondSplit`,
  `Papers.«arxiv-2508.07386».tsum_coe_mul_resettingCondSplit_lt_neg_mid`,
  `Papers.«arxiv-2508.07386».tsum_coe_mul_resettingCondSplit_left_ne_right_iff`,
  `Papers.«arxiv-2508.07386».exists_mem_Ioo_tsum_coe_mul_resettingCondSplit_left_ne_right`,
  `Papers.«arxiv-2508.07386».exists_resetting_splitting_witness`.

## Source correspondence

* `main.tex` (`\label{ss:resetting}`, lines 698--706, 731--749):
  * `\label{eq:CSPresetting2}`, lines 731--739: `resettingCondSplit`,
    `resettingCondSplitAtLeastOnce`, `marginalSplit_resettingJoint`,
    `condSplitPointwise_resettingJoint`, `hasSum_resettingCondSplit`,
    `tsum_resettingCondSplit_eq_one`.
  * Lines 698, 703--704, 735: `resettingJoint_succ_le_of_one_le`,
    `resettingCondSplit_succ_le_of_one_le`, `resettingJoint_one_le_zero_iff`,
    `resettingCondSplit_one_le_zero_iff`, `resettingJoint_zero_lt_one_counterexample`,
    `resettingCondSplit_zero_lt_one_counterexample`.
  * Lines 734--735 & Fig. 8b: `resettingCondSplit_succ_div_eq`,
    `resettingCondSplit_succ_eq_one_mul_pow`, `tendsto_resettingCondSplit_r_nhdsWithin_zero`,
    `tendsto_resettingCondSplit_r_atTop`, `continuousOn_resettingCondSplit_r`,
    `exists_isMaxOn_resettingCondSplit_r`, `exists_isMaxOn_resettingCondSplit_alpha`,
    `not_monotoneOn_resettingCondSplit_r`, `not_antitoneOn_resettingCondSplit_r`,
    `hasSum_coe_mul_resettingCondSplit`, `tsum_coe_mul_resettingCondSplit`,
    `tsum_coe_mul_resettingCondSplit_lt_neg_mid`,
    `exists_mem_Ioo_tsum_coe_mul_resettingCondSplit_left_ne_right`.
  * Fig. 7 parameter regimes (`D = 1/5` plotted and `D = 1` caption):
    `exists_resetting_splitting_witness`.

## Formalization notes

* `main.tex:698, 735` assert universal monotonicity in `n \ge 0` with mode at `n = 0`.
  Monotonicity holds for `n \ge 1` (`resettingJoint_succ_le_of_one_le`,
  `resettingCondSplit_succ_le_of_one_le`), while `n = 0` vs `n = 1` obeys
  `resettingJoint_one_le_zero_iff` and fails at
  `(D, r, L, x_r, \sigma, x) = (1, 4, 2, 0, -1, 9/10)`
  (`resettingJoint_zero_lt_one_counterexample`, `resettingCondSplit_zero_lt_one_counterexample`).
* `main.tex:704` caption states `D = 1`, whereas `Figures/CSP_resetting_Dx_0.2_r_2_L_1_xr_0.2.pdf`
  plots `D = 0.2 = 1/5` (see `README.md#formalization-notes` Section 7 and
  `resetting_fig7_diffusivity_separation`
  in `RatchetErrataCounterexamples.lean`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

private lemma continuous_cosh_mul (α : ℝ) : Continuous (fun x : ℝ ↦ Real.cosh (α * x)) :=
  Real.continuous_cosh.comp (continuous_const.mul continuous_id)

/-! ### 1. Conditional Splitting Probabilities and Partial Monotonicity -/

section ConditionalSplittingAndMonotonicity

/-- Conditional splitting probability `\Pi(n \mid \sigma L / 2)` (`\eqref{eq:CSPresetting2}`). -/
def resettingCondSplit (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (n : ℕ) (x : ℝ) : ℝ :=
  resettingJoint Pr D r L s n x /
    (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x)

lemma resettingCondSplit_def : resettingCondSplit = fun Pr D r L s n x ↦
    resettingJoint Pr D r L s n x /
      (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x) := by rfl

@[simp, grind =] lemma resettingCondSplit_apply (Pr : Measure ℝ) (D r L : ℝ)
    (s : SplitSide) (n : ℕ) (x : ℝ) : resettingCondSplit Pr D r L s n x =
    resettingJoint Pr D r L s n x /
      (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x) := by rfl

/-- Conditional splitting probability `\Pi(R \mid \sigma L / 2)` (`main.tex:738`). -/
def resettingCondSplitAtLeastOnce (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (x : ℝ) : ℝ :=
  resettingJointAtLeastOnce Pr D r L s x /
    (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x)

lemma resettingCondSplitAtLeastOnce_def : resettingCondSplitAtLeastOnce = fun Pr D r L s x ↦
    resettingJointAtLeastOnce Pr D r L s x /
      (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x) := by rfl

@[simp, grind =] lemma resettingCondSplitAtLeastOnce_apply (Pr : Measure ℝ) (D r L : ℝ)
    (s : SplitSide) (x : ℝ) : resettingCondSplitAtLeastOnce Pr D r L s x =
    resettingJointAtLeastOnce Pr D r L s x /
      (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x) := by rfl

/-- Coincidence of `marginalSplit Measure.count` on `resettingJoint` with
`\pi^\sigma_0(x) + \pi^\sigma_R(x)`. -/
theorem marginalSplit_resettingJoint {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hL : 0 ≤ L) (s : SplitSide) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (x : ℝ)
    (y₀ : ℕ) :
    marginalSplit Measure.count (fun s' n z _ ↦ resettingJoint Pr D r L s' n z) s x y₀ =
      resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x := by
  have hsum : Summable (fun n : ℕ ↦ ‖resettingJoint Pr D r L s n x‖) := by
    refine (summable_nat_add_iff 1).mp ?_
    set M := Real.cosh (resettingInvLength D r * L / 2)
    set C := ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr
    set A := ∫ x', resettingJointZero D r L s x' ∂Pr
    set q := 1 - C / M
    have hM_pos : 0 < M := Real.cosh_pos _
    have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hM_pos).mpr
      (integral_cosh_resettingInvLength_le D r hL hPr))
    have hC_ge := one_le_integral_cosh_resettingInvLength D r hPr
    have hq1 : q < 1 := sub_lt_self 1 (div_pos (by linarith) hM_pos)
    refine ((summable_geometric_of_lt_one hq0 hq1).mul_left
      |A * (1 - Real.cosh (resettingInvLength D r * x) / M)|).congr fun n ↦ ?_
    rw [resettingJoint_succ, resettingPrefactor_apply, Real.norm_eq_abs]
    calc |A * (1 - Real.cosh (resettingInvLength D r * x) / M)| * q ^ n
        = |A * (1 - Real.cosh (resettingInvLength D r * x) / M)| * |q ^ n| := by
          rw [abs_of_nonneg (pow_nonneg hq0 n)]
      _ = |A * (1 - Real.cosh (resettingInvLength D r * x) / M) * q ^ n| := (abs_mul _ _).symm
      _ = |A * q ^ n * (1 - Real.cosh (resettingInvLength D r * x) / M)| := by congr 1; ring
  rw [marginalSplit_apply, integral_countable (integrable_count_iff.mpr hsum)]
  simp only [count_real_singleton, one_smul]
  exact tsum_resettingJoint_all hL s hPr x

/-- Coincidence of `resettingCondSplit` with `condSplitPointwise Measure.count`
(`\eqref{eq:CSPresetting2}`). -/
theorem condSplitPointwise_resettingJoint {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hL : 0 ≤ L) (s : SplitSide) (n : ℕ) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2))
    (x : ℝ) (y₀ : ℕ) :
    condSplitPointwise Measure.count (fun s' k z _ ↦ resettingJoint Pr D r L s' k z) s n x y₀ =
      resettingCondSplit Pr D r L s n x := by
  rw [condSplitPointwise_apply, marginalSplit_resettingJoint hL s hPr x y₀,
    resettingCondSplit_apply]

/-- Geometric summation `\sum_{n=1}^\infty \Pi(n \mid \sigma L / 2) = \Pi(R \mid \sigma L / 2)`.
-/
theorem hasSum_resettingCondSplit {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (x : ℝ) :
    HasSum (fun n : ℕ ↦ resettingCondSplit Pr D r L s (n + 1) x)
      (resettingCondSplitAtLeastOnce Pr D r L s x) := by
  simpa only [resettingCondSplit_apply, resettingCondSplitAtLeastOnce_apply] using
    (hasSum_resettingJoint hD hr hL s hPr x).div_const
      (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x)

/-- Two-part conditional normalization `\Pi(0 \mid \sigma L / 2) + \Pi(R \mid \sigma L / 2) = 1`.
-/
theorem resettingCondSplit_zero_add_atLeastOnce_eq_one {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    resettingCondSplit Pr D r L s 0 x + resettingCondSplitAtLeastOnce Pr D r L s x = 1 := by
  have hden_pos := add_pos_of_pos_of_nonneg (resettingJointZero_pos hD hr hL s hx)
    (resettingJointAtLeastOnce_nonneg hD hr hL s hPr (Ioo_subset_Icc_self hx))
  rw [resettingCondSplit_apply, resettingJoint_zero, resettingCondSplitAtLeastOnce_apply,
    ← add_div, div_self hden_pos.ne']

/-- Full conditional normalization `\sum_{n=0}^\infty \Pi(n \mid \sigma L / 2) = 1` on
`(-L/2, L/2)`. -/
theorem tsum_resettingCondSplit_eq_one {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L x : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    ∑' n : ℕ, resettingCondSplit Pr D r L s n x = 1 := by
  have hs := hasSum_resettingCondSplit hD hr hL s hPr x
  have hsum : Summable (fun n : ℕ ↦ resettingCondSplit Pr D r L s n x) :=
    (summable_nat_add_iff 1).mp (by simpa only [add_comm] using hs.summable)
  rw [hsum.tsum_eq_zero_add, hs.tsum_eq]
  exact resettingCondSplit_zero_add_atLeastOnce_eq_one hD hr hL s
    (hPr.mono fun _ h ↦ Ioo_subset_Icc_self h) hx

private lemma resettingJoint_succ_nonneg {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) (k : ℕ)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Icc (-L / 2) (L / 2)) :
    0 ≤ resettingJoint Pr D r L s (k + 1) x := by
  have hα := resettingInvLength_pos hD hr
  have hA := integral_resettingJointZero_nonneg hD hr hL s hPr
  have hq : 0 ≤ 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
      Real.cosh (resettingInvLength D r * L / 2) :=
    sub_nonneg.mpr ((div_le_one (Real.cosh_pos _)).mpr
      (integral_cosh_resettingInvLength_le D r hL.le hPr))
  have hfx : 0 ≤ 1 - Real.cosh (resettingInvLength D r * x) /
      Real.cosh (resettingInvLength D r * L / 2) :=
    sub_nonneg.mpr ((div_le_one (Real.cosh_pos _)).mpr (cosh_mul_le_cosh hα.le hL.le hx))
  rw [resettingJoint_succ, resettingPrefactor_apply]
  exact mul_nonneg (mul_nonneg hA (pow_nonneg hq k)) hfx

/-- Nonnegativity `0 ≤ \pi^\sigma_n(x)` on `[-L/2, L/2]` for all `n : ℕ`. -/
theorem resettingJoint_nonneg {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) (n : ℕ)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Icc (-L / 2) (L / 2)) :
    0 ≤ resettingJoint Pr D r L s n x := by
  cases n with
  | zero => rw [resettingJoint_zero]; exact resettingJointZero_nonneg hD hr hL s hx
  | succ k => exact resettingJoint_succ_nonneg hD hr hL s k hPr hx

/-- Strict interior positivity `0 < \Pi(n \mid \sigma L / 2)` for `x ∈ (-L / 2, L / 2)` and `P_r`
supported in `(-L / 2, L / 2)`. -/
theorem resettingCondSplit_pos {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) (n : ℕ)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    0 < resettingCondSplit Pr D r L s n x := by
  have hIcc := hPr.mono fun _ hx' ↦ Ioo_subset_Icc_self hx'
  have hden := add_pos_of_pos_of_nonneg (resettingJointZero_pos hD hr hL s hx)
    (resettingJointAtLeastOnce_nonneg hD hr hL s hIcc (Ioo_subset_Icc_self hx))
  rw [resettingCondSplit_apply]
  refine div_pos ?_ hden
  cases n with
  | zero => rw [resettingJoint_zero]; exact resettingJointZero_pos hD hr hL s hx
  | succ k =>
    have hα := resettingInvLength_pos hD hr
    have hq_pos : 0 < 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2) :=
      sub_pos.mpr ((div_lt_one (Real.cosh_pos _)).mpr
        (integral_cosh_resettingInvLength_lt hD hr hL hPr))
    have hfx_pos : 0 < 1 - Real.cosh (resettingInvLength D r * x) /
        Real.cosh (resettingInvLength D r * L / 2) :=
      sub_pos.mpr ((div_lt_one (Real.cosh_pos _)).mpr (cosh_mul_lt_cosh hα hL hx))
    rw [resettingJoint_succ, resettingPrefactor_apply]
    exact mul_pos (mul_pos (integral_resettingJointZero_pos hD hr hL s hPr) (pow_pos hq_pos k))
      hfx_pos

/-- **Exact exponential decay ratio for `n ≥ 1`** (`main.tex:734`, `\eqref{eq:fullCSPresetting3}`):
`\Pi(n + 1 \mid \sigma L / 2) / \Pi(n \mid \sigma L / 2) = q` independently of `n` and `x`. -/
theorem resettingCondSplit_succ_div_eq {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) {n : ℕ}
    (hn : 1 ≤ n) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    resettingCondSplit Pr D r L s (n + 1) x / resettingCondSplit Pr D r L s n x =
      1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hIcc := hPr.mono fun _ hx' ↦ Ioo_subset_Icc_self hx'
  have hden := add_pos_of_pos_of_nonneg (resettingJointZero_pos hD hr hL s hx)
    (resettingJointAtLeastOnce_nonneg hD hr hL s hIcc (Ioo_subset_Icc_self hx))
  have hpos := resettingCondSplit_pos hD hr hL s (k + 1) hPr hx
  rw [resettingCondSplit_apply] at hpos
  rw [resettingCondSplit_apply, resettingCondSplit_apply]
  have hnum_ne : resettingJoint Pr D r L s (k + 1) x ≠ 0 := by
    intro hz; rw [hz, zero_div] at hpos; exact hpos.false
  have hmul : resettingJoint Pr D r L s (k + 1 + 1) x =
      (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2)) *
        resettingJoint Pr D r L s (k + 1) x := by
    rw [resettingJoint_succ, resettingJoint_succ, resettingPrefactor_apply,
      resettingPrefactor_apply, pow_succ]
    ring
  rw [hmul, div_div_div_cancel_right₀ hden.ne', Nat.succ_eq_add_one,
    mul_div_cancel_right₀ _ hnum_ne]

/-- Exact geometric-decay formula `\Pi(m + 1 \mid \sigma L / 2) = \Pi(1 \mid \sigma L / 2) * q^m`
(`main.tex:734`). -/
theorem resettingCondSplit_succ_eq_one_mul_pow (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide)
    (m : ℕ) (x : ℝ) :
    resettingCondSplit Pr D r L s (m + 1) x =
      resettingCondSplit Pr D r L s 1 x *
        (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
          Real.cosh (resettingInvLength D r * L / 2)) ^ m := by
  rw [resettingCondSplit_apply, resettingCondSplit_apply, resettingJoint_succ,
    resettingJoint_succ, resettingPrefactor_apply, resettingPrefactor_apply, pow_zero, mul_one]
  ring

/-- **Universal monotonicity for `n ≥ 1`**: `\pi^\sigma_{n+1}(x) ≤ \pi^\sigma_n(x)`. -/
theorem resettingJoint_succ_le_of_one_le {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    {n : ℕ} (hn : 1 ≤ n) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2))
    (hx : x ∈ Icc (-L / 2) (L / 2)) :
    resettingJoint Pr D r L s (n + 1) x ≤ resettingJoint Pr D r L s n x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  set q := 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
    Real.cosh (resettingInvLength D r * L / 2)
  have hq_le : q ≤ 1 := by
    have hC := one_le_integral_cosh_resettingInvLength D r hPr
    linarith [div_pos (show 0 < ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr by linarith)
      (Real.cosh_pos (resettingInvLength D r * L / 2))]
  have hnn := resettingJoint_succ_nonneg hD hr hL s k hPr hx
  have hmul : resettingJoint Pr D r L s (k + 1 + 1) x =
      q * resettingJoint Pr D r L s (k + 1) x := by
    rw [resettingJoint_succ, resettingJoint_succ, resettingPrefactor_apply,
      resettingPrefactor_apply, pow_succ]
    dsimp only [q]; ring
  rw [hmul]; exact (mul_le_mul_of_nonneg_right hq_le hnn).trans_eq (one_mul _)

/-- **Universal conditional monotonicity for `n ≥ 1`**:
`\Pi(n + 1 \mid \sigma L / 2) ≤ \Pi(n \mid \sigma L / 2)`. -/
theorem resettingCondSplit_succ_le_of_one_le {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    {n : ℕ} (hn : 1 ≤ n) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2))
    (hx : x ∈ Icc (-L / 2) (L / 2)) :
    resettingCondSplit Pr D r L s (n + 1) x ≤ resettingCondSplit Pr D r L s n x := by
  have hden := add_nonneg (resettingJointZero_nonneg hD hr hL s hx)
    (resettingJointAtLeastOnce_nonneg hD hr hL s hPr hx)
  rw [resettingCondSplit_apply, resettingCondSplit_apply]
  exact div_le_div_of_nonneg_right (resettingJoint_succ_le_of_one_le hD hr hL s hn hPr hx) hden

/-- Strict conditional monotonicity `\Pi(n + 1 \mid \sigma L / 2) < \Pi(n \mid \sigma L / 2)` for
`n ≥ 1`, `x ∈ (-L / 2, L / 2)`, and `P_r` supported in `(-L / 2, L / 2)` (`main.tex:734`). -/
theorem resettingCondSplit_succ_lt_of_one_le {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    {n : ℕ} (hn : 1 ≤ n) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2))
    (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    resettingCondSplit Pr D r L s (n + 1) x < resettingCondSplit Pr D r L s n x := by
  have hIcc := hPr.mono fun _ hx' ↦ Ioo_subset_Icc_self hx'
  have hC := one_le_integral_cosh_resettingInvLength D r hIcc
  have hq_lt : 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
      Real.cosh (resettingInvLength D r * L / 2) < 1 :=
    sub_lt_self 1 (div_pos (by linarith) (Real.cosh_pos _))
  have hpos := resettingCondSplit_pos hD hr hL s n hPr hx
  have hdiv := resettingCondSplit_succ_div_eq hD hr hL s hn hPr hx
  rw [div_eq_iff hpos.ne'] at hdiv
  nlinarith [hdiv]

/-- Sharp comparison equivalence between `n = 0` and `n = 1` for `resettingJoint`. -/
theorem resettingJoint_one_le_zero_iff (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (x : ℝ) :
    resettingJoint Pr D r L s 1 x ≤ resettingJoint Pr D r L s 0 x ↔
      resettingPrefactor Pr D r L s 0 *
        (1 - Real.cosh (resettingInvLength D r * x) /
          Real.cosh (resettingInvLength D r * L / 2)) ≤ resettingJointZero D r L s x := by
  rw [resettingJoint_succ, resettingJoint_zero]

/-- Sharp comparison equivalence between `n = 0` and `n = 1` for `resettingCondSplit` on
`(-L/2, L/2)`. -/
theorem resettingCondSplit_one_le_zero_iff {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    resettingCondSplit Pr D r L s 1 x ≤ resettingCondSplit Pr D r L s 0 x ↔
      resettingPrefactor Pr D r L s 0 *
        (1 - Real.cosh (resettingInvLength D r * x) /
          Real.cosh (resettingInvLength D r * L / 2)) ≤ resettingJointZero D r L s x := by
  have hden_pos := add_pos_of_pos_of_nonneg (resettingJointZero_pos hD hr hL s hx)
    (resettingJointAtLeastOnce_nonneg hD hr hL s hPr (Ioo_subset_Icc_self hx))
  rw [resettingCondSplit_apply, resettingCondSplit_apply, div_le_div_iff_of_pos_right hden_pos]
  exact resettingJoint_one_le_zero_iff Pr D r L s x

/-- **Counterexample to universal monotonicity at `n = 0`** (`main.tex:698, 735`):
`\pi^-_0(9/10) < \pi^-_1(9/10)` at `(D, r, L, x_r) = (1, 4, 2, 0)`. -/
theorem resettingJoint_zero_lt_one_counterexample :
    resettingJoint (Measure.dirac 0) 1 4 2 .left 0 (9 / 10) <
      resettingJoint (Measure.dirac 0) 1 4 2 .left 1 (9 / 10) := by
  have hα : resettingInvLength 1 4 = 2 := by
    rw [resettingInvLength_apply, show (4 : ℝ) / 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsh4 : 0 < Real.sinh 4 := Real.sinh_pos_iff.mpr (by norm_num)
  have hu_ge : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
  have hu_inv_ge : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
  have hu_pos : 0 < Real.exp (1 / 5) := Real.exp_pos _
  have hu_le : Real.exp (1 / 5) ≤ 5 / 4 := by
    rw [show (5 / 4 : ℝ) = (4 / 5)⁻¹ by norm_num, ← inv_inv (Real.exp (1 / 5)), ← Real.exp_neg]
    exact inv_anti₀ (by norm_num) hu_inv_ge
  have hu_inv_le : (Real.exp (1 / 5))⁻¹ ≤ 5 / 6 := by
    rw [show (5 / 6 : ℝ) = (6 / 5)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hu_ge
  have hpow10_ge : (6 : ℝ) < Real.exp 2 := by
    have h1 := pow_le_pow_left₀ (by norm_num) hu_ge 10
    have h2 : Real.exp (1 / 5) ^ 10 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (6 : ℝ) < (6 / 5 : ℝ) ^ 10 by norm_num]
  have hpow10_inv_le : Real.exp (-2) < 1 / 5 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) hu_inv_le 10
    have h2 : (Real.exp (1 / 5))⁻¹ ^ 10 = Real.exp (-2) := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    linarith [show (5 / 6 : ℝ) ^ 10 < (1 / 5 : ℝ) by norm_num]
  have hpow19_inv_le : (Real.exp (1 / 5))⁻¹ ^ 19 < 1 / 20 := by
    have h1 := pow_le_pow_left₀ (inv_nonneg.mpr hu_pos.le) hu_inv_le 19
    linarith [show (5 / 6 : ℝ) ^ 19 < (1 / 20 : ℝ) by norm_num]
  have hsh02 : Real.sinh (1 / 5) ≤ 9 / 40 := by rw [Real.sinh_eq]; linarith
  have hsh2 : (29 / 10 : ℝ) < Real.sinh 2 := by rw [Real.sinh_eq]; linarith
  have hch_ratio : Real.cosh (9 / 5) / Real.cosh 2 < 53 / 60 := by
    have he1 : Real.exp (9 / 5) = Real.exp 2 * (Real.exp (1 / 5))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; ring_nf
    have he2 : Real.exp (-(9 / 5)) = Real.exp 2 * (Real.exp (1 / 5))⁻¹ ^ 19 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    have he3 : Real.exp (-2) = Real.exp 2 * (Real.exp (1 / 5))⁻¹ ^ 20 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [show Real.cosh (9 / 5) =
        Real.exp 2 * ((Real.exp (1 / 5))⁻¹ + (Real.exp (1 / 5))⁻¹ ^ 19) / 2 by
        rw [Real.cosh_eq, he1, he2]; ring,
      show Real.cosh 2 = Real.exp 2 * (1 + (Real.exp (1 / 5))⁻¹ ^ 20) / 2 by
        rw [Real.cosh_eq, he3]; ring,
      div_div_div_cancel_right₀ two_ne_zero, mul_div_mul_left _ _ (Real.exp_pos 2).ne']
    calc ((Real.exp (1 / 5))⁻¹ + (Real.exp (1 / 5))⁻¹ ^ 19) /
          (1 + (Real.exp (1 / 5))⁻¹ ^ 20)
        ≤ ((Real.exp (1 / 5))⁻¹ + (Real.exp (1 / 5))⁻¹ ^ 19) / 1 :=
          div_le_div_of_nonneg_left (by positivity) zero_lt_one
            (le_add_of_nonneg_right (by positivity))
      _ < 53 / 60 := by rw [div_one]; linarith
  have hprod : Real.sinh (1 / 5) < Real.sinh 2 * (1 - Real.cosh (9 / 5) / Real.cosh 2) := by
    have h2 := mul_lt_mul' hsh2.le (show (7 / 60 : ℝ) < 1 - Real.cosh (9 / 5) / Real.cosh 2 by
      linarith) (by norm_num) (by linarith)
    linarith
  rw [resettingJoint_zero, resettingJoint_succ, resettingPrefactor_apply, pow_zero, mul_one,
    integral_dirac, resettingJointZero_apply, resettingJointZero_apply, hα, SplitSide.sign_left]
  rw [show (2 : ℝ) * (2 / 2 + -1 * (9 / 10)) = 1 / 5 by norm_num,
    show (2 : ℝ) * (2 / 2 + -1 * 0) = 2 by norm_num,
    show (2 : ℝ) * 2 = 4 by norm_num, show (4 : ℝ) / 2 = 2 by norm_num,
    show (2 : ℝ) * (9 / 10) = 9 / 5 by norm_num, div_mul_eq_mul_div,
    div_lt_div_iff_of_pos_right hsh4]
  exact hprod

/-- Conditional splitting probability counterexample at `n = 0` vs `n = 1` (`main.tex:735`). -/
theorem resettingCondSplit_zero_lt_one_counterexample :
    resettingCondSplit (Measure.dirac 0) 1 4 2 .left 0 (9 / 10) <
      resettingCondSplit (Measure.dirac 0) 1 4 2 .left 1 (9 / 10) := by
  have hPr : ∀ᵐ x' ∂(Measure.dirac (0 : ℝ)), x' ∈ Icc (-(2 : ℝ) / 2) (2 / 2) := by
    rw [ae_dirac_eq, Filter.eventually_pure]; norm_num
  have hden_pos : 0 < resettingJointZero 1 4 2 .left (9 / 10) +
      resettingJointAtLeastOnce (Measure.dirac 0) 1 4 2 .left (9 / 10) :=
    add_pos_of_pos_of_nonneg
      (resettingJointZero_pos one_pos (by norm_num) (by norm_num) .left (by norm_num))
      (resettingJointAtLeastOnce_nonneg one_pos (by norm_num) (by norm_num) .left hPr
        (by norm_num))
  rw [resettingCondSplit_apply, resettingCondSplit_apply, div_lt_div_iff_of_pos_right hden_pos]
  exact resettingJoint_zero_lt_one_counterexample

/-! ### 2. Asymptotics and Optimal Resetting Rate -/

/-- For `n ≥ 1`, `resettingCondSplit Pr D r L s n x → 0` as `r → 0⁺` (`main.tex:734`, Fig. 8b). -/
theorem tendsto_resettingCondSplit_r_nhdsWithin_zero {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide) {n : ℕ} (hn : 1 ≤ n)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    Tendsto (fun r ↦ resettingCondSplit Pr D r L s n x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hα_lim : Tendsto (fun r ↦ resettingInvLength D r) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,
      eventually_nhdsWithin_of_forall fun r hr ↦ resettingInvLength_pos hD (mem_Ioi.mp hr)⟩
    have hc : ContinuousAt (fun r : ℝ ↦ Real.sqrt (r / D)) 0 :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_id.div_const D)
    exact (by simpa [resettingInvLength_apply] using hc.tendsto :
      Tendsto (fun r ↦ resettingInvLength D r) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
  have hpi0_lim : Tendsto (fun r ↦ resettingJointZero D r L s x) (𝓝[>] 0)
      (𝓝 ((L / 2 + s.sign * x) / L)) := by
    have h1 : Tendsto (fun α ↦ Real.sinh (α * (L / 2 + s.sign * x)) / Real.sinh (α * L))
        (𝓝[>] 0) (𝓝 ((L / 2 + s.sign * x) / L)) := by
      refine ((tendsto_sinh_mul_div_self _).div (tendsto_sinh_mul_div_self L) hL.ne').congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      rw [Pi.div_apply, div_div_div_cancel_right₀ (mem_Ioi.mp hα).ne']
    exact (h1.comp hα_lim).congr fun r ↦ by simp [resettingJointZero_apply]
  have hfac_lim : Tendsto (fun r ↦ 1 - Real.cosh (resettingInvLength D r * x) /
      Real.cosh (resettingInvLength D r * L / 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun α : ℝ ↦ 1 - Real.cosh (α * x) / Real.cosh (α * L / 2)) 0 :=
      continuousAt_const.sub ((Real.continuous_cosh.continuousAt.comp
        (continuousAt_id.mul continuousAt_const)).div (Real.continuous_cosh.continuousAt.comp
        ((continuousAt_id.mul continuousAt_const).div_const 2)) (by norm_num))
    exact (by simpa using hc.tendsto : Tendsto (fun α : ℝ ↦
      1 - Real.cosh (α * x) / Real.cosh (α * L / 2)) (𝓝 0) (𝓝 0)).comp
      (tendsto_nhdsWithin_iff.mp hα_lim).1
  have hlim_pos : 0 < (L / 2 + s.sign * x) / L :=
    div_pos (pos_of_mem_Ioo_mid s hx).1 hL
  have hub_lim : Tendsto (fun r ↦ (1 - Real.cosh (resettingInvLength D r * x) /
      Real.cosh (resettingInvLength D r * L / 2)) / resettingJointZero D r L s x)
      (𝓝[>] 0) (𝓝 0) := by
    have hdiv := (hfac_lim.div hpi0_lim hlim_pos.ne').congr fun _ ↦ rfl
    rwa [zero_div] at hdiv
  refine squeeze_zero' ?_ ?_ hub_lim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := mem_Ioi.mp hr
    rw [resettingCondSplit_apply]
    exact div_nonneg (resettingJoint_nonneg hD hr' hL s (m + 1) hPr (Ioo_subset_Icc_self hx))
      (add_nonneg (resettingJointZero_pos hD hr' hL s hx).le
        (resettingJointAtLeastOnce_nonneg hD hr' hL s hPr (Ioo_subset_Icc_self hx)))
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := mem_Ioi.mp hr
    have hα : 0 < resettingInvLength D r := resettingInvLength_pos hD hr'
    have hpi0 := resettingJointZero_pos hD hr' hL s hx
    have hpiR := resettingJointAtLeastOnce_nonneg hD hr' hL s hPr (Ioo_subset_Icc_self hx)
    have h1mc_nn : 0 ≤ 1 - Real.cosh (resettingInvLength D r * x) /
        Real.cosh (resettingInvLength D r * L / 2) :=
      sub_nonneg.mpr ((div_le_one (Real.cosh_pos _)).mpr
        (cosh_mul_le_cosh hα.le hL.le (Ioo_subset_Icc_self hx)))
    have hq_nn : 0 ≤ 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2) :=
      sub_nonneg.mpr ((div_le_one (Real.cosh_pos _)).mpr
        (integral_cosh_resettingInvLength_le D r hL.le hPr))
    have hq_le : 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2) ≤ 1 := by
      have hcosh_nn : 0 ≤ ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr :=
        integral_nonneg fun _ ↦ (Real.cosh_pos _).le
      linarith [div_nonneg hcosh_nn (Real.cosh_pos (resettingInvLength D r * L / 2)).le]
    have h0_le : ∫ x', resettingJointZero D r L s x' ∂Pr ≤ 1 := by
      have hle : ∫ x', resettingJointZero D r L s x' ∂Pr ≤ ∫ _ : ℝ, (1 : ℝ) ∂Pr :=
        integral_mono_ae
          (integrable_of_continuous_ae_mem_Icc (continuous_resettingJointZero D r L s) hPr)
          (integrable_const _) (hPr.mono fun x' hx' ↦ by
            rw [resettingJointZero_apply]
            have hsh_pos : 0 < Real.sinh (resettingInvLength D r * L) :=
              Real.sinh_pos_iff.mpr (by positivity)
            exact (div_le_one hsh_pos).mpr (Real.sinh_le_sinh.mpr
              (mul_le_mul_of_nonneg_left (nonneg_of_mem_Icc_mid s hx').2 hα.le)))
      rw [integral_const, probReal_univ, one_smul] at hle
      exact hle
    have hnum_le : resettingJoint Pr D r L s (m + 1) x ≤
        1 - Real.cosh (resettingInvLength D r * x) /
          Real.cosh (resettingInvLength D r * L / 2) := by
      have hpow_le : (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
          Real.cosh (resettingInvLength D r * L / 2)) ^ m ≤ 1 := pow_le_one₀ hq_nn hq_le
      have hcm_le : resettingPrefactor Pr D r L s m ≤ 1 := by
        rw [resettingPrefactor_apply]
        calc (∫ x', resettingJointZero D r L s x' ∂Pr) *
              (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
                Real.cosh (resettingInvLength D r * L / 2)) ^ m
            ≤ 1 * 1 := mul_le_mul h0_le hpow_le (pow_nonneg hq_nn m) zero_le_one
          _ = 1 := one_mul 1
      rw [resettingJoint_succ]
      exact (mul_le_mul_of_nonneg_right hcm_le h1mc_nn).trans_eq (one_mul _)
    rw [resettingCondSplit_apply]
    exact div_le_div₀ h1mc_nn hnum_le hpi0 (le_add_of_nonneg_right hpiR)

/-- For `n ≥ 1`, `resettingCondSplit Pr D r L s n x → 0` as `r → ∞` (`main.tex:734`, Fig. 8b). -/
theorem tendsto_resettingCondSplit_r_atTop {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide) {n : ℕ} (hn : 1 ≤ n)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    Tendsto (fun r ↦ resettingCondSplit Pr D r L s n x) atTop (𝓝 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hPr_Icc := hPr.mono fun _ hx' ↦ Ioo_subset_Icc_self hx'
  have hα_top : Tendsto (fun r ↦ resettingInvLength D r) atTop atTop := by
    rw [resettingInvLength_def]
    exact Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const hD)
  have hub_lim : Tendsto (fun r ↦ ∫ x', Real.cosh (resettingInvLength D r * x') /
      Real.cosh (resettingInvLength D r * L / 2) ∂Pr) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂Pr by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · exact Eventually.of_forall fun r ↦
        ((continuous_cosh_mul _).div_const _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hα : 0 < resettingInvLength D r := resettingInvLength_pos hD hr
      filter_upwards [hPr_Icc] with x' hx'
      rw [Real.norm_of_nonneg (div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)]
      exact (div_le_one (Real.cosh_pos _)).mpr (cosh_mul_le_cosh hα.le hL.le hx')
    · filter_upwards [hPr] with x' hx'
      have hgap : 0 < L / 2 - |x'| :=
        sub_pos.mpr (abs_lt.mpr ⟨by linarith [hx'.1], hx'.2⟩)
      have hexp_lim :
          Tendsto (fun r ↦ 2 * Real.exp (-(resettingInvLength D r * (L / 2 - |x'|))))
            atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (hα_top.atTop_mul_const hgap)).const_mul 2
      refine squeeze_zero' (Eventually.of_forall fun _ ↦
        div_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le) ?_ hexp_lim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hα : 0 < resettingInvLength D r := resettingInvLength_pos hD hr
      have hch_num : Real.cosh (resettingInvLength D r * x') ≤
          Real.exp (resettingInvLength D r * |x'|) := by
        rw [← Real.cosh_abs, abs_mul, abs_of_pos hα, Real.cosh_eq]
        have hle : Real.exp (-(resettingInvLength D r * |x'|)) ≤
            Real.exp (resettingInvLength D r * |x'|) :=
          Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x'])
        linarith
      have hch_den : Real.exp (resettingInvLength D r * L / 2) / 2 ≤
          Real.cosh (resettingInvLength D r * L / 2) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-(resettingInvLength D r * L / 2))]
      calc Real.cosh (resettingInvLength D r * x') / Real.cosh (resettingInvLength D r * L / 2)
          ≤ Real.exp (resettingInvLength D r * |x'|) /
              (Real.exp (resettingInvLength D r * L / 2) / 2) :=
            div_le_div₀ (Real.exp_pos _).le hch_num (by positivity) hch_den
        _ = 2 * Real.exp (-(resettingInvLength D r * (L / 2 - |x'|))) := by
            rw [div_div_eq_mul_div, mul_comm _ 2, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
  refine squeeze_zero' ?_ ?_ hub_lim
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [resettingCondSplit_apply]
    exact div_nonneg (resettingJoint_nonneg hD hr hL s (m + 1) hPr_Icc (Ioo_subset_Icc_self hx))
      (add_nonneg (resettingJointZero_pos hD hr hL s hx).le
        (resettingJointAtLeastOnce_nonneg hD hr hL s hPr_Icc (Ioo_subset_Icc_self hx)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hα : 0 < resettingInvLength D r := resettingInvLength_pos hD hr
    have hpi0 := resettingJointZero_pos hD hr hL s hx
    have hpiR := resettingJointAtLeastOnce_nonneg hD hr hL s hPr_Icc (Ioo_subset_Icc_self hx)
    have hq_nn : 0 ≤ 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2) :=
      sub_nonneg.mpr ((div_le_one (Real.cosh_pos _)).mpr
        (integral_cosh_resettingInvLength_le D r hL.le hPr_Icc))
    have hcosh_int_pos : 0 < ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr :=
      lt_of_lt_of_le zero_lt_one (one_le_integral_cosh_resettingInvLength D r hPr_Icc)
    have hq_le : 1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2) ≤ 1 :=
      sub_le_self 1 (div_nonneg hcosh_int_pos.le (Real.cosh_pos _).le)
    have hpow_le : (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2)) ^ m ≤ 1 := pow_le_one₀ hq_nn hq_le
    have hjoint_eq : resettingJoint Pr D r L s (m + 1) x =
        ((∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
          Real.cosh (resettingInvLength D r * L / 2)) *
        (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
          Real.cosh (resettingInvLength D r * L / 2)) ^ m *
        resettingJointAtLeastOnce Pr D r L s x := by
      rw [resettingJoint_succ, resettingPrefactor_apply, resettingJointAtLeastOnce_apply]
      have hc0 := hcosh_int_pos.ne'
      have hM0 := (Real.cosh_pos (resettingInvLength D r * L / 2)).ne'
      field_simp
    have hjoint_le : resettingJoint Pr D r L s (m + 1) x ≤
        ((∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
          Real.cosh (resettingInvLength D r * L / 2)) *
        (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x) := by
      rw [hjoint_eq]
      have h1 : ((∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
            Real.cosh (resettingInvLength D r * L / 2)) *
          (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
            Real.cosh (resettingInvLength D r * L / 2)) ^ m ≤
          (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
            Real.cosh (resettingInvLength D r * L / 2) :=
        (mul_le_mul_of_nonneg_left hpow_le
          (div_nonneg hcosh_int_pos.le (Real.cosh_pos _).le)).trans_eq (mul_one _)
      exact (mul_le_mul_of_nonneg_right h1 hpiR).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hpi0.le)
          (div_nonneg hcosh_int_pos.le (Real.cosh_pos _).le))
    rw [resettingCondSplit_apply, integral_div, div_le_iff₀ (add_pos_of_pos_of_nonneg hpi0 hpiR)]
    exact hjoint_le

/-- Continuity of `r ↦ resettingCondSplit Pr D r L s n x` on `(0, ∞)`. -/
theorem continuousOn_resettingCondSplit_r {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide) (n : ℕ)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    ContinuousOn (fun r ↦ resettingCondSplit Pr D r L s n x) (Ioi 0) := by
  have hα_cont : Continuous (fun r : ℝ ↦ resettingInvLength D r) := by
    rw [resettingInvLength_def]; exact Real.continuous_sqrt.comp (continuous_id.div_const D)
  have hpi0_cont : ContinuousOn (fun r ↦ resettingJointZero D r L s x) (Ioi 0) := by
    intro r hr
    have hα : 0 < resettingInvLength D r := resettingInvLength_pos hD (mem_Ioi.mp hr)
    have hsh : Real.sinh (resettingInvLength D r * L) ≠ 0 :=
      (Real.sinh_pos_iff.mpr (by positivity)).ne'
    have h1 : ContinuousAt (fun r ↦ resettingJointZero D r L s x) r := by
      simp only [resettingJointZero_def]
      exact (Real.continuous_sinh.continuousAt.comp
        (hα_cont.continuousAt.mul continuousAt_const)).div
        (Real.continuous_sinh.continuousAt.comp
          (hα_cont.continuousAt.mul continuousAt_const)) hsh
    exact h1.continuousWithinAt
  have hI0_cont : ContinuousOn (fun r ↦ ∫ x', resettingJointZero D r L s x' ∂Pr) (Ioi 0) := by
    intro r0 hr0
    have hr0_pos : 0 < r0 := mem_Ioi.mp hr0
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · exact Eventually.of_forall fun r ↦
        (continuous_resettingJointZero D r L s).aestronglyMeasurable
    · filter_upwards [isOpen_Ioi.mem_nhds hr0_pos] with r hr
      have hr_pos : 0 < r := mem_Ioi.mp hr
      have hα : 0 < resettingInvLength D r := resettingInvLength_pos hD hr_pos
      filter_upwards [hPr] with x' hx'
      rw [Real.norm_of_nonneg (resettingJointZero_nonneg hD hr_pos hL s hx'),
        resettingJointZero_apply]
      exact (div_le_one (Real.sinh_pos_iff.mpr (by positivity))).mpr
        (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (nonneg_of_mem_Icc_mid s hx').2 hα.le))
    · refine Eventually.of_forall fun x' ↦ ?_
      have hα : 0 < resettingInvLength D r0 := resettingInvLength_pos hD hr0_pos
      have hsh : Real.sinh (resettingInvLength D r0 * L) ≠ 0 :=
        (Real.sinh_pos_iff.mpr (by positivity)).ne'
      simp only [resettingJointZero_def]
      exact (Real.continuous_sinh.continuousAt.comp
        (hα_cont.continuousAt.mul continuousAt_const)).div
        (Real.continuous_sinh.continuousAt.comp
          (hα_cont.continuousAt.mul continuousAt_const)) hsh
  have hIc_cont :
      ContinuousOn (fun r ↦ ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) (Ioi 0) := by
    intro r0 hr0
    have hr0_pos : 0 < r0 := mem_Ioi.mp hr0
    refine ContinuousAt.continuousWithinAt ?_
    refine continuousAt_of_dominated
      (bound := fun _ ↦ Real.cosh (resettingInvLength D (r0 + 1) * L / 2)) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun r ↦ (continuous_cosh_mul _).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds hr0_pos (lt_add_one r0)] with r hr
      have hα_pos : 0 < resettingInvLength D r := resettingInvLength_pos hD hr.1
      have hα1_pos : 0 < resettingInvLength D (r0 + 1) :=
        resettingInvLength_pos hD (by linarith)
      have hα_le : resettingInvLength D r ≤ resettingInvLength D (r0 + 1) := by
        simp only [resettingInvLength_apply]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hr.2.le hD.le)
      filter_upwards [hPr] with x' hx'
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
      exact (cosh_mul_le_cosh hα_pos.le hL.le hx').trans (by
        have h1 : 0 ≤ resettingInvLength D r * L / 2 := by positivity
        have h2 : 0 ≤ resettingInvLength D (r0 + 1) * L / 2 := by positivity
        rw [Real.cosh_le_cosh, abs_of_nonneg h1, abs_of_nonneg h2]
        nlinarith [hα_le, hL])
    · exact Eventually.of_forall fun x' ↦
        Real.continuous_cosh.continuousAt.comp (hα_cont.continuousAt.mul continuousAt_const)
  have hpiR_cont : ContinuousOn (fun r ↦ resettingJointAtLeastOnce Pr D r L s x) (Ioi 0) := by
    have heq : (fun r ↦ resettingJointAtLeastOnce Pr D r L s x) =
        fun r ↦ ((∫ x', resettingJointZero D r L s x' ∂Pr) /
          (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)) *
        (Real.cosh (resettingInvLength D r * L / 2) - Real.cosh (resettingInvLength D r * x)) :=
      funext fun r ↦ resettingJointAtLeastOnce_apply Pr D r L s x
    rw [heq]
    refine (hI0_cont.div hIc_cont fun r _ ↦ ?_).mul
      ((Real.continuous_cosh.comp ((hα_cont.mul continuous_const).div_const 2)).sub
        (Real.continuous_cosh.comp (hα_cont.mul continuous_const))).continuousOn
    linarith [one_le_integral_cosh_resettingInvLength D r hPr]
  have hnum_cont : ContinuousOn (fun r ↦ resettingJoint Pr D r L s n x) (Ioi 0) := by
    cases n with
    | zero => simpa [resettingJoint_zero] using hpi0_cont
    | succ m =>
      have heq : (fun r ↦ resettingJoint Pr D r L s (m + 1) x) =
          fun r ↦ (∫ x', resettingJointZero D r L s x' ∂Pr) *
            (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
              Real.cosh (resettingInvLength D r * L / 2)) ^ m *
            (1 - Real.cosh (resettingInvLength D r * x) /
              Real.cosh (resettingInvLength D r * L / 2)) :=
        funext fun r ↦ by rw [resettingJoint_succ, resettingPrefactor_apply]
      rw [heq]
      have hchL : ContinuousOn (fun r ↦ Real.cosh (resettingInvLength D r * L / 2)) (Ioi 0) :=
        (Real.continuous_cosh.comp ((hα_cont.mul continuous_const).div_const 2)).continuousOn
      have hchx : ContinuousOn (fun r ↦ Real.cosh (resettingInvLength D r * x)) (Ioi 0) :=
        (Real.continuous_cosh.comp (hα_cont.mul continuous_const)).continuousOn
      exact (hI0_cont.mul ((continuousOn_const.sub
        (hIc_cont.div hchL fun r _ ↦ (Real.cosh_pos _).ne')).pow m)).mul
        (continuousOn_const.sub (hchx.div hchL fun r _ ↦ (Real.cosh_pos _).ne'))
  have heq : (fun r ↦ resettingCondSplit Pr D r L s n x) =
      fun r ↦ resettingJoint Pr D r L s n x /
        (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x) :=
    funext fun r ↦ resettingCondSplit_apply Pr D r L s n x
  rw [heq]
  exact hnum_cont.div (hpi0_cont.add hpiR_cont) fun r hr ↦
    (add_pos_of_pos_of_nonneg (resettingJointZero_pos hD (mem_Ioi.mp hr) hL s hx)
      (resettingJointAtLeastOnce_nonneg hD (mem_Ioi.mp hr) hL s hPr (Ioo_subset_Icc_self hx))).ne'

/-- **Existence of an optimal resetting rate `r^* > 0` (`main.tex:734`, Fig. 8b)**: for `n ≥ 1`,
`r ↦ \Pi(n \mid \sigma L / 2)` attains a strictly positive global maximum on `(0, ∞)` and is
non-monotonic in `r`. -/
theorem exists_isMaxOn_resettingCondSplit_r {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide) {n : ℕ} (hn : 1 ≤ n)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    ∃ r_star ∈ Ioi (0 : ℝ),
      0 < resettingCondSplit Pr D r_star L s n x ∧
      IsMaxOn (fun r ↦ resettingCondSplit Pr D r L s n x) (Ioi 0) r_star := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hPr_Icc := hPr.mono fun _ hx' ↦ Ioo_subset_Icc_self hx'
  have hf1_pos : 0 < resettingCondSplit Pr D 1 L s (m + 1) x := by
    have hα : 0 < resettingInvLength D 1 := resettingInvLength_pos hD one_pos
    have hI0_pos : 0 < ∫ x', resettingJointZero D 1 L s x' ∂Pr :=
      integral_resettingJointZero_pos hD one_pos hL s hPr
    have hq_pos : 0 < 1 - (∫ x', Real.cosh (resettingInvLength D 1 * x') ∂Pr) /
        Real.cosh (resettingInvLength D 1 * L / 2) :=
      sub_pos.mpr ((div_lt_one (Real.cosh_pos _)).mpr
        (integral_cosh_resettingInvLength_lt hD one_pos hL hPr))
    have h1mc_pos : 0 < 1 - Real.cosh (resettingInvLength D 1 * x) /
        Real.cosh (resettingInvLength D 1 * L / 2) :=
      sub_pos.mpr ((div_lt_one (Real.cosh_pos _)).mpr (cosh_mul_lt_cosh hα hL hx))
    rw [resettingCondSplit_apply, resettingJoint_succ, resettingPrefactor_apply]
    exact div_pos (mul_pos (mul_pos hI0_pos (pow_pos hq_pos m)) h1mc_pos)
      (add_pos_of_pos_of_nonneg (resettingJointZero_pos hD one_pos hL s hx)
        (resettingJointAtLeastOnce_nonneg hD one_pos hL s hPr_Icc (Ioo_subset_Icc_self hx)))
  have h0_ev := (tendsto_resettingCondSplit_r_nhdsWithin_zero hD hL s
    (Nat.succ_le_succ (Nat.zero_le m)) hPr_Icc hx).eventually (Iio_mem_nhds hf1_pos)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp h0_ev
  have htop_ev := (tendsto_resettingCondSplit_r_atTop hD hL s
    (Nat.succ_le_succ (Nat.zero_le m)) hPr hx).eventually (Iio_mem_nhds hf1_pos)
  rw [eventually_atTop] at htop_ev
  obtain ⟨M, hM_lt⟩ := htop_ev
  set a := min (δ / 2) (1 / 2)
  set b := max M 2
  have ha_pos : 0 < a := lt_min (by positivity) (by norm_num)
  have ha_le1 : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have h1_leb : 1 ≤ b := le_trans (by norm_num) (le_max_right M 2)
  have hab : a ≤ b := ha_le1.trans h1_leb
  have hcont_Icc : ContinuousOn (fun r ↦ resettingCondSplit Pr D r L s (m + 1) x) (Icc a b) :=
    (continuousOn_resettingCondSplit_r hD hL s (m + 1) hPr_Icc hx).mono fun r hr ↦
      lt_of_lt_of_le ha_pos hr.1
  obtain ⟨r_star, hr_mem, hr_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hcont_Icc
  have h1_mem : (1 : ℝ) ∈ Icc a b := ⟨ha_le1, h1_leb⟩
  have hstar_ge1 : resettingCondSplit Pr D 1 L s (m + 1) x ≤
      resettingCondSplit Pr D r_star L s (m + 1) x := hr_max h1_mem
  refine ⟨r_star, lt_of_lt_of_le ha_pos hr_mem.1, lt_of_lt_of_le hf1_pos hstar_ge1,
    fun r hr ↦ ?_⟩
  by_cases hra : r < a
  · have hball : r ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (mem_Ioi.mp hr)]
      exact lt_of_lt_of_le hra ((min_le_left _ _).trans (by linarith))
    have hlt : resettingCondSplit Pr D r L s (m + 1) x <
        resettingCondSplit Pr D 1 L s (m + 1) x := hδ_lt ⟨hball, hr⟩
    exact hlt.le.trans hstar_ge1
  · by_cases hrb : b < r
    · exact (hM_lt r ((le_max_left M 2).trans hrb.le)).le.trans hstar_ge1
    · exact hr_max ⟨not_lt.mp hra, not_lt.mp hrb⟩

/-- **Existence of optimal inverse length scale `\alpha^*(n) > 0` (`main.tex:734`, Fig. 8b)**:
parametrizing `r = D \alpha^2`, `\alpha \mapsto \Pi(n \mid \sigma L / 2)` attains a strictly
positive global maximum on `(0, ∞)` for every `n ≥ 1`. -/
theorem exists_isMaxOn_resettingCondSplit_alpha {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide) {n : ℕ} (hn : 1 ≤ n)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    ∃ alpha_star ∈ Ioi (0 : ℝ),
      0 < resettingCondSplit Pr D (D * alpha_star ^ 2) L s n x ∧
      IsMaxOn (fun alpha ↦ resettingCondSplit Pr D (D * alpha ^ 2) L s n x)
        (Ioi 0) alpha_star := by
  obtain ⟨r_star, hr_pos, hval_pos, hmax⟩ :=
    exists_isMaxOn_resettingCondSplit_r hD hL s hn hPr hx
  have hr' : 0 < r_star := mem_Ioi.mp hr_pos
  have heq : D * resettingInvLength D r_star ^ 2 = r_star :=
    mul_resettingInvLength_sq hD hr'.le
  refine ⟨resettingInvLength D r_star, resettingInvLength_pos hD hr', ?_, ?_⟩
  · rwa [heq]
  · intro alpha halpha
    dsimp
    rw [heq]
    exact hmax (mem_Ioi.mpr (by have := mem_Ioi.mp halpha; positivity))

/-- **Non-monotonicity in resetting rate `r`** (`main.tex:734`, Fig. 8b): for `n ≥ 1`,
`r ↦ \Pi(n \mid \sigma L / 2)` is not monotone on `(0, ∞)`. -/
theorem not_monotoneOn_resettingCondSplit_r {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide) {n : ℕ} (hn : 1 ≤ n)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    ¬ MonotoneOn (fun r ↦ resettingCondSplit Pr D r L s n x) (Ioi 0) := by
  intro hmono
  obtain ⟨r_star, hr_pos, hval_pos, _⟩ :=
    exists_isMaxOn_resettingCondSplit_r hD hL s hn hPr hx
  have htop := (tendsto_resettingCondSplit_r_atTop hD hL s hn hPr hx).eventually
    (Iio_mem_nhds hval_pos)
  obtain ⟨M, hM⟩ := eventually_atTop.mp htop
  let r₂ := max (r_star + 1) M
  have hr₂_pos : r₂ ∈ Ioi (0 : ℝ) := lt_of_lt_of_le (mem_Ioi.mp hr_pos) (by
    exact le_trans (by linarith) (le_max_left (r_star + 1) M))
  have hlt : resettingCondSplit Pr D r₂ L s n x < resettingCondSplit Pr D r_star L s n x :=
    hM r₂ (le_max_right _ _)
  have hle := hmono hr_pos hr₂_pos (le_trans (by linarith) (le_max_left (r_star + 1) M))
  linarith

/-- **Non-monotonicity in resetting rate `r`** (`main.tex:734`, Fig. 8b): for `n ≥ 1`,
`r ↦ \Pi(n \mid \sigma L / 2)` is not antitone on `(0, ∞)`. -/
theorem not_antitoneOn_resettingCondSplit_r {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide) {n : ℕ} (hn : 1 ≤ n)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    ¬ AntitoneOn (fun r ↦ resettingCondSplit Pr D r L s n x) (Ioi 0) := by
  intro hanti
  have hPr_Icc := hPr.mono fun _ hx' ↦ Ioo_subset_Icc_self hx'
  obtain ⟨r_star, hr_pos, hval_pos, _⟩ :=
    exists_isMaxOn_resettingCondSplit_r hD hL s hn hPr hx
  have h0 := (tendsto_resettingCondSplit_r_nhdsWithin_zero hD hL s hn hPr_Icc hx).eventually
    (Iio_mem_nhds hval_pos)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp h0
  let r₁ := min (δ / 2) (r_star / 2)
  have hr₁_pos : r₁ ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (lt_min (by positivity)
    (half_pos (mem_Ioi.mp hr_pos)))
  have hball : r₁ ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (mem_Ioi.mp hr₁_pos)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hlt : resettingCondSplit Pr D r₁ L s n x < resettingCondSplit Pr D r_star L s n x :=
    hδ_lt ⟨hball, hr₁_pos⟩
  have hle := hanti hr₁_pos hr_pos (le_trans (min_le_right _ _) (half_le_self
    (mem_Ioi.mp hr_pos).le))
  linarith

/-- Non-monotonicity in inverse length scale `\alpha` (`main.tex:734`, Fig. 8b):
`\alpha ↦ \Pi(n \mid \sigma L / 2)` is not monotone on `(0, ∞)` for `n ≥ 1`. -/
theorem not_monotoneOn_resettingCondSplit_alpha {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide) {n : ℕ} (hn : 1 ≤ n)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    ¬ MonotoneOn (fun alpha ↦ resettingCondSplit Pr D (D * alpha ^ 2) L s n x) (Ioi 0) := by
  intro hmono
  have hnot := not_monotoneOn_resettingCondSplit_r hD hL s hn hPr hx
  apply hnot; intro r₁ hr₁ r₂ hr₂ hle
  have hr₁' : 0 < r₁ := mem_Ioi.mp hr₁
  have hr₂' : 0 < r₂ := mem_Ioi.mp hr₂
  have hα₁ : resettingInvLength D r₁ ∈ Ioi (0 : ℝ) := resettingInvLength_pos hD hr₁'
  have hα₂ : resettingInvLength D r₂ ∈ Ioi (0 : ℝ) := resettingInvLength_pos hD hr₂'
  have hα_le : resettingInvLength D r₁ ≤ resettingInvLength D r₂ := by
    simp only [resettingInvLength_apply]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle hD.le)
  have hev := hmono hα₁ hα₂ hα_le
  simpa only [mul_resettingInvLength_sq hD hr₁'.le, mul_resettingInvLength_sq hD hr₂'.le] using hev

/-- Non-monotonicity in inverse length scale `\alpha` (`main.tex:734`, Fig. 8b):
`\alpha ↦ \Pi(n \mid \sigma L / 2)` is not antitone on `(0, ∞)` for `n ≥ 1`. -/
theorem not_antitoneOn_resettingCondSplit_alpha {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide) {n : ℕ} (hn : 1 ≤ n)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    ¬ AntitoneOn (fun alpha ↦ resettingCondSplit Pr D (D * alpha ^ 2) L s n x) (Ioi 0) := by
  intro hanti
  have hnot := not_antitoneOn_resettingCondSplit_r hD hL s hn hPr hx
  apply hnot; intro r₁ hr₁ r₂ hr₂ hle
  have hr₁' : 0 < r₁ := mem_Ioi.mp hr₁
  have hr₂' : 0 < r₂ := mem_Ioi.mp hr₂
  have hα₁ : resettingInvLength D r₁ ∈ Ioi (0 : ℝ) := resettingInvLength_pos hD hr₁'
  have hα₂ : resettingInvLength D r₂ ∈ Ioi (0 : ℝ) := resettingInvLength_pos hD hr₂'
  have hα_le : resettingInvLength D r₁ ≤ resettingInvLength D r₂ := by
    simp only [resettingInvLength_apply]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle hD.le)
  have hev := hanti hα₁ hα₂ hα_le
  simpa only [mul_resettingInvLength_sq hD hr₁'.le, mul_resettingInvLength_sq hD hr₂'.le] using hev

/-- Conditional mean number of resets `HasSum` series (`main.tex:735`):
`\sum_{n=0}^\infty n \Pi(n \mid \sigma L / 2) = \Pi(R \mid \sigma L / 2) \cosh(\alpha L / 2) /
\langle \cosh(\alpha x_r) \rangle`. -/
theorem hasSum_coe_mul_resettingCondSplit {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * resettingCondSplit Pr D r L s n x)
      (resettingCondSplitAtLeastOnce Pr D r L s x *
        (Real.cosh (resettingInvLength D r * L / 2) /
          ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)) := by
  have hs := (hasSum_coe_mul_resettingJoint hD hr hL s hPr x).div_const
    (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x)
  have hterm : (fun n : ℕ ↦ (n : ℝ) * resettingJoint Pr D r L s n x /
      (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x)) =
      fun n : ℕ ↦ (n : ℝ) * resettingCondSplit Pr D r L s n x := by
    ext n; rw [resettingCondSplit_apply]; ring
  have hval : resettingJointAtLeastOnce Pr D r L s x *
      (Real.cosh (resettingInvLength D r * L / 2) /
        ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
      (resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x) =
      resettingCondSplitAtLeastOnce Pr D r L s x *
        (Real.cosh (resettingInvLength D r * L / 2) /
          ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) := by
    rw [resettingCondSplitAtLeastOnce_apply]; ring
  rwa [hterm, hval] at hs

/-- Closed-form conditional mean number of resets (`main.tex:735`). -/
theorem tsum_coe_mul_resettingCondSplit {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (x : ℝ) :
    ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L s n x =
      resettingCondSplitAtLeastOnce Pr D r L s x *
        (Real.cosh (resettingInvLength D r * L / 2) /
          ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) :=
  (hasSum_coe_mul_resettingCondSplit hD hr hL s hPr x).tsum_eq

/-- **Nontrivial dependence of conditional mean reset count on `x_0`** (`main.tex:735`):
for every `(D, r, L, \sigma, P_r)`, initializing closer to the target boundary `x_1 = \sigma L / 4`
yields a strictly smaller conditional mean number of resets than `x_2 = -\sigma L / 4`. -/
theorem tsum_coe_mul_resettingCondSplit_lt_neg_mid {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) :
    ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L s n (s.sign * (L / 4)) <
      ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L s n (-(s.sign * (L / 4))) := by
  have hIcc := hPr.mono fun _ hx' ↦ Ioo_subset_Icc_self hx'
  have hα := resettingInvLength_pos hD hr
  have hC := one_le_integral_cosh_resettingInvLength D r hIcc
  have hC_pos : 0 < ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr := by linarith
  have hfac_pos : 0 < Real.cosh (resettingInvLength D r * L / 2) /
      ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr :=
    div_pos (Real.cosh_pos _) hC_pos
  rw [tsum_coe_mul_resettingCondSplit hD hr hL s hPr,
    tsum_coe_mul_resettingCondSplit hD hr hL s hPr, mul_lt_mul_iff_left₀ hfac_pos]
  let x₁ : ℝ := s.sign * (L / 4)
  let x₂ : ℝ := -(s.sign * (L / 4))
  have hx₁_Ioo : x₁ ∈ Ioo (-L / 2) (L / 2) := by
    cases s <;> simp only [x₁, SplitSide.sign_left, SplitSide.sign_right] <;> constructor <;>
      linarith
  have hx₂_Ioo : x₂ ∈ Ioo (-L / 2) (L / 2) := by
    cases s <;> simp only [x₂, SplitSide.sign_left, SplitSide.sign_right] <;> constructor <;>
      linarith
  have hR_eq : resettingJointAtLeastOnce Pr D r L s x₁ =
      resettingJointAtLeastOnce Pr D r L s x₂ := by
    simp [x₁, x₂]
  have hR_pos := resettingJointAtLeastOnce_pos hD hr hL s hPr hx₂_Ioo
  have h0_lt : resettingJointZero D r L s x₂ < resettingJointZero D r L s x₁ := by
    have hsh_pos : 0 < Real.sinh (resettingInvLength D r * L) :=
      Real.sinh_pos_iff.mpr (by positivity)
    rw [resettingJointZero_apply, resettingJointZero_apply, div_lt_div_iff_of_pos_right hsh_pos]
    have hsq : s.sign * s.sign = 1 := by
      cases s <;> simp [SplitSide.sign_left, SplitSide.sign_right]
    have harg₁ : L / 2 + s.sign * x₁ = 3 * L / 4 := by
      dsimp [x₁]; rw [← mul_assoc, hsq, one_mul]; ring
    have harg₂ : L / 2 + s.sign * x₂ = L / 4 := by
      dsimp [x₂]; rw [mul_neg, ← mul_assoc, hsq, one_mul]; ring
    rw [harg₁, harg₂, Real.sinh_lt_sinh]
    nlinarith
  have h0₁_pos := resettingJointZero_pos hD hr hL s hx₁_Ioo
  have h0₂_pos := resettingJointZero_pos hD hr hL s hx₂_Ioo
  rw [resettingCondSplitAtLeastOnce_apply, resettingCondSplitAtLeastOnce_apply, hR_eq]
  exact div_lt_div_of_pos_left hR_pos (add_pos h0₂_pos hR_pos) (by linarith)

/-- Exact criterion for `σ`-dependence of the conditional mean number of resets (`main.tex:735`). -/
theorem tsum_coe_mul_resettingCondSplit_left_ne_right_iff {Pr : Measure ℝ}
    [IsProbabilityMeasure Pr] {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .left n x ≠
        ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .right n x ↔
      resettingJointZero D r L .left x * (∫ x', resettingJointZero D r L .right x' ∂Pr) ≠
        resettingJointZero D r L .right x * (∫ x', resettingJointZero D r L .left x' ∂Pr) := by
  have hIcc := hPr.mono fun _ hx' ↦ Ioo_subset_Icc_self hx'
  have hC := one_le_integral_cosh_resettingInvLength D r hIcc
  have hC_pos : 0 < ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr := by linarith
  have hfac_pos : 0 < Real.cosh (resettingInvLength D r * L / 2) /
      ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr :=
    div_pos (Real.cosh_pos _) hC_pos
  have h0L := resettingJointZero_pos hD hr hL .left hx
  have h0R := resettingJointZero_pos hD hr hL .right hx
  have hRL := resettingJointAtLeastOnce_pos hD hr hL .left hPr hx
  have hRR := resettingJointAtLeastOnce_pos hD hr hL .right hPr hx
  have hdenL : 0 < resettingJointZero D r L .left x +
      resettingJointAtLeastOnce Pr D r L .left x := add_pos h0L hRL
  have hdenR : 0 < resettingJointZero D r L .right x +
      resettingJointAtLeastOnce Pr D r L .right x := add_pos h0R hRR
  have hAL := integral_resettingJointZero_pos hD hr hL .left hPr
  have hAR := integral_resettingJointZero_pos hD hr hL .right hPr
  have hch_ne : Real.cosh (resettingInvLength D r * L / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have h1mx : 0 < Real.cosh (resettingInvLength D r * L / 2) -
      Real.cosh (resettingInvLength D r * x) := by
    have := cosh_mul_lt_cosh (resettingInvLength_pos hD hr) hL hx; linarith
  rw [tsum_coe_mul_resettingCondSplit hD hr hL .left hPr,
    tsum_coe_mul_resettingCondSplit hD hr hL .right hPr, ne_eq,
    mul_left_inj' hfac_pos.ne', resettingCondSplitAtLeastOnce_apply,
    resettingCondSplitAtLeastOnce_apply, div_eq_div_iff hdenL.ne' hdenR.ne']
  have hcross : resettingJointAtLeastOnce Pr D r L .left x *
        (resettingJointZero D r L .right x + resettingJointAtLeastOnce Pr D r L .right x) =
      resettingJointAtLeastOnce Pr D r L .right x *
        (resettingJointZero D r L .left x + resettingJointAtLeastOnce Pr D r L .left x) ↔
      resettingJointZero D r L .left x * (∫ x', resettingJointZero D r L .right x' ∂Pr) =
        resettingJointZero D r L .right x * (∫ x', resettingJointZero D r L .left x' ∂Pr) := by
    have hrew : resettingJointAtLeastOnce Pr D r L .left x *
          (resettingJointZero D r L .right x + resettingJointAtLeastOnce Pr D r L .right x) -
        resettingJointAtLeastOnce Pr D r L .right x *
          (resettingJointZero D r L .left x + resettingJointAtLeastOnce Pr D r L .left x) =
        (Real.cosh (resettingInvLength D r * L / 2) - Real.cosh (resettingInvLength D r * x)) /
          (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) *
          (resettingJointZero D r L .right x * (∫ x', resettingJointZero D r L .left x' ∂Pr) -
            resettingJointZero D r L .left x * (∫ x', resettingJointZero D r L .right x' ∂Pr)) := by
      rw [resettingJointAtLeastOnce_apply, resettingJointAtLeastOnce_apply]; ring
    rw [← sub_eq_zero, hrew, mul_eq_zero, or_iff_right (div_pos h1mx hC_pos).ne', sub_eq_zero,
      eq_comm]
  exact not_congr hcross

/-- **Universal nontrivial dependence on boundary `\sigma`** (`main.tex:735`): for every
`(D, r, L, P_r)`, there exists `x_0 ∈ (-L / 2, L / 2)` where the left and right conditional
mean reset counts differ strictly. -/
theorem exists_mem_Ioo_tsum_coe_mul_resettingCondSplit_left_ne_right {Pr : Measure ℝ}
    [IsProbabilityMeasure Pr] {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) :
    ∃ x ∈ Ioo (-L / 2) (L / 2),
      ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .left n x ≠
        ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .right n x := by
  have hx1 : L / 4 ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith, by linarith⟩
  have hx2 : -L / 4 ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith, by linarith⟩
  by_cases h1 :
      ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .left n (L / 4) ≠
        ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .right n (L / 4)
  · exact ⟨L / 4, hx1, h1⟩
  · refine ⟨-L / 4, hx2, ?_⟩
    rw [tsum_coe_mul_resettingCondSplit_left_ne_right_iff hD hr hL hPr hx1] at h1
    rw [tsum_coe_mul_resettingCondSplit_left_ne_right_iff hD hr hL hPr hx2]
    push Not at h1
    intro h2
    have hα := resettingInvLength_pos hD hr
    have h0L_1 := resettingJointZero_pos hD hr hL .left hx1
    have h0R_1 := resettingJointZero_pos hD hr hL .right hx1
    have hsym1 : resettingJointZero D r L .right (-L / 4) =
        resettingJointZero D r L .left (L / 4) := by
      rw [show (-L / 4 : ℝ) = -(L / 4) by ring]; exact resettingJointZero_symm D r L .left (L / 4)
    have hsym2 : resettingJointZero D r L .left (-L / 4) =
        resettingJointZero D r L .right (L / 4) := by
      rw [show (-L / 4 : ℝ) = -(L / 4) by ring]
      exact resettingJointZero_symm D r L .right (L / 4)
    rw [hsym1, hsym2] at h2
    have hAL := integral_resettingJointZero_pos hD hr hL .left hPr
    have hAR := integral_resettingJointZero_pos hD hr hL .right hPr
    have hlt : resettingJointZero D r L .left (L / 4) <
        resettingJointZero D r L .right (L / 4) := by
      have hsh_pos : 0 < Real.sinh (resettingInvLength D r * L) :=
        Real.sinh_pos_iff.mpr (by positivity)
      rw [resettingJointZero_apply, resettingJointZero_apply, div_lt_div_iff_of_pos_right hsh_pos,
        SplitSide.sign_left, SplitSide.sign_right,
        show L / 2 + -1 * (L / 4) = L / 4 by ring, show L / 2 + 1 * (L / 4) = 3 * L / 4 by ring,
        Real.sinh_lt_sinh]
      nlinarith
    have hprod_lt : resettingJointZero D r L .left (L / 4) ^ 2 <
        resettingJointZero D r L .right (L / 4) ^ 2 := by nlinarith
    have hprod_eq : (resettingJointZero D r L .left (L / 4) *
          ∫ x', resettingJointZero D r L .right x' ∂Pr) *
          (resettingJointZero D r L .left (L / 4) *
            ∫ x', resettingJointZero D r L .left x' ∂Pr) =
        (resettingJointZero D r L .right (L / 4) *
          ∫ x', resettingJointZero D r L .left x' ∂Pr) *
          (resettingJointZero D r L .right (L / 4) *
            ∫ x', resettingJointZero D r L .right x' ∂Pr) :=
      congrArg₂ (· * ·) h1 h2.symm
    have hpos_int : 0 < (∫ x', resettingJointZero D r L .right x' ∂Pr) *
        (∫ x', resettingJointZero D r L .left x' ∂Pr) := mul_pos hAR hAL
    nlinarith

end ConditionalSplittingAndMonotonicity

/-! ### 3. Non-Vacuity Witnesses on the Figure 7 Parameter Regimes -/

private lemma fig7_exp_sqrt10_div_10_bounds :
    (1349 / 1000 : ℝ) < Real.exp (Real.sqrt 10 / 10) ∧
      Real.exp (Real.sqrt 10 / 10) < 7 / 5 := by
  set t : ℝ := Real.sqrt 10 / 10
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hlb_t : (3 / 10 : ℝ) < t := by
    have h9 : (3 : ℝ) < Real.sqrt 10 := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)]
    dsimp [t]; linarith
  have hub_t : t < 1 / 3 := by
    have h10 : Real.sqrt 10 < 10 / 3 := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)]
    dsimp [t]; linarith
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hexp_lb : (1349 / 1000 : ℝ) < Real.exp t := by
    have h3 : (1349 / 1000 : ℝ) < Real.exp (3 / 10) := by
      have : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [this] at hsum; linarith
    exact h3.trans (Real.exp_lt_exp.mpr hlb_t)
  have hexp_ub : Real.exp t < 7 / 5 := by
    have hpow3 : Real.exp t ^ 3 = Real.exp (3 * t) := by rw [← Real.exp_nat_mul]; norm_num
    have hexp3_lt : Real.exp t ^ 3 < (7 / 5 : ℝ) ^ 3 := by
      rw [hpow3]
      calc Real.exp (3 * t) < Real.exp 1 := Real.exp_lt_exp.mpr (by linarith)
        _ < 272 / 100 := by linarith [Real.exp_one_lt_d9]
        _ < (7 / 5 : ℝ) ^ 3 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hexp3_lt
  exact ⟨hexp_lb, hexp_ub⟩

private lemma fig7_plotted_ordering :
    let Pr : Measure ℝ := Measure.dirac (1 / 5)
    resettingJointAtLeastOnce Pr (1 / 5) 2 1 .left 0 <
        resettingJointZero (1 / 5) 2 1 .left 0 ∧
      resettingJointZero (1 / 5) 2 1 .left 0 = resettingJointZero (1 / 5) 2 1 .right 0 ∧
      resettingJointZero (1 / 5) 2 1 .right 0 <
        resettingJointAtLeastOnce Pr (1 / 5) 2 1 .right 0 := by
  intro Pr
  have hα : resettingInvLength (1 / 5) 2 = Real.sqrt 10 := by
    rw [resettingInvLength_apply]; norm_num
  set t : ℝ := Real.sqrt 10 / 10
  set E : ℝ := Real.exp t
  obtain ⟨hEl, hEu⟩ := fig7_exp_sqrt10_div_10_bounds
  have hE_pos : 0 < E := Real.exp_pos t
  have hinv_lb : (5 / 7 : ℝ) < E⁻¹ := by
    rw [show (5 / 7 : ℝ) = (7 / 5 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) hE_pos).mpr hEu
  have hinv_ub : E⁻¹ < 1000 / 1349 := by
    rw [show (1000 / 1349 : ℝ) = (1349 / 1000 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ hE_pos (by norm_num)).mpr hEl
  have hexp_nat : ∀ k : ℕ, Real.exp ((k : ℝ) * t) = E ^ k := fun k ↦ by
    dsimp [E]; rw [← Real.exp_nat_mul]
  have hexp_neg_nat : ∀ k : ℕ, Real.exp (-((k : ℝ) * t)) = E⁻¹ ^ k := fun k ↦ by
    rw [Real.exp_neg, hexp_nat k, inv_pow]
  have hp2 : (1349 / 1000 : ℝ) ^ 2 < E ^ 2 ∧ E ^ 2 < (7 / 5 : ℝ) ^ 2 :=
    ⟨pow_lt_pow_left₀ hEl (by positivity) (by decide),
      pow_lt_pow_left₀ hEu hE_pos.le (by decide)⟩
  have hi2 : (5 / 7 : ℝ) ^ 2 < E⁻¹ ^ 2 ∧ E⁻¹ ^ 2 < (1000 / 1349 : ℝ) ^ 2 :=
    ⟨pow_lt_pow_left₀ hinv_lb (by positivity) (by decide),
      pow_lt_pow_left₀ hinv_ub (by positivity) (by decide)⟩
  have hp3 : (1349 / 1000 : ℝ) ^ 3 < E ^ 3 ∧ E ^ 3 < (7 / 5 : ℝ) ^ 3 :=
    ⟨pow_lt_pow_left₀ hEl (by positivity) (by decide),
      pow_lt_pow_left₀ hEu hE_pos.le (by decide)⟩
  have hi3 : (5 / 7 : ℝ) ^ 3 < E⁻¹ ^ 3 ∧ E⁻¹ ^ 3 < (1000 / 1349 : ℝ) ^ 3 :=
    ⟨pow_lt_pow_left₀ hinv_lb (by positivity) (by decide),
      pow_lt_pow_left₀ hinv_ub (by positivity) (by decide)⟩
  have hp5 : (1349 / 1000 : ℝ) ^ 5 < E ^ 5 ∧ E ^ 5 < (7 / 5 : ℝ) ^ 5 :=
    ⟨pow_lt_pow_left₀ hEl (by positivity) (by decide),
      pow_lt_pow_left₀ hEu hE_pos.le (by decide)⟩
  have hi5 : (5 / 7 : ℝ) ^ 5 < E⁻¹ ^ 5 ∧ E⁻¹ ^ 5 < (1000 / 1349 : ℝ) ^ 5 :=
    ⟨pow_lt_pow_left₀ hinv_lb (by positivity) (by decide),
      pow_lt_pow_left₀ hinv_ub (by positivity) (by decide)⟩
  have hp7 : (1349 / 1000 : ℝ) ^ 7 < E ^ 7 := pow_lt_pow_left₀ hEl (by positivity) (by decide)
  have hi7 : E⁻¹ ^ 7 < (1000 / 1349 : ℝ) ^ 7 := pow_lt_pow_left₀ hinv_ub (by positivity) (by decide)
  have hch2_bd : (116 / 100 : ℝ) < Real.cosh (2 * t) ∧ Real.cosh (2 * t) < 126 / 100 := by
    rw [Real.cosh_eq, show (2 : ℝ) * t = ((2 : ℕ) : ℝ) * t by norm_num, hexp_nat 2, hexp_neg_nat 2]
    constructor <;> norm_num at hp2 hi2 ⊢ <;> linarith
  have hsh3_bd : (0 : ℝ) < Real.sinh (3 * t) ∧ Real.sinh (3 * t) < 12 / 10 := by
    rw [Real.sinh_eq, show (3 : ℝ) * t = ((3 : ℕ) : ℝ) * t by norm_num, hexp_nat 3, hexp_neg_nat 3]
    constructor <;> norm_num at hp3 hi3 ⊢ <;> linarith
  have hsh5_bd : (21 / 10 : ℝ) < Real.sinh (5 * t) ∧ Real.sinh (5 * t) < 26 / 10 := by
    rw [Real.sinh_eq, show (5 : ℝ) * t = ((5 : ℕ) : ℝ) * t by norm_num, hexp_nat 5, hexp_neg_nat 5]
    constructor <;> norm_num at hp5 hi5 ⊢ <;> linarith
  have hch5_bd : (13 / 10 : ℝ) < Real.cosh (5 * t) - 1 ∧ Real.cosh (5 * t) - 1 < 181 / 100 := by
    rw [Real.cosh_eq, show (5 : ℝ) * t = ((5 : ℕ) : ℝ) * t by norm_num, hexp_nat 5, hexp_neg_nat 5]
    constructor <;> norm_num at hp5 hi5 ⊢ <;> linarith
  have hsh7_lb : (4 : ℝ) < Real.sinh (7 * t) := by
    rw [Real.sinh_eq, show (7 : ℝ) * t = ((7 : ℕ) : ℝ) * t by norm_num, hexp_nat 7, hexp_neg_nat 7]
    norm_num at hp7 hi7 ⊢; linarith
  have hden_pos : 0 < Real.sinh (10 * t) * Real.cosh (2 * t) :=
    mul_pos (Real.sinh_pos_iff.mpr (by dsimp [t]; positivity)) (Real.cosh_pos _)
  have hzero_eq : resettingJointZero (1 / 5) 2 1 .left 0 =
      resettingJointZero (1 / 5) 2 1 .right 0 := by simp [resettingJointZero_apply]
  have hzero_rew : resettingJointZero (1 / 5) 2 1 .left 0 =
      (Real.sinh (5 * t) * Real.cosh (2 * t)) / (Real.sinh (10 * t) * Real.cosh (2 * t)) := by
    have hch2_ne : Real.cosh (2 * t) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [resettingJointZero_apply, hα, SplitSide.sign_left, mul_zero, add_zero]
    rw [show Real.sqrt 10 * (1 / 2) = 5 * t by dsimp [t]; ring,
      show Real.sqrt 10 * 1 = 10 * t by dsimp [t]; ring]
    field_simp
  have hR_left_rew : resettingJointAtLeastOnce Pr (1 / 5) 2 1 .left 0 =
      (Real.sinh (3 * t) * (Real.cosh (5 * t) - 1)) / (Real.sinh (10 * t) * Real.cosh (2 * t)) := by
    simp only [resettingJointAtLeastOnce_apply, Pr, integral_dirac, resettingJointZero_apply, hα,
      SplitSide.sign_left, mul_zero, Real.cosh_zero]
    rw [show Real.sqrt 10 * (1 / 2 + -1 * (1 / 5)) = 3 * t by dsimp [t]; ring,
      show Real.sqrt 10 * 1 = 10 * t by dsimp [t]; ring,
      show Real.sqrt 10 * (1 / 5) = 2 * t by dsimp [t]; ring,
      show 10 * t / 2 = 5 * t by ring]
    ring
  have hR_right_rew : resettingJointAtLeastOnce Pr (1 / 5) 2 1 .right 0 =
      (Real.sinh (7 * t) * (Real.cosh (5 * t) - 1)) / (Real.sinh (10 * t) * Real.cosh (2 * t)) := by
    simp only [resettingJointAtLeastOnce_apply, Pr, integral_dirac, resettingJointZero_apply, hα,
      SplitSide.sign_right, mul_zero, Real.cosh_zero]
    rw [show Real.sqrt 10 * (1 / 2 + 1 * (1 / 5)) = 7 * t by dsimp [t]; ring,
      show Real.sqrt 10 * 1 = 10 * t by dsimp [t]; ring,
      show Real.sqrt 10 * (1 / 5) = 2 * t by dsimp [t]; ring,
      show 10 * t / 2 = 5 * t by ring]
    ring
  refine ⟨?_, hzero_eq, ?_⟩
  · rw [hR_left_rew, hzero_rew, div_lt_div_iff_of_pos_right hden_pos]
    nlinarith [hsh3_bd.1, hsh3_bd.2, hch5_bd.1, hch5_bd.2, hsh5_bd.1, hch2_bd.1]
  · rw [← hzero_eq, hzero_rew, hR_right_rew, div_lt_div_iff_of_pos_right hden_pos]
    nlinarith [hsh5_bd.2, hch2_bd.2, hsh7_lb, hch5_bd.1]

private lemma fig7_caption_ordering :
    let Pr : Measure ℝ := Measure.dirac (1 / 5)
    resettingJointAtLeastOnce Pr 1 2 1 .left 0 < resettingJointAtLeastOnce Pr 1 2 1 .right 0 ∧
      resettingJointAtLeastOnce Pr 1 2 1 .right 0 < resettingJointZero 1 2 1 .right 0 := by
  intro Pr
  set α : ℝ := resettingInvLength 1 2
  have hα_pos : 0 < α := resettingInvLength_pos one_pos (by norm_num)
  have hα_sq : α ^ 2 = 2 := by
    dsimp only [α]
    rw [resettingInvLength_sq one_pos (by norm_num)]
    norm_num
  have hα_lb : (7 / 5 : ℝ) < α := by nlinarith
  have hα_ub : α < 3 / 2 := by nlinarith
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  have hexp_lb : (2 : ℝ) < Real.exp (α / 2) := by
    have h1 : (2 : ℝ) < Real.exp (7 / 10) := by
      have : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [this] at hsum; linarith
    exact h1.trans (Real.exp_lt_exp.mpr (by linarith))
  have hexp_neg : Real.exp (-(α / 2)) < 1 / 2 := by
    rw [Real.exp_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr hexp_lb
  have hexp_ub : Real.exp (α / 2) < 212 / 100 := by
    have hpow4 : Real.exp (3 / 4 : ℝ) ^ 4 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have hexp1_lt : Real.exp 1 ^ 3 < (212 / 100 : ℝ) ^ 4 := by
      have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide : 3 ≠ 0)
      linarith [show (272 / 100 : ℝ) ^ 3 < (212 / 100) ^ 4 by norm_num]
    have h34 := lt_of_pow_lt_pow_left₀ 4 (by positivity) (hpow4 ▸ hexp1_lt)
    exact (Real.exp_lt_exp.mpr (by linarith)).trans h34
  have hch_ub : Real.cosh (α / 2) < 131 / 100 := by rw [Real.cosh_eq]; linarith
  have hch_gt1 : 1 < Real.cosh (α / 2) := Real.one_lt_cosh.mpr (by positivity)
  have hch5_gt1 : 1 < Real.cosh (α / 5) := Real.one_lt_cosh.mpr (by positivity)
  have hsh_pos : 0 < Real.sinh α := Real.sinh_pos_iff.mpr hα_pos
  have hsh_lt : Real.sinh (7 * α / 10) < Real.sinh α := Real.sinh_lt_sinh.mpr (by linarith)
  have hsh37 : Real.sinh (3 * α / 10) < Real.sinh (7 * α / 10) :=
    Real.sinh_lt_sinh.mpr (by linarith)
  have hzero_eq : resettingJointZero 1 2 1 .right 0 = 1 / (2 * Real.cosh (α / 2)) := by
    have hsh2 : Real.sinh (α * 1) = 2 * Real.sinh (α / 2) * Real.cosh (α / 2) := by
      rw [show α * 1 = 2 * (α / 2) by ring, Real.sinh_two_mul]
    have hshh : Real.sinh (α / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
    simp only [resettingJointZero_apply, SplitSide.sign_right, mul_zero, add_zero]
    rw [show α * (1 / 2) = α / 2 by ring, hsh2]
    field_simp
  have hR_left : resettingJointAtLeastOnce Pr 1 2 1 .left 0 =
      (Real.sinh (3 * α / 10) / Real.sinh α) / Real.cosh (α / 5) * (Real.cosh (α / 2) - 1) := by
    simp only [resettingJointAtLeastOnce_apply, Pr, integral_dirac, resettingJointZero_apply,
      SplitSide.sign_left, mul_zero, Real.cosh_zero]
    dsimp only [α]; ring_nf
  have hR_right : resettingJointAtLeastOnce Pr 1 2 1 .right 0 =
      (Real.sinh (7 * α / 10) / Real.sinh α) / Real.cosh (α / 5) * (Real.cosh (α / 2) - 1) := by
    simp only [resettingJointAtLeastOnce_apply, Pr, integral_dirac, resettingJointZero_apply,
      SplitSide.sign_right, mul_zero, Real.cosh_zero]
    dsimp only [α]; ring_nf
  have hLR : resettingJointAtLeastOnce Pr 1 2 1 .left 0 <
      resettingJointAtLeastOnce Pr 1 2 1 .right 0 := by
    rw [hR_left, hR_right]
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (div_lt_div_of_pos_right hsh37 hsh_pos) (by linarith))
      (by linarith)
  have hR_ub : resettingJointAtLeastOnce Pr 1 2 1 .right 0 < 31 / 100 := by
    rw [hR_right]
    have h1 : Real.sinh (7 * α / 10) / Real.sinh α / Real.cosh (α / 5) < 1 := by
      have ha_lt : Real.sinh (7 * α / 10) / Real.sinh α < 1 := (div_lt_one hsh_pos).mpr hsh_lt
      exact (div_le_self (div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) hsh_pos.le)
        hch5_gt1.le).trans_lt ha_lt
    have h2 : 0 < Real.cosh (α / 2) - 1 := by linarith
    nlinarith [mul_lt_mul_of_pos_right h1 h2]
  have h0_lb : (50 / 131 : ℝ) < resettingJointZero 1 2 1 .right 0 := by
    rw [hzero_eq, show (50 / 131 : ℝ) = 1 / (2 * (131 / 100)) by norm_num]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  exact ⟨hLR, by linarith⟩

private lemma resetting_splitting_witness_for (D : ℝ) (hD : 0 < D) :
    let r : ℝ := 2; let L : ℝ := 1; let Pr : Measure ℝ := Measure.dirac (1 / 5)
    (∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) ∧
      (∀ n, IsDirichletSplitBC (-L / 2) (L / 2) (if n = 0 then 1 else 0)
        (fun s x ↦ resettingJoint Pr D r L s n x)) ∧
      (∀ s x, HasSum (fun n : ℕ ↦ resettingJoint Pr D r L s (n + 1) x)
        (resettingJointAtLeastOnce Pr D r L s x)) ∧
      (∀ x, ∑ s : SplitSide, (resettingJointZero D r L s x +
        ∑' n : ℕ, resettingJoint Pr D r L s (n + 1) x) = 1) ∧
      (∀ s x, resettingJointAtLeastOnce Pr D r L s x ≤ resettingJointAtLeastOnce Pr D r L s 0) ∧
      (∀ s, ∀ x ∈ Ioo (-L / 2) (L / 2), ∑' n : ℕ, resettingCondSplit Pr D r L s n x = 1) ∧
      (∀ s n, 1 ≤ n → ∀ x ∈ Icc (-L / 2) (L / 2),
        resettingCondSplit Pr D r L s (n + 1) x ≤ resettingCondSplit Pr D r L s n x) ∧
      ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .left n 0 ≠
        ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .right n 0 := by
  intro r L Pr
  have hr : 0 < r := by norm_num
  have hL : 0 < L := by norm_num
  have hPr_Ioo : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2) := by
    rw [ae_dirac_eq, Filter.eventually_pure]; norm_num [L]
  have hPr_Icc := hPr_Ioo.mono fun _ hx ↦ Ioo_subset_Icc_self hx
  have h0_Ioo : (0 : ℝ) ∈ Ioo (-L / 2) (L / 2) := by norm_num [L]
  have hsigma_ne : ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .left n 0 ≠
      ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .right n 0 := by
    rw [tsum_coe_mul_resettingCondSplit_left_ne_right_iff hD hr hL hPr_Ioo h0_Ioo]
    simp only [Pr, integral_dirac, resettingJointZero_apply, SplitSide.sign_left,
      SplitSide.sign_right, mul_zero, add_zero]
    have hsh_pos : 0 < Real.sinh (resettingInvLength D r * L) :=
      Real.sinh_pos_iff.mpr (mul_pos (resettingInvLength_pos hD hr) hL)
    have h0_pos : 0 < Real.sinh (resettingInvLength D r * (L / 2)) :=
      Real.sinh_pos_iff.mpr (mul_pos (resettingInvLength_pos hD hr) (by norm_num [L]))
    have hlt : Real.sinh (resettingInvLength D r * (L / 2 + -1 * (1 / 5))) <
        Real.sinh (resettingInvLength D r * (L / 2 + 1 * (1 / 5))) := by
      rw [Real.sinh_lt_sinh]
      have hα := resettingInvLength_pos hD hr
      nlinarith
    intro heq
    have hne : Real.sinh (resettingInvLength D r * (L / 2)) /
          Real.sinh (resettingInvLength D r * L) *
          (Real.sinh (resettingInvLength D r * (L / 2 + 1 * (1 / 5))) /
            Real.sinh (resettingInvLength D r * L)) ≠
        Real.sinh (resettingInvLength D r * (L / 2)) /
          Real.sinh (resettingInvLength D r * L) *
          (Real.sinh (resettingInvLength D r * (L / 2 + -1 * (1 / 5))) /
            Real.sinh (resettingInvLength D r * L)) := by
      apply ne_of_gt
      exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt hsh_pos)
        (div_pos h0_pos hsh_pos)
    exact hne heq
  exact ⟨hPr_Ioo, fun n ↦ isDirichletSplitBC_resettingJoint Pr hD hr hL n,
    fun s x ↦ hasSum_resettingJoint hD hr hL s hPr_Ioo x,
    fun x ↦ sum_resettingJointZero_add_tsum_eq_one hD hr hL hPr_Ioo x,
    fun s x ↦ resettingJointAtLeastOnce_le_center hD hr hL s hPr_Icc x,
    fun s x hx ↦ tsum_resettingCondSplit_eq_one hD hr hL s hPr_Ioo hx,
    fun s n hn x hx ↦ resettingCondSplit_succ_le_of_one_le hD hr hL s hn hPr_Icc hx,
    hsigma_ne⟩

/-- Non-vacuity witness on both Figure 7 parameterizations (`r = 2, L = 1, P_r = \delta_{1/5}`):
the plotted `Figures/CSP_resetting_Dx_0.2_r_2_L_1_xr_0.2.pdf` diffusivity `D = 1 / 5`
(`\alpha = \sqrt{10}`, `\pi_R^{-1}(0) < \pi_0^{-1}(0) = \pi_0^1(0) < \pi_R^1(0)`) and the
`main.tex:704` caption diffusivity `D = 1`
(`\alpha = \sqrt{2}`, `\pi_R^{-1}(0) < \pi_R^1(0) < \pi_0^1(0)`). -/
theorem exists_resetting_splitting_witness :
    let r : ℝ := 2; let L : ℝ := 1; let Pr : Measure ℝ := Measure.dirac (1 / 5)
    (let D : ℝ := 1 / 5
     resettingInvLength D r = Real.sqrt 10 ∧
       (∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) ∧
       (∀ n, IsDirichletSplitBC (-L / 2) (L / 2) (if n = 0 then 1 else 0)
         (fun s x ↦ resettingJoint Pr D r L s n x)) ∧
       (∀ s x, HasSum (fun n : ℕ ↦ resettingJoint Pr D r L s (n + 1) x)
         (resettingJointAtLeastOnce Pr D r L s x)) ∧
       (∀ x, ∑ s : SplitSide, (resettingJointZero D r L s x +
         ∑' n : ℕ, resettingJoint Pr D r L s (n + 1) x) = 1) ∧
       (∀ s x, resettingJointAtLeastOnce Pr D r L s x ≤ resettingJointAtLeastOnce Pr D r L s 0) ∧
       (∀ s, ∀ x ∈ Ioo (-L / 2) (L / 2), ∑' n : ℕ, resettingCondSplit Pr D r L s n x = 1) ∧
       (∀ s n, 1 ≤ n → ∀ x ∈ Icc (-L / 2) (L / 2),
         resettingCondSplit Pr D r L s (n + 1) x ≤ resettingCondSplit Pr D r L s n x) ∧
       (∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .left n 0 ≠
         ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .right n 0) ∧
       resettingJointAtLeastOnce Pr D r L .left 0 < resettingJointZero D r L .left 0 ∧
       resettingJointZero D r L .left 0 = resettingJointZero D r L .right 0 ∧
       resettingJointZero D r L .right 0 < resettingJointAtLeastOnce Pr D r L .right 0) ∧
    (let D : ℝ := 1
     resettingInvLength D r = Real.sqrt 2 ∧
       (∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) ∧
       (∀ n, IsDirichletSplitBC (-L / 2) (L / 2) (if n = 0 then 1 else 0)
         (fun s x ↦ resettingJoint Pr D r L s n x)) ∧
       (∀ s x, HasSum (fun n : ℕ ↦ resettingJoint Pr D r L s (n + 1) x)
         (resettingJointAtLeastOnce Pr D r L s x)) ∧
       (∀ x, ∑ s : SplitSide, (resettingJointZero D r L s x +
         ∑' n : ℕ, resettingJoint Pr D r L s (n + 1) x) = 1) ∧
       (∀ s x, resettingJointAtLeastOnce Pr D r L s x ≤ resettingJointAtLeastOnce Pr D r L s 0) ∧
       (∀ s, ∀ x ∈ Ioo (-L / 2) (L / 2), ∑' n : ℕ, resettingCondSplit Pr D r L s n x = 1) ∧
       (∀ s n, 1 ≤ n → ∀ x ∈ Icc (-L / 2) (L / 2),
         resettingCondSplit Pr D r L s (n + 1) x ≤ resettingCondSplit Pr D r L s n x) ∧
       (∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .left n 0 ≠
         ∑' n : ℕ, (n : ℝ) * resettingCondSplit Pr D r L .right n 0) ∧
       resettingJointAtLeastOnce Pr D r L .left 0 < resettingJointAtLeastOnce Pr D r L .right 0 ∧
       resettingJointAtLeastOnce Pr D r L .right 0 < resettingJointZero D r L .right 0) := by
  intro r L Pr
  obtain ⟨hp1, hp2, hp3⟩ := fig7_plotted_ordering
  obtain ⟨hc1, hc2⟩ := fig7_caption_ordering
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := resetting_splitting_witness_for (1 / 5) (by norm_num)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := resetting_splitting_witness_for 1 one_pos
  exact ⟨⟨by simp only [resettingInvLength_apply, r]; rw [show (2 : ℝ) / (1 / 5) = 10 by norm_num],
      w1, w2, w3, w4, w5, w6, w7, w8, hp1, hp2, hp3⟩,
    ⟨by simp [resettingInvLength_apply, r], c1, c2, c3, c4, c5, c6, c7, c8, hc1, hc2⟩⟩

end Papers.arxiv_2508_07386

end
