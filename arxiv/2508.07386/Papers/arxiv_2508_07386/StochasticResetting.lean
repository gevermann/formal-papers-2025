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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2508_07386.Formalism

import Papers.arxiv_2508_07386.EllipticUniqueness

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stochastic Resetting Joint Splitting Probabilities and Geometric Summation

Formalization of the joint splitting probability theory of Section 4.3 (`\label{ss:resetting}`) of
Sezik, Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi, *Conditional splitting
probabilities for hidden-state inference in drift-diffusive processes* (arXiv:2508.07386):

1. **Parameters & exact joint splitting probabilities (`\label{eq:noreset_joint}`,
   `\label{eq:CSPresetting}`, `\label{eq:fullCSPresetting3}`)**: `resettingInvLength`
   ($\alpha = \sqrt{r/D}$), `resettingJointZero`, `resettingPrefactor`, `resettingJoint`.
2. **Coupled backward Kolmogorov equations, boundary conditions, recurrence, & uniqueness
   (`\label{eq:BKEresetting3}`, `\label{eq:bc_resetting}`)**: $C^2$ regularity, prefactor integral
   recurrence, coupled backward ODEs, Dirichlet BCs, and inductive uniqueness on $[-L/2, L/2]$ via
   `eq_zero_of_cooperative_elliptic_dirichlet`.
3. **Geometric sum, mean reset count, normalization, symmetry, extrema, & rare-reset limit
   (`\label{eq:CSPhavingreset}`)**: `resettingJointAtLeastOnce`, `resettingProb`, total exit
   normalization, parity symmetry in $x$, `x`-independent boundary proportionality, factorization
   via `resettingFactor`, midpoint and boundary-Dirac maximizers, mean reset count series, and
   $\alpha \to 0^+$ / $r \to 0^+$.

Conditional splitting probabilities (`\label{eq:CSPresetting2}`), partial monotonicity for
$n \ge 1$ and $n = 0$ counterexamples, rare- and frequent-reset limits, optimal resetting rate
$r^*(n)$ and inverse length scale $\alpha^*(n)$, and the Figure 7 non-vacuity witness are
formalized in `Papers.«arxiv-2508.07386».StochasticResettingConditional`.

## Main declarations

* `Papers.«arxiv-2508.07386».resettingInvLength`, `Papers.«arxiv-2508.07386».resettingJointZero`,
  `Papers.«arxiv-2508.07386».resettingPrefactor`, `Papers.«arxiv-2508.07386».resettingJoint`,
  `Papers.«arxiv-2508.07386».integral_resettingJoint_eq_resettingPrefactor`,
  `Papers.«arxiv-2508.07386».integral_resettingJoint_succ`.
* `Papers.«arxiv-2508.07386».resettingJoint_zero_ode`,
  `Papers.«arxiv-2508.07386».resettingJoint_succ_ode`,
  `Papers.«arxiv-2508.07386».resettingJoint_boundary`,
  `Papers.«arxiv-2508.07386».isDirichletSplitBC_resettingJoint`,
  `Papers.«arxiv-2508.07386».eq_resettingJoint_of_bke`,
  `Papers.«arxiv-2508.07386».eq_resettingJoint_of_contDiff`.
* `Papers.«arxiv-2508.07386».resettingJointAtLeastOnce`,
  `Papers.«arxiv-2508.07386».hasSum_resettingJoint_of_cosh_lt`,
  `Papers.«arxiv-2508.07386».hasSum_resettingJoint_of_ae_mem_Icc`,
  `Papers.«arxiv-2508.07386».hasSum_resettingJoint`,
  `Papers.«arxiv-2508.07386».tsum_resettingJoint`,
  `Papers.«arxiv-2508.07386».tsum_resettingJoint_all`,
  `Papers.«arxiv-2508.07386».hasSum_coe_mul_resettingJoint`,
  `Papers.«arxiv-2508.07386».tsum_coe_mul_resettingJoint`,
  `Papers.«arxiv-2508.07386».resettingProb`,
  `Papers.«arxiv-2508.07386».resettingProb_eq_one_sub_cosh_div`,
  `Papers.«arxiv-2508.07386».resettingJointAtLeastOnce_left_add_right`,
  `Papers.«arxiv-2508.07386».sum_resettingJointZero_add_atLeastOnce_eq_one`,
  `Papers.«arxiv-2508.07386».sum_resettingJointZero_add_tsum_eq_one`,
  `Papers.«arxiv-2508.07386».resettingJointAtLeastOnce_neg`,
  `Papers.«arxiv-2508.07386».resettingJointAtLeastOnce_eq_ratio_mul`,
  `Papers.«arxiv-2508.07386».resettingFactor`,
  `Papers.«arxiv-2508.07386».resettingJointAtLeastOnce_eq_factor_mul_prob`,
  `Papers.«arxiv-2508.07386».resettingJointAtLeastOnce_le_center`,
  `Papers.«arxiv-2508.07386».resettingJointAtLeastOnce_dirac_le`,
  `Papers.«arxiv-2508.07386».resettingJointAtLeastOnce_dirac_boundary`,
  `Papers.«arxiv-2508.07386».resettingJointAtLeastOnce_dirac_le_boundary`,
  `Papers.«arxiv-2508.07386».tendsto_resettingFactor_div_cosh_nhdsWithin_zero`,
  `Papers.«arxiv-2508.07386».tendsto_resettingFactor_r_nhdsWithin_zero`,
  `Papers.«arxiv-2508.07386».tendsto_resettingJointAtLeastOnce_div_prob_nhdsWithin_zero`.

## Source correspondence

* `main.tex` (`\label{ss:resetting}`, lines 636--725):
  * Line 670: `resettingInvLength`; `\label{eq:noreset_joint}`: `resettingJointZero`.
  * `\label{eq:CSPresetting}`, `\label{eq:fullCSPresetting3}`: `resettingPrefactor`,
    `resettingJoint`.
  * `\label{eq:BKEresetting3}`, `\label{eq:bc_resetting}`, lines 685--692:
    `resettingJoint_zero_ode`, `resettingJoint_succ_ode`, `resettingJoint_boundary`,
    `integral_resettingJoint_succ`, `eq_resettingJoint_of_bke`.
  * Line 698: `hasSum_coe_mul_resettingJoint`, `tsum_coe_mul_resettingJoint`.
  * `\label{eq:CSPhavingreset}`, lines 713--725: `resettingJointAtLeastOnce`,
    `hasSum_resettingJoint`, `resettingProb`, `resettingFactor`,
    `resettingJointAtLeastOnce_eq_ratio_mul`, `sum_resettingJointZero_add_atLeastOnce_eq_one`,
    `resettingJointAtLeastOnce_le_center`, `resettingJointAtLeastOnce_dirac_le`,
    `tendsto_resettingFactor_div_cosh_nhdsWithin_zero`,
    `tendsto_resettingJointAtLeastOnce_div_prob_nhdsWithin_zero`.

## Formalization notes

* `main.tex:690` prints `\pisigma_n(x)` instead of `\pisigma_0(x)` inside the integral for
  `c^{\sigma}_n` (corrected on line 691 and `\eqref{eq:fullCSPresetting3}`; see
  `Papers.«arxiv-2508.07386».RatchetErrataCounterexamples`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

private lemma sum_splitSide (f : SplitSide → ℝ) : ∑ s : SplitSide, f s = f .left + f .right := by
  have huniv : (Finset.univ : Finset SplitSide) = {.left, .right} := rfl
  rw [huniv, Finset.sum_pair (by decide)]

/-! ### 1. Parameters and Exact Joint Splitting Probabilities -/

/-- Inverse resetting length scale `\alpha = \sqrt{r / D}` (`main.tex:670`). -/
def resettingInvLength (D r : ℝ) : ℝ := Real.sqrt (r / D)

lemma resettingInvLength_def : resettingInvLength = fun D r ↦ Real.sqrt (r / D) := by rfl

@[simp, grind =] lemma resettingInvLength_apply (D r : ℝ) :
    resettingInvLength D r = Real.sqrt (r / D) := by rfl

/-- Positivity of `resettingInvLength D r` for `0 < D` and `0 < r`. -/
theorem resettingInvLength_pos {D r : ℝ} (hD : 0 < D) (hr : 0 < r) :
    0 < resettingInvLength D r := by
  rw [resettingInvLength_apply]; exact Real.sqrt_pos.mpr (by positivity)

/-- Squared inverse length scale `\alpha^2 = r / D` for `0 < D` and `0 ≤ r`. -/
theorem resettingInvLength_sq {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) :
    resettingInvLength D r ^ 2 = r / D := by
  rw [resettingInvLength_apply]; exact Real.sq_sqrt (by positivity)

/-- Rescaled squared inverse length scale `D \alpha^2 = r` for `0 < D` and `0 ≤ r`. -/
theorem mul_resettingInvLength_sq {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r) :
    D * resettingInvLength D r ^ 2 = r := by rw [resettingInvLength_sq hD hr]; field_simp

/-- Zero-reset joint splitting probability `\pi^\sigma_0(x)` (`\eqref{eq:noreset_joint}`). -/
def resettingJointZero (D r L : ℝ) (s : SplitSide) (x : ℝ) : ℝ :=
  Real.sinh (resettingInvLength D r * (L / 2 + s.sign * x)) /
    Real.sinh (resettingInvLength D r * L)

lemma resettingJointZero_def : resettingJointZero = fun D r L s x ↦
    Real.sinh (resettingInvLength D r * (L / 2 + s.sign * x)) /
      Real.sinh (resettingInvLength D r * L) := by rfl

@[simp, grind =] lemma resettingJointZero_apply (D r L : ℝ) (s : SplitSide) (x : ℝ) :
    resettingJointZero D r L s x = Real.sinh (resettingInvLength D r * (L / 2 + s.sign * x)) /
      Real.sinh (resettingInvLength D r * L) := by rfl

/-- Spatial reflection symmetry `\pi^{-\sigma}_0(-x) = \pi^\sigma_0(x)`. -/
theorem resettingJointZero_symm (D r L : ℝ) (s : SplitSide) (x : ℝ) :
    resettingJointZero D r L s.other (-x) = resettingJointZero D r L s x := by
  simp only [resettingJointZero_apply, SplitSide.sign_other]; ring_nf

/-- Boundary values `\pi^\sigma_0(\sigma' L / 2) = \delta_{\sigma, \sigma'}` (`n = 0`). -/
theorem resettingJointZero_boundary {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (s s' : SplitSide) :
    resettingJointZero D r L s (s'.coord (-L / 2) (L / 2)) = if s = s' then 1 else 0 := by
  have hα := resettingInvLength_pos hD hr
  have hsh : Real.sinh (resettingInvLength D r * L) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (by positivity)).ne'
  rw [resettingJointZero_apply, SplitSide.coord_symm]
  cases s <;> cases s' <;> simp only [SplitSide.sign_left, SplitSide.sign_right,
    reduceCtorEq, ↓reduceIte]
  · rw [show L / 2 + -1 * (-1 * (L / 2)) = L by ring, div_self hsh]
  · rw [show L / 2 + -1 * (1 * (L / 2)) = 0 by ring, mul_zero, Real.sinh_zero, zero_div]
  · rw [show L / 2 + 1 * (-1 * (L / 2)) = 0 by ring, mul_zero, Real.sinh_zero, zero_div]
  · rw [show L / 2 + 1 * (1 * (L / 2)) = L by ring, div_self hsh]

/-- Bounds `0 ≤ L / 2 + s.sign * x ≤ L` for `x ∈ [-L/2, L/2]`. -/
lemma nonneg_of_mem_Icc_mid {L x : ℝ} (s : SplitSide) (hx : x ∈ Icc (-L / 2) (L / 2)) :
    0 ≤ L / 2 + s.sign * x ∧ L / 2 + s.sign * x ≤ L := by
  cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;>
    exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

/-- Strict bounds `0 < L / 2 + s.sign * x < L` for `x ∈ (-L/2, L/2)`. -/
lemma pos_of_mem_Ioo_mid {L x : ℝ} (s : SplitSide) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    0 < L / 2 + s.sign * x ∧ L / 2 + s.sign * x < L := by
  cases s <;> simp only [SplitSide.sign_left, SplitSide.sign_right] <;>
    exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

/-- Nonnegativity `0 ≤ \pi^\sigma_0(x)` on `[-L/2, L/2]`. -/
theorem resettingJointZero_nonneg {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (s : SplitSide) (hx : x ∈ Icc (-L / 2) (L / 2)) : 0 ≤ resettingJointZero D r L s x := by
  have hα := resettingInvLength_pos hD hr; rw [resettingJointZero_apply]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hα.le (nonneg_of_mem_Icc_mid s hx).1))
    (Real.sinh_pos_iff.mpr (by positivity)).le

/-- Strict positivity `0 < \pi^\sigma_0(x)` on `(-L/2, L/2)`. -/
theorem resettingJointZero_pos {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (s : SplitSide) (hx : x ∈ Ioo (-L / 2) (L / 2)) : 0 < resettingJointZero D r L s x := by
  have hα := resettingInvLength_pos hD hr; rw [resettingJointZero_apply]
  exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hα (pos_of_mem_Ioo_mid s hx).1))
    (Real.sinh_pos_iff.mpr (by positivity))

/-- Upper bound `\pi^\sigma_0(x) ≤ 1` on `[-L/2, L/2]`. -/
theorem resettingJointZero_le_one {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (s : SplitSide) (hx : x ∈ Icc (-L / 2) (L / 2)) : resettingJointZero D r L s x ≤ 1 := by
  have hα := resettingInvLength_pos hD hr; rw [resettingJointZero_apply]
  exact (div_le_one (Real.sinh_pos_iff.mpr (by positivity))).mpr
    (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (nonneg_of_mem_Icc_mid s hx).2 hα.le))

/-- Exact sum `\pi^-_0(x) + \pi^+_0(x) = \cosh(\alpha x) / \cosh(\alpha L / 2)`. -/
theorem resettingJointZero_add_eq {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (x : ℝ) :
    resettingJointZero D r L .left x + resettingJointZero D r L .right x =
      Real.cosh (resettingInvLength D r * x) / Real.cosh (resettingInvLength D r * L / 2) := by
  have hα := resettingInvLength_pos hD hr; set α := resettingInvLength D r
  have hsh : Real.sinh (α * L / 2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hch : Real.cosh (α * L / 2) ≠ 0 := (Real.cosh_pos _).ne'
  rw [resettingJointZero_apply, resettingJointZero_apply, SplitSide.sign_left,
    SplitSide.sign_right, ← add_div]
  have hL_eq : Real.sinh (α * L) = 2 * Real.sinh (α * L / 2) * Real.cosh (α * L / 2) := by
    conv_lhs => rw [show α * L = 2 * (α * L / 2) by ring, Real.sinh_two_mul]
  rw [hL_eq, show α * (L / 2 + -1 * x) = α * L / 2 - α * x by ring,
    show α * (L / 2 + 1 * x) = α * L / 2 + α * x by ring, Real.sinh_sub, Real.sinh_add]
  field_simp; ring

/-- Sum of `resettingJointZero` over `SplitSide` equals `\cosh(\alpha x) / \cosh(\alpha L / 2)`.
-/
theorem sum_resettingJointZero_eq {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (x : ℝ) :
    ∑ s : SplitSide, resettingJointZero D r L s x =
      Real.cosh (resettingInvLength D r * x) / Real.cosh (resettingInvLength D r * L / 2) := by
  rw [sum_splitSide]; exact resettingJointZero_add_eq hD hr hL x

/-- Iterated prefactor `c^\sigma_n` (`main.tex:691`) for resetting distribution `Pr`. -/
def resettingPrefactor (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (n : ℕ) : ℝ :=
  (∫ x', resettingJointZero D r L s x' ∂Pr) *
    (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
      Real.cosh (resettingInvLength D r * L / 2)) ^ n

lemma resettingPrefactor_def : resettingPrefactor = fun Pr D r L s n ↦
    (∫ x', resettingJointZero D r L s x' ∂Pr) *
      (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2)) ^ n := by rfl

@[simp, grind =] lemma resettingPrefactor_apply (Pr : Measure ℝ) (D r L : ℝ)
    (s : SplitSide) (n : ℕ) : resettingPrefactor Pr D r L s n =
    (∫ x', resettingJointZero D r L s x' ∂Pr) *
      (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
        Real.cosh (resettingInvLength D r * L / 2)) ^ n := by rfl

/-- Exact joint splitting probability `\pi^\sigma_n(x)` (`\eqref{eq:noreset_joint}`,
`\eqref{eq:CSPresetting}`, `\eqref{eq:fullCSPresetting3}`). -/
def resettingJoint (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => resettingJointZero D r L s x
  | k + 1 => resettingPrefactor Pr D r L s k *
      (1 - Real.cosh (resettingInvLength D r * x) / Real.cosh (resettingInvLength D r * L / 2))

lemma resettingJoint_def : resettingJoint = fun Pr D r L s n x ↦ match n with
    | 0 => resettingJointZero D r L s x
    | k + 1 => resettingPrefactor Pr D r L s k *
        (1 - Real.cosh (resettingInvLength D r * x) /
          Real.cosh (resettingInvLength D r * L / 2)) := by rfl

@[simp, grind =] lemma resettingJoint_apply (Pr : Measure ℝ) (D r L : ℝ)
    (s : SplitSide) (n : ℕ) (x : ℝ) : resettingJoint Pr D r L s n x = match n with
    | 0 => resettingJointZero D r L s x
    | k + 1 => resettingPrefactor Pr D r L s k *
        (1 - Real.cosh (resettingInvLength D r * x) /
          Real.cosh (resettingInvLength D r * L / 2)) := by rfl

lemma resettingJoint_zero (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (x : ℝ) :
    resettingJoint Pr D r L s 0 x = resettingJointZero D r L s x := by rfl

lemma resettingJoint_succ (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (n : ℕ) (x : ℝ) :
    resettingJoint Pr D r L s (n + 1) x = resettingPrefactor Pr D r L s n *
      (1 - Real.cosh (resettingInvLength D r * x) /
        Real.cosh (resettingInvLength D r * L / 2)) := by rfl

/-! ### 2. Integrability, Coupled BKEs, Boundary Conditions, Recurrence, and Uniqueness -/

section ODEsAndUniqueness

/-- Integrability of a continuous function under a finite measure supported a.e. in `[a, b]`. -/
lemma integrable_of_continuous_ae_mem_Icc {Pr : Measure ℝ} [IsFiniteMeasure Pr]
    {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hPr : ∀ᵐ x ∂Pr, x ∈ Icc a b) :
    Integrable f Pr := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hPr] with x hx; exact hC x hx

private lemma integral_pos_of_ae_pos {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {f : ℝ → ℝ}
    (hf_int : Integrable f Pr) (hf_pos : ∀ᵐ x ∂Pr, 0 < f x) : 0 < ∫ x, f x ∂Pr := by
  have hf_nn := hf_pos.mono fun _ h ↦ h.le
  refine (integral_nonneg_of_ae hf_nn).lt_of_ne' fun h0 ↦ ?_
  have hfz := (integral_eq_zero_iff_of_nonneg_ae hf_nn hf_int).mp h0
  have hfalse : ∀ᵐ x ∂Pr, False := by
    filter_upwards [hf_pos, hfz] with x hp hz; exact hp.ne' hz
  exact absurd (ae_iff.mp hfalse) (by simp)

/-- Continuity of `x ↦ resettingJointZero D r L s x`. -/
lemma continuous_resettingJointZero (D r L : ℝ) (s : SplitSide) :
    Continuous (resettingJointZero D r L s) := by
  rw [show resettingJointZero D r L s = fun x ↦
      Real.sinh (resettingInvLength D r * (L / 2 + s.sign * x)) /
        Real.sinh (resettingInvLength D r * L) from funext fun x ↦ resettingJointZero_apply ..]
  exact (Real.continuous_sinh.comp
    (continuous_const.mul (continuous_const.add
      (continuous_const.mul continuous_id)))).div_const _

private lemma continuous_cosh_mul (α : ℝ) : Continuous (fun x : ℝ ↦ Real.cosh (α * x)) :=
  Real.continuous_cosh.comp (continuous_const.mul continuous_id)

/-- Bound `Real.cosh (α * x) ≤ Real.cosh (α * L / 2)` for `0 ≤ α`, `0 ≤ L`, `x ∈ [-L/2, L/2]`. -/
lemma cosh_mul_le_cosh {α L x : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hx : x ∈ Icc (-L / 2) (L / 2)) : Real.cosh (α * x) ≤ Real.cosh (α * L / 2) := by
  have hhalf : 0 ≤ α * L / 2 := by positivity
  have hax : |x| ≤ L / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Real.cosh_le_cosh, abs_of_nonneg hhalf, abs_mul, abs_of_nonneg hα]
  calc α * |x| ≤ α * (L / 2) := mul_le_mul_of_nonneg_left hax hα
    _ = α * L / 2 := by ring

/-- Strict bound `Real.cosh (α * x) < Real.cosh (α * L / 2)` on `(-L/2, L/2)`. -/
lemma cosh_mul_lt_cosh {α L x : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hx : x ∈ Ioo (-L / 2) (L / 2)) : Real.cosh (α * x) < Real.cosh (α * L / 2) := by
  have hhalf : 0 < α * L / 2 := by positivity
  have hax : |x| < L / 2 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [Real.cosh_lt_cosh, abs_of_pos hhalf, abs_mul, abs_of_pos hα]
  calc α * |x| < α * (L / 2) := mul_lt_mul_of_pos_left hax hα
    _ = α * L / 2 := by ring

/-- Lower bound `1 ≤ \int \cosh(\alpha x') \, dP_r(x')` for `P_r` on `[-L/2, L/2]`. -/
theorem one_le_integral_cosh_resettingInvLength {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    (D r : ℝ) {L : ℝ} (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) :
    1 ≤ ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr := by
  have hint := integrable_of_continuous_ae_mem_Icc
    (continuous_cosh_mul (resettingInvLength D r)) hPr
  simpa using integral_mono (integrable_const 1) hint fun _ ↦ Real.one_le_cosh _

/-- Upper bound `\int \cosh(\alpha x') \, dP_r(x') ≤ \cosh(\alpha L / 2)` on `[-L/2, L/2]`. -/
theorem integral_cosh_resettingInvLength_le {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    (D r : ℝ) {L : ℝ} (hL : 0 ≤ L) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) :
    ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr ≤
      Real.cosh (resettingInvLength D r * L / 2) := by
  have hint := integrable_of_continuous_ae_mem_Icc
    (continuous_cosh_mul (resettingInvLength D r)) hPr
  simpa using integral_mono_ae hint (integrable_const _)
    (hPr.mono fun _ hx' ↦ cosh_mul_le_cosh (Real.sqrt_nonneg _) hL hx')

/-- Strict upper bound `\int \cosh(\alpha x') \, dP_r(x') < \cosh(\alpha L / 2)` on `(-L/2, L/2)`.
-/
theorem integral_cosh_resettingInvLength_lt {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) :
    ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr <
      Real.cosh (resettingInvLength D r * L / 2) := by
  have hα := resettingInvLength_pos hD hr
  have hc_int := integrable_of_continuous_ae_mem_Icc
    (continuous_cosh_mul (resettingInvLength D r)) (hPr.mono fun _ hx ↦ Ioo_subset_Icc_self hx)
  have hpos := integral_pos_of_ae_pos ((integrable_const _).sub hc_int)
    (hPr.mono fun _ hx' ↦ sub_pos.mpr (cosh_mul_lt_cosh hα hL hx'))
  dsimp only [Pi.sub_apply] at hpos
  rw [integral_sub (integrable_const _) hc_int, integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- Nonnegativity `0 ≤ \int \pi^\sigma_0(x') \, dP_r(x')` for `P_r` on `[-L/2, L/2]`. -/
theorem integral_resettingJointZero_nonneg {Pr : Measure ℝ}
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) : 0 ≤ ∫ x', resettingJointZero D r L s x' ∂Pr :=
  integral_nonneg_of_ae (hPr.mono fun _ hx' ↦ resettingJointZero_nonneg hD hr hL s hx')

/-- Strict positivity `0 < \int \pi^\sigma_0(x') \, dP_r(x')` for `P_r` on `(-L/2, L/2)`. -/
theorem integral_resettingJointZero_pos {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) : 0 < ∫ x', resettingJointZero D r L s x' ∂Pr :=
  integral_pos_of_ae_pos (integrable_of_continuous_ae_mem_Icc
    (continuous_resettingJointZero D r L s) (hPr.mono fun _ hx ↦ Ioo_subset_Icc_self hx))
    (hPr.mono fun _ hx' ↦ resettingJointZero_pos hD hr hL s hx')

/-- Smoothness (`C^2`) of `resettingJoint Pr D r L s n` on `ℝ`. -/
theorem contDiff_resettingJoint (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (n : ℕ) :
    ContDiff ℝ 2 (resettingJoint Pr D r L s n) := by
  cases n with
  | zero =>
    rw [show resettingJoint Pr D r L s 0 = fun x ↦
        Real.sinh (resettingInvLength D r * (L / 2 + s.sign * x)) /
          Real.sinh (resettingInvLength D r * L) from funext fun x ↦ by simp]
    exact ((contDiff_const.mul (contDiff_const.add
      (contDiff_const.mul contDiff_id))).sinh).div_const _
  | succ k =>
    rw [show resettingJoint Pr D r L s (k + 1) = fun x ↦ resettingPrefactor Pr D r L s k *
        (1 - Real.cosh (resettingInvLength D r * x) /
          Real.cosh (resettingInvLength D r * L / 2)) from
      funext fun x ↦ resettingJoint_succ Pr D r L s k x]
    exact contDiff_const.mul (contDiff_const.sub
      (((contDiff_const.mul contDiff_id).cosh).div_const _))

/-- Exact integral representation `\int \pi^\sigma_n(x') \, dP_r(x') = c^\sigma_n`. -/
theorem integral_resettingJoint_eq_resettingPrefactor {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (s : SplitSide) (n : ℕ) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) :
    ∫ x', resettingJoint Pr D r L s n x' ∂Pr = resettingPrefactor Pr D r L s n := by
  cases n with
  | zero => simp [resettingPrefactor_apply]
  | succ k =>
    have hint : Integrable (fun x' ↦
        Real.cosh (resettingInvLength D r * x') /
          Real.cosh (resettingInvLength D r * L / 2)) Pr :=
      (integrable_of_continuous_ae_mem_Icc (continuous_cosh_mul _) hPr).div_const _
    rw [show (fun x' ↦ resettingJoint Pr D r L s (k + 1) x') = fun x' ↦
        resettingPrefactor Pr D r L s k * (1 - Real.cosh (resettingInvLength D r * x') /
          Real.cosh (resettingInvLength D r * L / 2)) from
      funext fun x' ↦ resettingJoint_succ Pr D r L s k x']
    rw [integral_const_mul, integral_sub (integrable_const 1) hint, integral_const,
      probReal_univ, one_smul, integral_div, resettingPrefactor_apply, resettingPrefactor_apply,
      pow_succ]
    ring

/-- Exact recurrence for post-reset averaged joint splitting probabilities (`main.tex:685--686`).
-/
theorem integral_resettingJoint_succ {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (s : SplitSide) (n : ℕ) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) :
    ∫ x', resettingJoint Pr D r L s (n + 1) x' ∂Pr =
      (∫ x', resettingJoint Pr D r L s n x' ∂Pr) *
        (1 - (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
          Real.cosh (resettingInvLength D r * L / 2)) := by
  rw [integral_resettingJoint_eq_resettingPrefactor s (n + 1) hPr,
    integral_resettingJoint_eq_resettingPrefactor s n hPr,
    resettingPrefactor_apply, resettingPrefactor_apply, pow_succ]; ring

private lemma hasDerivAt_deriv_resettingJointZero (D r L : ℝ) (s : SplitSide) (x : ℝ) :
    HasDerivAt (deriv (resettingJointZero D r L s))
      (resettingInvLength D r ^ 2 * resettingJointZero D r L s x) x := by
  set α := resettingInvLength D r
  have hlin : ∀ z, HasDerivAt (fun t ↦ α * (L / 2 + s.sign * t)) (α * s.sign) z := fun z ↦ by
    simpa using (((hasDerivAt_id z).const_mul s.sign).const_add (L / 2)).const_mul α
  have hd1 : deriv (resettingJointZero D r L s) = fun z ↦
      (Real.cosh (α * (L / 2 + s.sign * z)) * (α * s.sign)) / Real.sinh (α * L) := by
    ext z
    have h := (hlin z).sinh.div_const (Real.sinh (α * L))
    rw [show resettingJointZero D r L s = fun t ↦ Real.sinh (α * (L / 2 + s.sign * t)) /
        Real.sinh (α * L) from funext fun t ↦ resettingJointZero_apply ..]
    exact h.deriv
  rw [hd1]
  refine (((hlin x).cosh.mul_const (α * s.sign)).div_const (Real.sinh (α * L))).congr_deriv ?_
  rw [resettingJointZero_apply,
    show Real.sinh (α * (L / 2 + s.sign * x)) * (α * s.sign) * (α * s.sign) / Real.sinh (α * L) =
      α ^ 2 * s.sign ^ 2 * (Real.sinh (α * (L / 2 + s.sign * x)) / Real.sinh (α * L)) by ring,
    SplitSide.sign_sq, mul_one]

private lemma hasDerivAt_deriv_resettingJoint_succ (Pr : Measure ℝ) (D r L : ℝ)
    (s : SplitSide) (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (resettingJoint Pr D r L s (n + 1)))
      (-(resettingPrefactor Pr D r L s n * resettingInvLength D r ^ 2 /
          Real.cosh (resettingInvLength D r * L / 2)) *
        Real.cosh (resettingInvLength D r * x)) x := by
  set α := resettingInvLength D r
  set c := resettingPrefactor Pr D r L s n
  set M := Real.cosh (α * L / 2)
  have hlin : ∀ z, HasDerivAt (fun t ↦ α * t) α z := fun z ↦ by
    simpa using (hasDerivAt_id z).const_mul α
  have hd1 : deriv (resettingJoint Pr D r L s (n + 1)) =
      fun z ↦ -(c * α / M) * Real.sinh (α * z) := by
    ext z
    have h := (((hlin z).cosh.div_const M).const_sub 1).const_mul c
    rw [show resettingJoint Pr D r L s (n + 1) = fun t ↦ c * (1 - Real.cosh (α * t) / M) from
      funext fun t ↦ resettingJoint_succ Pr D r L s n t, h.deriv]
    ring
  rw [hd1]
  exact ((hlin x).sinh.const_mul (-(c * α / M))).congr_deriv (by ring)

/-- Backward Kolmogorov ODE for zero resets (`\eqref{eq:BKEresetting3}` at `n = 0`). -/
theorem resettingJoint_zero_ode (Pr : Measure ℝ) {D r : ℝ} (hD : 0 < D) (hr : 0 ≤ r)
    (L : ℝ) (s : SplitSide) (x : ℝ) :
    D * deriv (deriv (resettingJoint Pr D r L s 0)) x -
      r * resettingJoint Pr D r L s 0 x = 0 := by
  rw [show resettingJoint Pr D r L s 0 = resettingJointZero D r L s from
      funext fun z ↦ resettingJoint_zero Pr D r L s z,
    (hasDerivAt_deriv_resettingJointZero D r L s x).deriv]
  linear_combination resettingJointZero D r L s x * mul_resettingInvLength_sq hD hr

/-- Coupled backward Kolmogorov ODE for `n + 1` resets (`\eqref{eq:BKEresetting3}`). -/
theorem resettingJoint_succ_ode {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (s : SplitSide) (n : ℕ) (x : ℝ)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) :
    D * deriv (deriv (resettingJoint Pr D r L s (n + 1))) x -
      r * resettingJoint Pr D r L s (n + 1) x +
      r * (∫ x', resettingJoint Pr D r L s n x' ∂Pr) = 0 := by
  rw [integral_resettingJoint_eq_resettingPrefactor s n hPr,
    (hasDerivAt_deriv_resettingJoint_succ Pr D r L s n x).deriv, resettingJoint_succ]
  linear_combination -(resettingPrefactor Pr D r L s n *
    Real.cosh (resettingInvLength D r * x) / Real.cosh (resettingInvLength D r * L / 2)) *
    mul_resettingInvLength_sq hD hr

/-- Dirichlet boundary conditions (`\eqref{eq:bc_resetting}`). -/
theorem resettingJoint_boundary (Pr : Measure ℝ) {D r L : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hL : 0 < L) (s : SplitSide) (n : ℕ) (s' : SplitSide) :
    resettingJoint Pr D r L s n (s'.coord (-L / 2) (L / 2)) =
      if n = 0 ∧ s = s' then 1 else 0 := by
  cases n with
  | zero => rw [resettingJoint_zero, resettingJointZero_boundary hD hr hL s s']; simp
  | succ k =>
    rw [resettingJoint_succ, SplitSide.coord_symm]
    have hch_eq : Real.cosh (resettingInvLength D r * (s'.sign * (L / 2))) =
        Real.cosh (resettingInvLength D r * L / 2) := by
      rw [show resettingInvLength D r * (s'.sign * (L / 2)) =
          s'.sign * (resettingInvLength D r * L / 2) by ring]
      cases s' <;> simp [SplitSide.sign_left, SplitSide.sign_right]
    rw [hch_eq, div_self (Real.cosh_pos _).ne', sub_self, mul_zero]; simp

/-- Absorbing Dirichlet boundary conditions (`IsDirichletSplitBC`) for `resettingJoint`. -/
theorem isDirichletSplitBC_resettingJoint (Pr : Measure ℝ) {D r L : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hL : 0 < L) (n : ℕ) :
    IsDirichletSplitBC (-L / 2) (L / 2) (if n = 0 then 1 else 0)
      (fun s x ↦ resettingJoint Pr D r L s n x) := by
  rw [isDirichletSplitBC_iff]; intro s
  have h1 := resettingJoint_boundary Pr hD hr hL s n s
  have h2 := resettingJoint_boundary Pr hD hr hL s n s.other
  have hne : s ≠ s.other := by cases s <;> decide
  cases n <;> simpa [hne] using And.intro h1 h2

private lemma eq_of_helmholtz_dirichlet {D r L : ℝ} (hD : 0 < D) (hr : 0 ≤ r) (hL : 0 < L)
    {f g : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (-L / 2) (L / 2)))
    (hg_cont : ContinuousOn g (Icc (-L / 2) (L / 2)))
    (hf_diff₁ : ∀ x ∈ Ioo (-L / 2) (L / 2), DifferentiableAt ℝ f x)
    (hg_diff₁ : ∀ x, DifferentiableAt ℝ g x)
    (hf_diff₂ : ∀ x ∈ Ioo (-L / 2) (L / 2), DifferentiableAt ℝ (deriv f) x)
    (hg_diff₂ : ∀ x, DifferentiableAt ℝ (deriv g) x)
    (hdiff_ode : ∀ x ∈ Ioo (-L / 2) (L / 2),
      D * (deriv (deriv f) x - deriv (deriv g) x) - r * (f x - g x) = 0)
    (hbc_a : f (-L / 2) = g (-L / 2)) (hbc_b : f (L / 2) = g (L / 2)) :
    ∀ x ∈ Icc (-L / 2) (L / 2), f x = g x := by
  let w : ℝ → ℝ := fun x ↦ f x - g x
  have hd1 : ∀ x ∈ Ioo (-L / 2) (L / 2), deriv w x = deriv f x - deriv g x := fun x hx ↦
    ((hf_diff₁ x hx).hasDerivAt.sub (hg_diff₁ x).hasDerivAt).deriv
  have hev : ∀ x ∈ Ioo (-L / 2) (L / 2), deriv w =ᶠ[𝓝 x] fun z ↦ deriv f z - deriv g z :=
    fun x hx ↦ Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) (fun z hz ↦ hd1 z hz)
  have hzero := eq_zero_of_cooperative_elliptic_dirichlet (S := Unit)
    (a := -L / 2) (b := L / 2) (D := D) (by linarith) hD
    (u := fun x _ ↦ w x) (b_drift := fun _ _ ↦ 0) (Q := fun _ ↦ Matrix.of fun _ _ ↦ -r)
    (fun _ ↦ hf_cont.sub hg_cont) (fun _ x hx ↦ (hf_diff₁ x hx).sub (hg_diff₁ x))
    (fun _ x hx ↦ by rw [(hev x hx).differentiableAt_iff]; exact (hf_diff₂ x hx).sub (hg_diff₂ x))
    (fun _ _ y y' hyy' ↦ absurd (Subsingleton.elim y y') hyy')
    (fun _ _ _ ↦ by simp [hr]) ⟨0, fun _ _ _ ↦ by simp⟩ ⟨r, fun _ _ _ ↦ by simp⟩
    (fun x hx _ ↦ by
      have hd2 : deriv (deriv w) x = deriv (deriv f) x - deriv (deriv g) x := by
        rw [(hev x hx).deriv_eq]
        exact ((hf_diff₂ x hx).hasDerivAt.sub (hg_diff₂ x).hasDerivAt).deriv
      simp only [zero_mul, add_zero, Fintype.univ_punit, Finset.sum_singleton, Matrix.of_apply]
      rw [hd2]; linarith [hdiff_ode x hx])
    (fun _ ↦ by simp [w, hbc_a]) (fun _ ↦ by simp [w, hbc_b])
  intro x hx; linarith [hzero x hx ()]

/-- **Uniqueness of the stochastic resetting joint splitting probabilities** on `[-L/2, L/2]`,
by induction on `n` using `eq_zero_of_cooperative_elliptic_dirichlet`. -/
theorem eq_resettingJoint_of_bke {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) {u : ℕ → ℝ → ℝ}
    (hu_cont : ∀ n, ContinuousOn (u n) (Icc (-L / 2) (L / 2)))
    (hu_diff₁ : ∀ n, ∀ x ∈ Ioo (-L / 2) (L / 2), DifferentiableAt ℝ (u n) x)
    (hu_diff₂ : ∀ n, ∀ x ∈ Ioo (-L / 2) (L / 2), DifferentiableAt ℝ (deriv (u n)) x)
    (hode0 : ∀ x ∈ Ioo (-L / 2) (L / 2), D * deriv (deriv (u 0)) x - r * u 0 x = 0)
    (hodes : ∀ n, ∀ x ∈ Ioo (-L / 2) (L / 2),
      D * deriv (deriv (u (n + 1))) x - r * u (n + 1) x + r * (∫ x', u n x' ∂Pr) = 0)
    (hbc : ∀ n s', u n (s'.coord (-L / 2) (L / 2)) = if n = 0 ∧ s = s' then 1 else 0) :
    ∀ n, ∀ x ∈ Icc (-L / 2) (L / 2), u n x = resettingJoint Pr D r L s n x := by
  have hpi_cont : ∀ n, ContinuousOn (resettingJoint Pr D r L s n) (Icc (-L / 2) (L / 2)) :=
    fun n ↦ (contDiff_resettingJoint Pr D r L s n).continuous.continuousOn
  have hpi_diff₁ : ∀ n x, DifferentiableAt ℝ (resettingJoint Pr D r L s n) x :=
    fun n x ↦ (contDiff_resettingJoint Pr D r L s n).differentiable (by decide) x
  have hpi_diff₂ : ∀ n x, DifferentiableAt ℝ (deriv (resettingJoint Pr D r L s n)) x :=
    fun n x ↦ (((contDiff_succ_iff_deriv (n := 1)).mp
      (contDiff_resettingJoint Pr D r L s n)).2.2).differentiable one_ne_zero x
  intro n; induction n with
  | zero =>
    refine eq_of_helmholtz_dirichlet hD hr.le hL (hu_cont 0) (hpi_cont 0) (hu_diff₁ 0)
      (hpi_diff₁ 0) (hu_diff₂ 0) (hpi_diff₂ 0)
      (fun x hx ↦ by linarith [hode0 x hx, resettingJoint_zero_ode Pr hD hr.le L s x]) ?_ ?_
    · rw [← SplitSide.coord_left (-L / 2) (L / 2), hbc 0 .left,
        resettingJoint_boundary Pr hD hr hL s 0 .left]
    · rw [← SplitSide.coord_right (-L / 2) (L / 2), hbc 0 .right,
        resettingJoint_boundary Pr hD hr hL s 0 .right]
  | succ k ih =>
    have hint_eq := integral_congr_ae (hPr.mono fun x hx ↦ ih x hx)
    refine eq_of_helmholtz_dirichlet hD hr.le hL (hu_cont (k + 1)) (hpi_cont (k + 1))
      (hu_diff₁ (k + 1)) (hpi_diff₁ (k + 1)) (hu_diff₂ (k + 1)) (hpi_diff₂ (k + 1))
      (fun x hx ↦ by
        have h1 := hodes k x hx; rw [hint_eq] at h1
        linarith [resettingJoint_succ_ode hD hr.le s k x hPr]) ?_ ?_
    · rw [← SplitSide.coord_left (-L / 2) (L / 2), hbc (k + 1) .left,
        resettingJoint_boundary Pr hD hr hL s (k + 1) .left]
    · rw [← SplitSide.coord_right (-L / 2) (L / 2), hbc (k + 1) .right,
        resettingJoint_boundary Pr hD hr hL s (k + 1) .right]

/-- $C^2$ specialization of `eq_resettingJoint_of_bke` for globally `ContDiff ℝ 2` families. -/
theorem eq_resettingJoint_of_contDiff {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) {u : ℕ → ℝ → ℝ}
    (hu : ∀ n, ContDiff ℝ 2 (u n))
    (hode0 : ∀ x ∈ Ioo (-L / 2) (L / 2), D * deriv (deriv (u 0)) x - r * u 0 x = 0)
    (hodes : ∀ n, ∀ x ∈ Ioo (-L / 2) (L / 2),
      D * deriv (deriv (u (n + 1))) x - r * u (n + 1) x + r * (∫ x', u n x' ∂Pr) = 0)
    (hbc : ∀ n s', u n (s'.coord (-L / 2) (L / 2)) = if n = 0 ∧ s = s' then 1 else 0) :
    ∀ n, ∀ x ∈ Icc (-L / 2) (L / 2), u n x = resettingJoint Pr D r L s n x :=
  eq_resettingJoint_of_bke hD hr hL s hPr (fun n ↦ (hu n).continuous.continuousOn)
    (fun n x _ ↦ (hu n).differentiable (by decide) x)
    (fun n x _ ↦ ((contDiff_succ_iff_deriv (n := 1)).mp (hu n)).2.2.differentiable
      one_ne_zero x) hode0 hodes hbc

end ODEsAndUniqueness

/-! ### 3. Geometric Sum, Normalization, Symmetry, Extrema, and Rare-Reset Limit -/

section GeometricSumAndProperties

/-- At-least-once joint exit probability `\pi^\sigma_R(x)` (`\eqref{eq:CSPhavingreset}`). -/
def resettingJointAtLeastOnce (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (x : ℝ) : ℝ :=
  ((∫ x', resettingJointZero D r L s x' ∂Pr) /
    (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)) *
    (Real.cosh (resettingInvLength D r * L / 2) - Real.cosh (resettingInvLength D r * x))

lemma resettingJointAtLeastOnce_def : resettingJointAtLeastOnce = fun Pr D r L s x ↦
    ((∫ x', resettingJointZero D r L s x' ∂Pr) /
      (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)) *
      (Real.cosh (resettingInvLength D r * L / 2) -
        Real.cosh (resettingInvLength D r * x)) := by rfl

@[simp, grind =] lemma resettingJointAtLeastOnce_apply (Pr : Measure ℝ) (D r L : ℝ)
    (s : SplitSide) (x : ℝ) : resettingJointAtLeastOnce Pr D r L s x =
    ((∫ x', resettingJointZero D r L s x' ∂Pr) /
      (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)) *
      (Real.cosh (resettingInvLength D r * L / 2) -
        Real.cosh (resettingInvLength D r * x)) := by rfl

/-- Explicit `\sinh`/`\cosh` form of `resettingJointAtLeastOnce` (`\eqref{eq:CSPhavingreset}`). -/
theorem resettingJointAtLeastOnce_eq_sinh (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide)
    (x : ℝ) :
    resettingJointAtLeastOnce Pr D r L s x =
      ((∫ x', Real.sinh (resettingInvLength D r * (L / 2 + s.sign * x')) ∂Pr) /
          Real.sinh (resettingInvLength D r * L)) *
        ((Real.cosh (resettingInvLength D r * L / 2) - Real.cosh (resettingInvLength D r * x)) /
          (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)) := by
  simp only [resettingJointAtLeastOnce_apply, resettingJointZero_apply, integral_div]; ring

/-- Nonnegativity of `resettingJointAtLeastOnce` on `[-L/2, L/2]`. -/
theorem resettingJointAtLeastOnce_nonneg {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Icc (-L / 2) (L / 2)) :
    0 ≤ resettingJointAtLeastOnce Pr D r L s x := by
  have hnum := integral_resettingJointZero_nonneg hD hr hL s hPr
  have hden := one_le_integral_cosh_resettingInvLength D r hPr
  rw [resettingJointAtLeastOnce_apply]
  exact mul_nonneg (div_nonneg hnum (by linarith))
    (sub_nonneg.mpr (cosh_mul_le_cosh (Real.sqrt_nonneg (r / D)) hL.le hx))

/-- Strict positivity of `resettingJointAtLeastOnce` on `(-L/2, L/2)` for `P_r` on `(-L/2, L/2)`.
-/
theorem resettingJointAtLeastOnce_pos {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L x : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    0 < resettingJointAtLeastOnce Pr D r L s x := by
  have hα := resettingInvLength_pos hD hr
  have hnum := integral_resettingJointZero_pos hD hr hL s hPr
  have hIcc := hPr.mono fun _ h ↦ Ioo_subset_Icc_self h
  have hden := one_le_integral_cosh_resettingInvLength D r hIcc
  rw [resettingJointAtLeastOnce_apply]
  exact mul_pos (div_pos hnum (by linarith)) (sub_pos.mpr (cosh_mul_lt_cosh hα hL hx))

private lemma hasSum_resettingJoint_of_cosh_bounds (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide)
    (x : ℝ) (hC_pos : 0 < ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)
    (hC_le : ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr ≤
      Real.cosh (resettingInvLength D r * L / 2)) :
    HasSum (fun n : ℕ ↦ resettingJoint Pr D r L s (n + 1) x)
      (resettingJointAtLeastOnce Pr D r L s x) := by
  set M := Real.cosh (resettingInvLength D r * L / 2)
  set C := ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr
  set A := ∫ x', resettingJointZero D r L s x' ∂Pr
  set q := 1 - C / M
  have hM_pos : 0 < M := Real.cosh_pos _
  have hq0 : 0 ≤ q := sub_nonneg.mpr ((div_le_one hM_pos).mpr hC_le)
  have hq1 : q < 1 := sub_lt_self 1 (div_pos hC_pos hM_pos)
  have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_left
    (A * (1 - Real.cosh (resettingInvLength D r * x) / M))
  have hterm : (fun n : ℕ ↦ (A * (1 - Real.cosh (resettingInvLength D r * x) / M)) * q ^ n) =
      fun n : ℕ ↦ resettingJoint Pr D r L s (n + 1) x := by
    ext n; rw [resettingJoint_succ, resettingPrefactor_apply]; ring
  have hval : (A * (1 - Real.cosh (resettingInvLength D r * x) / M)) * (1 - q)⁻¹ =
      resettingJointAtLeastOnce Pr D r L s x := by
    rw [show 1 - q = C / M by dsimp [q]; ring, resettingJointAtLeastOnce_apply]
    have hC0 : C ≠ 0 := hC_pos.ne'; have hM0 : M ≠ 0 := hM_pos.ne'
    dsimp only [A, C, M]; field_simp
  rwa [hterm, hval] at hgeom

/-- Geometric summation under `0 < \int \cosh(\alpha x') dP_r(x') < \cosh(\alpha L / 2)`. -/
theorem hasSum_resettingJoint_of_cosh_lt (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (x : ℝ)
    (hC_pos : 0 < ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)
    (hC_lt : ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr <
      Real.cosh (resettingInvLength D r * L / 2)) :
    HasSum (fun n : ℕ ↦ resettingJoint Pr D r L s (n + 1) x)
      (resettingJointAtLeastOnce Pr D r L s x) :=
  hasSum_resettingJoint_of_cosh_bounds Pr D r L s x hC_pos hC_lt.le

/-- Geometric summation for `P_r` supported on `[-L/2, L/2]`. -/
theorem hasSum_resettingJoint_of_ae_mem_Icc {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hL : 0 ≤ L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (x : ℝ) :
    HasSum (fun n : ℕ ↦ resettingJoint Pr D r L s (n + 1) x)
      (resettingJointAtLeastOnce Pr D r L s x) :=
  hasSum_resettingJoint_of_cosh_bounds Pr D r L s x
    (by linarith [one_le_integral_cosh_resettingInvLength D r hPr])
    (integral_cosh_resettingInvLength_le D r hL hPr)

/-- Exact geometric summation `\sum_{n=1}^\infty \pi^\sigma_n(x) = \pi^\sigma_R(x)`
(`\eqref{eq:CSPhavingreset}`). -/
theorem hasSum_resettingJoint {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (x : ℝ) :
    HasSum (fun n : ℕ ↦ resettingJoint Pr D r L s (n + 1) x)
      (resettingJointAtLeastOnce Pr D r L s x) := by
  have hIcc := hPr.mono fun _ hx ↦ Ioo_subset_Icc_self hx
  exact hasSum_resettingJoint_of_cosh_lt Pr D r L s x
    (by linarith [one_le_integral_cosh_resettingInvLength D r hIcc])
    (integral_cosh_resettingInvLength_lt hD hr hL hPr)

/-- `tsum` form of `\eqref{eq:CSPhavingreset}` for `P_r` supported on `[-L/2, L/2]`. -/
theorem tsum_resettingJoint_of_ae_mem_Icc {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hL : 0 ≤ L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (x : ℝ) :
    ∑' n : ℕ, resettingJoint Pr D r L s (n + 1) x = resettingJointAtLeastOnce Pr D r L s x :=
  (hasSum_resettingJoint_of_ae_mem_Icc hL s hPr x).tsum_eq

/-- `tsum` form of `\eqref{eq:CSPhavingreset}`:
`\sum_{n=1}^\infty \pi^\sigma_n(x) = \pi^\sigma_R(x)`. -/
theorem tsum_resettingJoint {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (x : ℝ) :
    ∑' n : ℕ, resettingJoint Pr D r L s (n + 1) x = resettingJointAtLeastOnce Pr D r L s x :=
  (hasSum_resettingJoint hD hr hL s hPr x).tsum_eq

/-- Summability of `n ↦ resettingJoint Pr D r L s n x` over all `n : ℕ`. -/
theorem summable_resettingJoint {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hL : 0 ≤ L) (s : SplitSide) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (x : ℝ) :
    Summable (fun n : ℕ ↦ resettingJoint Pr D r L s n x) :=
  (summable_nat_add_iff 1).mp (hasSum_resettingJoint_of_ae_mem_Icc hL s hPr x).summable

/-- Full series sum `\sum_{n=0}^\infty \pi^\sigma_n(x) = \pi^\sigma_0(x) + \pi^\sigma_R(x)`. -/
theorem tsum_resettingJoint_all {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hL : 0 ≤ L) (s : SplitSide) (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (x : ℝ) :
    ∑' n : ℕ, resettingJoint Pr D r L s n x =
      resettingJointZero D r L s x + resettingJointAtLeastOnce Pr D r L s x := by
  rw [(summable_resettingJoint hL s hPr x).tsum_eq_zero_add, resettingJoint_zero,
    tsum_resettingJoint_of_ae_mem_Icc hL s hPr x]

/-- Total probability `p_{\mathrm{reset}}(x)` of resetting before exiting (`main.tex:718`). -/
def resettingProb (D r L x : ℝ) : ℝ :=
  (2 * Real.sinh (resettingInvLength D r * L / 2) / Real.sinh (resettingInvLength D r * L)) *
    (Real.cosh (resettingInvLength D r * L / 2) - Real.cosh (resettingInvLength D r * x))

lemma resettingProb_def : resettingProb = fun D r L x ↦
    (2 * Real.sinh (resettingInvLength D r * L / 2) / Real.sinh (resettingInvLength D r * L)) *
      (Real.cosh (resettingInvLength D r * L / 2) -
        Real.cosh (resettingInvLength D r * x)) := by rfl

@[simp, grind =] lemma resettingProb_apply (D r L x : ℝ) : resettingProb D r L x =
    (2 * Real.sinh (resettingInvLength D r * L / 2) / Real.sinh (resettingInvLength D r * L)) *
      (Real.cosh (resettingInvLength D r * L / 2) -
        Real.cosh (resettingInvLength D r * x)) := by rfl

/-- Simplified hyperbolic form
`p_{\mathrm{reset}}(x) = 1 - \cosh(\alpha x) / \cosh(\alpha L / 2)`. -/
theorem resettingProb_eq_one_sub_cosh_div {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (x : ℝ) :
    resettingProb D r L x =
      1 - Real.cosh (resettingInvLength D r * x) /
        Real.cosh (resettingInvLength D r * L / 2) := by
  have hα := resettingInvLength_pos hD hr
  have hsh : Real.sinh (resettingInvLength D r * L / 2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have hch : Real.cosh (resettingInvLength D r * L / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hL2 : Real.sinh (resettingInvLength D r * L) =
      2 * Real.sinh (resettingInvLength D r * L / 2) *
        Real.cosh (resettingInvLength D r * L / 2) := by
    conv_lhs =>
      rw [show resettingInvLength D r * L = 2 * (resettingInvLength D r * L / 2) by ring,
        Real.sinh_two_mul]
  rw [resettingProb_apply, hL2]; field_simp

/-- Sum of at-least-once exit probabilities equals `p_{\mathrm{reset}}(x)` (`main.tex:718`). -/
theorem resettingJointAtLeastOnce_left_add_right {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (x : ℝ) :
    resettingJointAtLeastOnce Pr D r L .left x + resettingJointAtLeastOnce Pr D r L .right x =
      resettingProb D r L x := by
  have hC0 : (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) ≠ 0 := by
    linarith [one_le_integral_cosh_resettingInvLength D r hPr]
  have hch0 : Real.cosh (resettingInvLength D r * L / 2) ≠ 0 := (Real.cosh_pos _).ne'
  have hiL := integrable_of_continuous_ae_mem_Icc (continuous_resettingJointZero D r L .left) hPr
  have hiR := integrable_of_continuous_ae_mem_Icc (continuous_resettingJointZero D r L .right) hPr
  have hsum_int :
      ∫ x', resettingJointZero D r L .left x' ∂Pr + ∫ x', resettingJointZero D r L .right x' ∂Pr =
        (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) /
          Real.cosh (resettingInvLength D r * L / 2) := by
    rw [← integral_add hiL hiR]; simp_rw [resettingJointZero_add_eq hD hr hL, integral_div]
  rw [resettingJointAtLeastOnce_apply, resettingJointAtLeastOnce_apply,
    resettingProb_eq_one_sub_cosh_div hD hr hL, ← add_mul, ← add_div, hsum_int]
  field_simp

/-- **Total exit probability normalization**:
`\sum_{\sigma} (\pi^\sigma_0(x) + \pi^\sigma_R(x)) = 1`. -/
theorem sum_resettingJointZero_add_atLeastOnce_eq_one {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (x : ℝ) :
    ∑ s : SplitSide, (resettingJointZero D r L s x +
      resettingJointAtLeastOnce Pr D r L s x) = 1 := by
  rw [sum_splitSide]
  have h0 := resettingJointZero_add_eq hD hr hL x
  have hR := resettingJointAtLeastOnce_left_add_right hD hr hL hPr x
  rw [resettingProb_eq_one_sub_cosh_div hD hr hL] at hR; linarith

/-- **Total exit series normalization**:
`\sum_{\sigma} (\pi^\sigma_0(x) + \sum_{n=1}^\infty \pi^\sigma_n(x)) = 1`. -/
theorem sum_resettingJointZero_add_tsum_eq_one {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (x : ℝ) :
    ∑ s : SplitSide, (resettingJointZero D r L s x +
      ∑' n : ℕ, resettingJoint Pr D r L s (n + 1) x) = 1 := by
  simp_rw [tsum_resettingJoint hD hr hL _ hPr]
  exact sum_resettingJointZero_add_atLeastOnce_eq_one hD hr hL
    (hPr.mono fun _ hx ↦ Ioo_subset_Icc_self hx) x

/-- Evenness of `\pi^\sigma_R(x)` in the initial position `x` (`main.tex:715`). -/
theorem resettingJointAtLeastOnce_neg (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) (x : ℝ) :
    resettingJointAtLeastOnce Pr D r L s (-x) = resettingJointAtLeastOnce Pr D r L s x := by
  simp [resettingJointAtLeastOnce_apply, mul_neg]

/-- `x`-independent resetting exit factor `\mathcal{G}(\alpha, L; P_r)` (`main.tex:720`). -/
def resettingFactor (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) : ℝ :=
  Real.cosh (resettingInvLength D r * L / 2) * (∫ x', resettingJointZero D r L s x' ∂Pr) /
    (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)

lemma resettingFactor_def : resettingFactor = fun Pr D r L s ↦
    Real.cosh (resettingInvLength D r * L / 2) * (∫ x', resettingJointZero D r L s x' ∂Pr) /
      (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) := by rfl

@[simp, grind =] lemma resettingFactor_apply (Pr : Measure ℝ) (D r L : ℝ) (s : SplitSide) :
    resettingFactor Pr D r L s =
      Real.cosh (resettingInvLength D r * L / 2) * (∫ x', resettingJointZero D r L s x' ∂Pr) /
        (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) := by rfl

/-- Factorization `\pi^\sigma_R(x) = \mathcal{G}(\alpha, L; P_r) p_{\mathrm{reset}}(x)`. -/
theorem resettingJointAtLeastOnce_eq_factor_mul_prob (Pr : Measure ℝ) {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) (x : ℝ) :
    resettingJointAtLeastOnce Pr D r L s x =
      resettingFactor Pr D r L s * resettingProb D r L x := by
  rw [resettingProb_eq_one_sub_cosh_div hD hr hL, resettingJointAtLeastOnce_apply,
    resettingFactor_apply]
  have hch : Real.cosh (resettingInvLength D r * L / 2) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp

/-- Midpoint initialization `x = 0` maximizes `\pi^\sigma_R(x)` (`main.tex:713`). -/
theorem resettingJointAtLeastOnce_le_center {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (x : ℝ) :
    resettingJointAtLeastOnce Pr D r L s x ≤ resettingJointAtLeastOnce Pr D r L s 0 := by
  have hnum := integral_resettingJointZero_nonneg hD hr hL s hPr
  have hden := one_le_integral_cosh_resettingInvLength D r hPr
  have hfac : 0 ≤ (∫ x', resettingJointZero D r L s x' ∂Pr) /
      (∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) := div_nonneg hnum (by linarith)
  have hch : Real.cosh (resettingInvLength D r * 0) ≤ Real.cosh (resettingInvLength D r * x) := by
    rw [mul_zero, Real.cosh_zero]; exact Real.one_le_cosh _
  rw [resettingJointAtLeastOnce_apply, resettingJointAtLeastOnce_apply]
  exact mul_le_mul_of_nonneg_left (by linarith) hfac

/-- Upper bound for localized resetting point `x_r ∈ [-L/2, L/2]` (`main.tex:714`). -/
theorem resettingJointAtLeastOnce_dirac_le {D r L x_r x : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hxr : x_r ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Icc (-L / 2) (L / 2)) :
    resettingJointAtLeastOnce (Measure.dirac x_r) D r L s x ≤
      (1 / Real.cosh (resettingInvLength D r * L / 2)) *
        (Real.cosh (resettingInvLength D r * L / 2) -
          Real.cosh (resettingInvLength D r * x)) := by
  set α := resettingInvLength D r
  have hα := resettingInvLength_pos hD hr
  have hfrac_le : resettingJointZero D r L s x_r / Real.cosh (α * x_r) ≤
      1 / Real.cosh (α * L / 2) := by
    rw [resettingJointZero_apply, div_div, div_le_div_iff₀
      (mul_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)) (Real.cosh_pos _),
      one_mul]
    have hL2 : Real.sinh (α * L) = 2 * Real.sinh (α * L / 2) * Real.cosh (α * L / 2) := by
      conv_lhs => rw [show α * L = 2 * (α * L / 2) by ring, Real.sinh_two_mul]
    have hch_s : Real.cosh (α * (s.sign * x_r)) = Real.cosh (α * x_r) := by
      rw [show α * (s.sign * x_r) = s.sign * (α * x_r) by ring]
      cases s <;> simp [SplitSide.sign_left, SplitSide.sign_right]
    have hgap : 0 ≤ Real.sinh (α * L / 2 - α * (s.sign * x_r)) := by
      apply Real.sinh_nonneg_iff.mpr
      have h := (nonneg_of_mem_Icc_mid s.other hxr).1
      rw [SplitSide.sign_other] at h; nlinarith
    have hch_nn : 0 ≤ Real.cosh (α * L / 2) := (Real.cosh_pos _).le
    rw [hL2, show α * (L / 2 + s.sign * x_r) = α * L / 2 + α * (s.sign * x_r) by ring,
      Real.sinh_add, Real.sinh_sub, hch_s] at *
    nlinarith
  rw [resettingJointAtLeastOnce_apply, integral_dirac, integral_dirac]
  exact mul_le_mul_of_nonneg_right hfrac_le (sub_nonneg.mpr (cosh_mul_le_cosh hα.le hL.le hx))

/-- At `x_r = \sigma L / 2`, the Dirac at-least-once probability attains its upper bound. -/
theorem resettingJointAtLeastOnce_dirac_boundary {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide) (x : ℝ) :
    resettingJointAtLeastOnce (Measure.dirac (s.sign * (L / 2))) D r L s x =
      (1 / Real.cosh (resettingInvLength D r * L / 2)) *
        (Real.cosh (resettingInvLength D r * L / 2) -
          Real.cosh (resettingInvLength D r * x)) := by
  have h1 : resettingJointZero D r L s (s.sign * (L / 2)) = 1 := by
    rw [← SplitSide.coord_symm L s, resettingJointZero_boundary hD hr hL s s]; simp
  have h2 : Real.cosh (resettingInvLength D r * (s.sign * (L / 2))) =
      Real.cosh (resettingInvLength D r * L / 2) := by
    rw [show resettingInvLength D r * (s.sign * (L / 2)) =
      s.sign * (resettingInvLength D r * L / 2) by ring]
    cases s <;> simp [SplitSide.sign_left, SplitSide.sign_right]
  rw [resettingJointAtLeastOnce_apply, integral_dirac, integral_dirac, h1, h2]

/-- Boundary reset `x_r = \sigma L / 2` maximizes `resettingJointAtLeastOnce` on `[-L/2, L/2]`. -/
theorem resettingJointAtLeastOnce_dirac_le_boundary {D r L x_r x : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hxr : x_r ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Icc (-L / 2) (L / 2)) :
    resettingJointAtLeastOnce (Measure.dirac x_r) D r L s x ≤
      resettingJointAtLeastOnce (Measure.dirac (s.sign * (L / 2))) D r L s x := by
  rw [resettingJointAtLeastOnce_dirac_boundary hD hr hL s x]
  exact resettingJointAtLeastOnce_dirac_le hD hr hL s hxr hx

/-- Limit `Real.sinh (α * c) / α → c` as `α → 0⁺`. -/
lemma tendsto_sinh_mul_div_self (c : ℝ) :
    Tendsto (fun α : ℝ ↦ Real.sinh (α * c) / α) (𝓝[>] 0) (𝓝 c) := by
  have hd : HasDerivAt (fun α : ℝ ↦ Real.sinh (α * c)) c 0 := by
    simpa [Real.cosh_zero] using ((hasDerivAt_id (0 : ℝ)).mul_const c).sinh
  refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ h ↦ ne_of_gt (mem_Ioi.mp h))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α _; simp [slope_def_field]

/-- **Rare-reset asymptotic (`\alpha \to 0^+`, `main.tex:722--725`)**: the post-reset exit ratio
tends to `1 / 2 + \sigma \langle x_r \rangle / L`. -/
theorem tendsto_resettingFactor_div_cosh_nhdsWithin_zero {Pr : Measure ℝ}
    [IsProbabilityMeasure Pr] {L : ℝ} (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) :
    Tendsto (fun α ↦ (∫ x', Real.sinh (α * (L / 2 + s.sign * x')) / Real.sinh (α * L) ∂Pr) /
        (∫ x', Real.cosh (α * x') ∂Pr))
      (𝓝[>] 0) (𝓝 (1 / 2 + s.sign * (∫ x', x' ∂Pr) / L)) := by
  have hnum_lim : Tendsto (fun α ↦ ∫ x', Real.sinh (α * (L / 2 + s.sign * x')) /
        Real.sinh (α * L) ∂Pr)
      (𝓝[>] 0) (𝓝 (1 / 2 + s.sign * (∫ x', x' ∂Pr) / L)) := by
    have hint_id : Integrable (fun x' : ℝ ↦ x') Pr :=
      integrable_of_continuous_ae_mem_Icc continuous_id hPr
    have hint_lim :
        ∫ x', (L / 2 + s.sign * x') / L ∂Pr = 1 / 2 + s.sign * (∫ x', x' ∂Pr) / L := by
      rw [integral_div, integral_add (integrable_const _) (hint_id.const_mul s.sign),
        integral_const, probReal_univ, one_smul, integral_const_mul]; field_simp
    rw [← hint_lim]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · refine Eventually.of_forall fun α ↦ ?_
      exact ((Real.continuous_sinh.comp (continuous_const.mul (continuous_const.add
        (continuous_const.mul continuous_id)))).div_const _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with α hα
      have hα_pos : 0 < α := mem_Ioi.mp hα
      have hsh_pos : 0 < Real.sinh (α * L) := Real.sinh_pos_iff.mpr (by positivity)
      filter_upwards [hPr] with x' hx'
      obtain ⟨hm0, hmL⟩ := nonneg_of_mem_Icc_mid s hx'
      rw [Real.norm_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hα_pos.le hm0))
        hsh_pos.le)]
      exact (div_le_one hsh_pos).mpr
        (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left hmL hα_pos.le))
    · refine Eventually.of_forall fun x' ↦ ?_
      refine ((tendsto_sinh_mul_div_self _).div (tendsto_sinh_mul_div_self L) hL.ne').congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α hα
      rw [Pi.div_apply, div_div_div_cancel_right₀ (mem_Ioi.mp hα).ne']
  have hden_lim : Tendsto (fun α ↦ ∫ x', Real.cosh (α * x') ∂Pr) (𝓝[>] 0) (𝓝 1) := by
    rw [show (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂Pr by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.cosh (L / 2)) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun α ↦ (continuous_cosh_mul α).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with α hα
      filter_upwards [hPr] with x' hx'
      rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
      exact (cosh_mul_le_cosh hα.1.le hL.le hx').trans (by
        rw [Real.cosh_le_cosh, abs_of_nonneg (show 0 ≤ α * L / 2 by nlinarith [hα.1, hL]),
          abs_of_nonneg (by positivity)]
        nlinarith [hα.2, hL])
    · refine Eventually.of_forall fun x' ↦ ?_
      have hc : ContinuousAt (fun α : ℝ ↦ Real.cosh (α * x')) 0 :=
        (Real.continuous_cosh.comp (continuous_id.mul continuous_const)).continuousAt
      exact (by simpa using hc.tendsto :
        Tendsto (fun α : ℝ ↦ Real.cosh (α * x')) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun α ↦ (∫ x', Real.sinh (α * (L / 2 + s.sign * x')) /
      Real.sinh (α * L) ∂Pr) / (∫ x', Real.cosh (α * x') ∂Pr)) (𝓝[>] 0)
      (𝓝 ((1 / 2 + s.sign * (∫ x', x' ∂Pr) / L) / 1)) :=
    (hnum_lim.div hden_lim one_ne_zero).congr fun _ ↦ rfl
  simpa only [div_one] using hratio

/-- Rare-reset limit `r → 0⁺` of `resettingFactor Pr D r L s` (`main.tex:722--725`). -/
theorem tendsto_resettingFactor_r_nhdsWithin_zero {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D L : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) :
    Tendsto (fun r ↦ resettingFactor Pr D r L s) (𝓝[>] 0)
      (𝓝 (1 / 2 + s.sign * (∫ x', x' ∂Pr) / L)) := by
  have hα_lim : Tendsto (fun r ↦ resettingInvLength D r) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun r : ℝ ↦ Real.sqrt (r / D)) 0 :=
        Real.continuous_sqrt.continuousAt.comp (continuousAt_id.div_const D)
      exact (by simpa [resettingInvLength_apply] using hc.tendsto :
        Tendsto (fun r ↦ resettingInvLength D r) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact resettingInvLength_pos hD (mem_Ioi.mp hr)
  have hcosh_lim : Tendsto (fun α : ℝ ↦ Real.cosh (α * L / 2)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun α : ℝ ↦ Real.cosh (α * L / 2)) 0 :=
      (Real.continuous_cosh.comp ((continuous_id.mul continuous_const).div_const 2)).continuousAt
    exact (by simpa using hc.tendsto :
      Tendsto (fun α : ℝ ↦ Real.cosh (α * L / 2)) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds
  have hcomp := (hcosh_lim.mul (tendsto_resettingFactor_div_cosh_nhdsWithin_zero hL s hPr)).comp
    hα_lim
  rw [one_mul] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r _
  simp only [Function.comp_apply, resettingFactor_apply, resettingJointZero_apply]; ring

/-- `x`-independent proportionality between `\pi^\sigma_R(x)` and `\pi^{-\sigma}_R(x)`
(`main.tex:715`). -/
theorem resettingJointAtLeastOnce_eq_ratio_mul {Pr : Measure ℝ} [IsProbabilityMeasure Pr]
    {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (x : ℝ) :
    resettingJointAtLeastOnce Pr D r L s x =
      ((∫ x', resettingJointZero D r L s x' ∂Pr) /
        (∫ x', resettingJointZero D r L s.other x' ∂Pr)) *
        resettingJointAtLeastOnce Pr D r L s.other x := by
  have hother_ne : (∫ x', resettingJointZero D r L s.other x' ∂Pr) ≠ 0 :=
    (integral_resettingJointZero_pos hD hr hL s.other hPr).ne'
  rw [resettingJointAtLeastOnce_apply, resettingJointAtLeastOnce_apply, ← mul_assoc,
    div_mul_div_cancel₀ hother_ne]

/-- Rare-reset factorization ratio
`\pi^\sigma_R(x) / p_{\mathrm{reset}}(x) \to 1 / 2 + \sigma \langle x_r \rangle / L` as
`r \to 0^+` for `x \in (-L / 2, L / 2)` (`main.tex:724`). -/
theorem tendsto_resettingJointAtLeastOnce_div_prob_nhdsWithin_zero {Pr : Measure ℝ}
    [IsProbabilityMeasure Pr] {D L x : ℝ} (hD : 0 < D) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Icc (-L / 2) (L / 2)) (hx : x ∈ Ioo (-L / 2) (L / 2)) :
    Tendsto (fun r ↦ resettingJointAtLeastOnce Pr D r L s x / resettingProb D r L x)
      (𝓝[>] 0) (𝓝 (1 / 2 + s.sign * (∫ x', x' ∂Pr) / L)) := by
  refine (tendsto_resettingFactor_r_nhdsWithin_zero hD hL s hPr).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := mem_Ioi.mp hr
  have hp_pos : 0 < resettingProb D r L x := by
    rw [resettingProb_eq_one_sub_cosh_div hD hr_pos hL x]
    exact sub_pos.mpr ((div_lt_one (Real.cosh_pos _)).mpr
      (cosh_mul_lt_cosh (resettingInvLength_pos hD hr_pos) hL hx))
  rw [resettingJointAtLeastOnce_eq_factor_mul_prob Pr hD hr_pos hL s x,
    mul_div_cancel_right₀ _ hp_pos.ne']

/-- Exact series for the unnormalized first moment `\sum_{n=0}^\infty n \pi^\sigma_n(x)`
(`main.tex:698`). -/
theorem hasSum_coe_mul_resettingJoint {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (x : ℝ) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * resettingJoint Pr D r L s n x)
      (resettingJointAtLeastOnce Pr D r L s x *
        (Real.cosh (resettingInvLength D r * L / 2) /
          ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr)) := by
  have hIcc := hPr.mono fun _ hx' ↦ Ioo_subset_Icc_self hx'
  set M := Real.cosh (resettingInvLength D r * L / 2)
  set C := ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr
  set A := ∫ x', resettingJointZero D r L s x' ∂Pr
  set q := 1 - C / M
  have hM_pos : 0 < M := Real.cosh_pos _
  have hC_ge := one_le_integral_cosh_resettingInvLength D r hIcc
  have hC_pos : 0 < C := by linarith
  have hC_lt : C < M := integral_cosh_resettingInvLength_lt hD hr hL hPr
  have hq0 : 0 < q := sub_pos.mpr ((div_lt_one hM_pos).mpr hC_lt)
  have hq1 : q < 1 := sub_lt_self 1 (div_pos hC_pos hM_pos)
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hs1 := hasSum_coe_mul_geometric_of_norm_lt_one hq_norm
  have hs2 := hasSum_geometric_of_lt_one hq0.le hq1
  have hsum_succ : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * q ^ m) (1 / (1 - q) ^ 2) := by
    have hadd := hs1.add hs2
    have hval : q / (1 - q) ^ 2 + (1 - q)⁻¹ = 1 / (1 - q) ^ 2 := by
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
      field_simp; ring
    rw [hval] at hadd
    refine hadd.congr_fun fun m ↦ ?_
    push_cast; ring
  have hmul := hsum_succ.mul_left (A * (1 - Real.cosh (resettingInvLength D r * x) / M))
  have htarget :
      (A * (1 - Real.cosh (resettingInvLength D r * x) / M)) * (1 / (1 - q) ^ 2) =
        resettingJointAtLeastOnce Pr D r L s x * (M / C) := by
    rw [show 1 - q = C / M by dsimp [q]; ring, resettingJointAtLeastOnce_apply]
    have hC0 : C ≠ 0 := hC_pos.ne'; have hM0 : M ≠ 0 := hM_pos.ne'
    dsimp only [A, C, M]; field_simp
  rw [htarget] at hmul
  have hterm :
      (fun m : ℕ ↦
        (A * (1 - Real.cosh (resettingInvLength D r * x) / M)) * (((m + 1 : ℕ) : ℝ) * q ^ m)) =
        fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * resettingJoint Pr D r L s (m + 1) x := by
    ext m; rw [resettingJoint_succ, resettingPrefactor_apply]; ring
  rw [hterm] at hmul
  have h1 := (hasSum_nat_add_iff
    (f := fun n : ℕ ↦ (n : ℝ) * resettingJoint Pr D r L s n x) 1).mp hmul
  simpa [Finset.sum_range_one, Nat.cast_zero, zero_mul] using h1

/-- Closed-form `tsum` for the unnormalized first moment `\sum_{n=0}^\infty n \pi^\sigma_n(x)`
(`main.tex:698`). -/
theorem tsum_coe_mul_resettingJoint {Pr : Measure ℝ} [IsProbabilityMeasure Pr] {D r L : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hL : 0 < L) (s : SplitSide)
    (hPr : ∀ᵐ x' ∂Pr, x' ∈ Ioo (-L / 2) (L / 2)) (x : ℝ) :
    ∑' n : ℕ, (n : ℝ) * resettingJoint Pr D r L s n x =
      resettingJointAtLeastOnce Pr D r L s x *
        (Real.cosh (resettingInvLength D r * L / 2) /
          ∫ x', Real.cosh (resettingInvLength D r * x') ∂Pr) :=
  (hasSum_coe_mul_resettingJoint hD hr hL s hPr x).tsum_eq

end GeometricSumAndProperties

end Papers.arxiv_2508_07386

end
