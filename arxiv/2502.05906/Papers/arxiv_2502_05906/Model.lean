module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio D'Andrea, Marco Scarsini,
   "Strategic Queues with Priority Classes", arXiv:2502.05906 (v2),
   https://arxiv.org/abs/2502.05906. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.UnitInterval
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.PointProcess.Poisson.Superposition.Basic

/-!
# Strategic Queues with Priority Classes: Naor Baseline, Exponential Races, and Uniformization

This module formalizes Section 2 of Maurizio D'Andrea and Marco Scarsini, "Strategic Queues
with Priority Classes" (arXiv:2502.05906v2), under standard Lean axioms.

1. **Universal Naor welfare-margin function `gamma` and threshold inverse `gammaThreshold`**:
   finite-sum representation at natural numbers, strict monotonicity on `[0, ∞)`, divergence
   to `+∞`, unique inversion on `[0, ∞)`, and monotonicity in `ρ` at natural numbers.
2. **Homogeneous Naor $M/M/1/K$ model**: equilibrium threshold `naorEquilibriumThreshold`,
   explicit Markov kernel `naorQueueKernel` on `Fin (K + 1)`, reversibility and unique
   stationarity of `naorStationaryPMF`, exact marginal social welfare formula, global optimality
   of `naorSocialOptThreshold`, and `K^* ≤ n^e`.
3. **Continuous-time exponential/Poisson primitives and uniformization bridge**: finite-sum
   exponential sojourn expectation, minimum and winning probabilities of two independent
   exponential clocks, superposition of independent Poisson random measures on `ℝ≥0`, the
   priority-ahead random walk kernel `priorityAheadKernel`, and the exact identity relating
   continuous uniformized hitting-time expectations to discrete `Kernel.meanSetHittingTime`.

## Main declarations

* `Papers.«arxiv-2502.05906».gamma`, `Papers.«arxiv-2502.05906».gammaThreshold`
* `Papers.«arxiv-2502.05906».naorEquilibriumThreshold`,
  `Papers.«arxiv-2502.05906».naorJoinPayoff`, `Papers.«arxiv-2502.05906».naorQueueKernel`,
  `Papers.«arxiv-2502.05906».naorStationaryPMF`,
  `Papers.«arxiv-2502.05906».naorSocialWelfare`,
  `Papers.«arxiv-2502.05906».naorSocialOptThreshold`
* `Papers.«arxiv-2502.05906».sojournExpSum_integral`,
  `Papers.«arxiv-2502.05906».raceExp_ae_ne`,
  `Papers.«arxiv-2502.05906».raceExp_prob_eq_zero`,
  `Papers.«arxiv-2502.05906».raceExp_min_hasLaw`,
  `Papers.«arxiv-2502.05906».raceExp_min_integral`,
  `Papers.«arxiv-2502.05906».raceExp_prob_lt`,
  `Papers.«arxiv-2502.05906».raceExp_prob_gt`,
  `Papers.«arxiv-2502.05906».raceExp_min_and_winProb`,
  `Papers.«arxiv-2502.05906».poisson_superposition_rate`,
  `Papers.«arxiv-2502.05906».poisson_superposition_rate_nnreal`,
  `Papers.«arxiv-2502.05906».priorityStepProb`,
  `Papers.«arxiv-2502.05906».priorityAheadKernel`,
  `Papers.«arxiv-2502.05906».continuousHittingTime`,
  `Papers.«arxiv-2502.05906».lintegral_continuousHittingTime_eq_meanSetHittingTime_div`

## Source correspondence

All references are to `arXiv20250314.tex` (`arXiv:2502.05906v2`, Section 2,
`\label{se:model}`): `\label{eq:expect-time}`, `\label{eq:Naor-threshold}`,
`\label{eq:expect-time-equil}`, `\label{eq:NaorOptEquation}` (Section 2.1);
`\label{eq:random-time}`, `\label{eq:expect-interarrival}`, `\label{eq:random-walk}`
(Sections 2.2–2.3).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2502_05906

/-! ### 1. Universal Naor Welfare-Margin Function `gamma` -/

section NaorGamma

/-- Universal Naor welfare-margin function $\gamma(\rho, x)$, equal to
$\frac{x(1 - \rho) - \rho(1 - \rho^x)}{(1 - \rho)^2}$ for $\rho \neq 1$ and $\frac{x(x + 1)}{2}$
for $\rho = 1$. -/
noncomputable def gamma (ρ x : ℝ) : ℝ :=
  if ρ = 1 then x * (x + 1) / 2
  else (x * (1 - ρ) - ρ * (1 - ρ ^ x)) / (1 - ρ) ^ 2

/-- Definitional expansion of `gamma`. -/
theorem gamma_def (ρ x : ℝ) :
    gamma ρ x =
      if ρ = 1 then x * (x + 1) / 2
      else (x * (1 - ρ) - ρ * (1 - ρ ^ x)) / (1 - ρ) ^ 2 :=
  (rfl)

/-- Evaluation of `gamma` at $\rho = 1$. -/
@[simp]
theorem gamma_one_eq (x : ℝ) : gamma 1 x = x * (x + 1) / 2 := by
  simp [gamma_def]

/-- Evaluation of `gamma` for $\rho \neq 1$. -/
theorem gamma_eq_of_ne_one {ρ : ℝ} (hρ : ρ ≠ 1) (x : ℝ) :
    gamma ρ x = (x * (1 - ρ) - ρ * (1 - ρ ^ x)) / (1 - ρ) ^ 2 := by
  rw [gamma_def, ite_eq_right hρ]

/-- Evaluation of `gamma` at $\rho = 0$. -/
@[simp]
theorem gamma_zero_left (x : ℝ) : gamma 0 x = x := by
  rw [gamma_eq_of_ne_one zero_ne_one]
  ring

/-- `gamma ρ 0 = 0` for every $\rho \in \mathbb{R}$. -/
@[simp]
theorem gamma_zero (ρ : ℝ) : gamma ρ 0 = 0 := by
  by_cases hρ : ρ = 1
  · subst hρ; simp
  · rw [gamma_eq_of_ne_one hρ, Real.rpow_zero]; ring

/-- `gamma ρ 1 = 1` for every $\rho \in \mathbb{R}$. -/
@[simp]
theorem gamma_one (ρ : ℝ) : gamma ρ 1 = 1 := by
  by_cases hρ : ρ = 1
  · subst hρ; norm_num
  · rw [gamma_eq_of_ne_one hρ, Real.rpow_one]
    have hsub : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
    field_simp [hsub]

/-- Finite-sum representation of `gamma ρ n` at natural numbers:
$\gamma(\rho, n) = \sum_{j = 0}^{n - 1} (n - j)\rho^j$. -/
theorem gamma_natCast_eq_sum (ρ : ℝ) (n : ℕ) :
    gamma ρ n = ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * ρ ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit :
        ∑ j ∈ Finset.range (n + 1), ((n + 1 - j : ℕ) : ℝ) * ρ ^ j =
          (∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) * ρ ^ j) +
            ∑ j ∈ Finset.range (n + 1), ρ ^ j := by
      rw [Finset.sum_range_succ (f := fun j ↦ ((n + 1 - j : ℕ) : ℝ) * ρ ^ j),
        Finset.sum_range_succ (f := fun j ↦ ρ ^ j), Nat.add_sub_cancel_left, Nat.cast_one,
        one_mul]
      have hcongr :
          ∑ j ∈ Finset.range n, ((n + 1 - j : ℕ) : ℝ) * ρ ^ j =
            ∑ j ∈ Finset.range n, (((n - j : ℕ) : ℝ) * ρ ^ j + ρ ^ j) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjn : j < n := Finset.mem_range.mp hj
        rw [show n + 1 - j = n - j + 1 by omega, Nat.cast_add, Nat.cast_one]
        ring
      rw [hcongr, Finset.sum_add_distrib]
      ring
    rw [hsplit, ← ih]
    by_cases hρ : ρ = 1
    · subst hρ
      simp only [gamma_one_eq, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, Nat.cast_add, Nat.cast_one]
      ring
    · have hsub : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
      have hsub' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ
      rw [geom_sum_eq hρ (n + 1), gamma_eq_of_ne_one hρ, gamma_eq_of_ne_one hρ,
        Real.rpow_natCast, Real.rpow_natCast]
      field_simp [hsub, hsub']
      push_cast
      ring

/-- Lower bound `n ≤ gamma ρ n` for $\rho \ge 0$ and $n \in \mathbb{N}$. -/
theorem natCast_le_gamma_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (n : ℕ) : (n : ℝ) ≤ gamma ρ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [gamma_natCast_eq_sum]
    have hle := Finset.single_le_sum (f := fun j ↦ (((n + 1 - j : ℕ) : ℝ) * ρ ^ j))
      (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ j))
      (Finset.mem_range.mpr (Nat.zero_lt_succ n))
    simpa only [Nat.sub_zero, pow_zero, mul_one] using hle

/-- Elementary logarithmic inequality `0 ≤ 1 - x * (1 - log x)` for `0 < x`. -/
theorem one_sub_mul_one_sub_log_nonneg (x : ℝ) (hx : 0 < x) :
    0 ≤ 1 - x * (1 - Real.log x) := by
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hx.le
  rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne'] at hmul
  linarith

/-- Strict logarithmic inequality `0 < 1 - ρ + ρ * log ρ` for `0 < ρ` and `ρ ≠ 1`. -/
theorem one_sub_add_mul_log_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) :
    0 < 1 - ρ + ρ * Real.log ρ := by
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr hρ) (inv_ne_one.mpr hρ1)
  rw [Real.log_inv] at hlog
  have hmul := mul_lt_mul_of_pos_left hlog hρ
  rw [mul_sub, mul_one, mul_inv_cancel₀ hρ.ne'] at hmul
  linarith

private lemma hasDerivAt_gamma_one (x : ℝ) : HasDerivAt (gamma 1) (x + 1 / 2) x := by
  have hfun : gamma 1 = fun t : ℝ ↦ t * (t + 1) / 2 := funext gamma_one_eq
  rw [hfun]
  exact (((hasDerivAt_id x).fun_mul ((hasDerivAt_id x).add_const 1)).div_const 2).congr_deriv
    (by dsimp only [id_eq]; ring)

private lemma hasDerivAt_gamma_ne_one {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) (x : ℝ) :
    HasDerivAt (gamma ρ) (((1 - ρ) + ρ * (Real.log ρ * ρ ^ x)) / (1 - ρ) ^ 2) x := by
  have hfun : gamma ρ = fun t : ℝ ↦ (t * (1 - ρ) - ρ * (1 - ρ ^ t)) / (1 - ρ) ^ 2 :=
    funext (gamma_eq_of_ne_one hρ1)
  rw [hfun]
  have hrpow : HasDerivAt (fun t : ℝ ↦ ρ ^ t) (Real.log ρ * 1 * ρ ^ x) x :=
    (hasDerivAt_id x).const_rpow hρ
  have hnum : HasDerivAt (fun t : ℝ ↦ t * (1 - ρ) - ρ * (1 - ρ ^ t))
      (1 * (1 - ρ) - ρ * (0 - Real.log ρ * 1 * ρ ^ x)) x :=
    ((hasDerivAt_id x).mul_const (1 - ρ)).sub (((hasDerivAt_const x 1).sub hrpow).const_mul ρ)
  convert hnum.div_const ((1 - ρ) ^ 2) using 1
  ring

private lemma gamma_deriv_lower_bound {ρ x : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) (hx : 0 ≤ x) :
    (1 - ρ + ρ * Real.log ρ) / (1 - ρ) ^ 2 ≤
      ((1 - ρ) + ρ * (Real.log ρ * ρ ^ x)) / (1 - ρ) ^ 2 := by
  have hden : 0 < (1 - ρ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hρ1))
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hmul : ρ * Real.log ρ ≤ ρ * (Real.log ρ * ρ ^ x) := by
    refine mul_le_mul_of_nonneg_left ?_ hρ.le
    rcases lt_or_gt_of_ne hρ1 with hlt | hgt
    · have := Real.log_neg hρ hlt
      have := Real.rpow_le_one hρ.le hlt.le hx
      nlinarith
    · have := Real.log_pos hgt
      have := Real.one_le_rpow hgt.le hx
      nlinarith
  linarith

/-- Continuity of `gamma ρ` on `ℝ` for every `ρ ≥ 0`. -/
theorem continuous_gamma {ρ : ℝ} (hρ : 0 ≤ ρ) : Continuous (gamma ρ) := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [show gamma 0 = id from funext gamma_zero_left]
    exact continuous_id
  · by_cases hρ1 : ρ = 1
    · subst hρ1
      exact continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_gamma_one x).continuousAt
    · exact continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_gamma_ne_one hρ_pos hρ1 x).continuousAt

/-- Continuity of `gamma ρ` on `[0, ∞)` for `ρ > 0`. -/
theorem continuousOn_gamma {ρ : ℝ} (hρ : 0 < ρ) : ContinuousOn (gamma ρ) (Set.Ici 0) :=
  (continuous_gamma hρ.le).continuousOn

/-- `gamma ρ` is strictly increasing on `[0, ∞)` for every `ρ > 0`. -/
theorem strictMonoOn_gamma {ρ : ℝ} (hρ : 0 < ρ) : StrictMonoOn (gamma ρ) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_gamma hρ) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  by_cases hρ1 : ρ = 1
  · subst hρ1
    rw [(hasDerivAt_gamma_one x).deriv]
    linarith [hx.out]
  · rw [(hasDerivAt_gamma_ne_one hρ hρ1 x).deriv]
    have hc : 0 < (1 - ρ + ρ * Real.log ρ) / (1 - ρ) ^ 2 :=
      div_pos (one_sub_add_mul_log_pos hρ hρ1)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hρ1)))
    exact lt_of_lt_of_le hc (gamma_deriv_lower_bound hρ hρ1 hx.out.le)

/-- `gamma ρ x ≥ 0` for all `ρ ≥ 0` and `x ≥ 0`. -/
theorem gamma_nonneg {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x) : 0 ≤ gamma ρ x := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simpa [gamma_zero_left] using hx
  · rw [← gamma_zero ρ]
    exact (strictMonoOn_gamma hρ_pos).monotoneOn (Set.mem_Ici.mpr le_rfl) hx hx

/-- `gamma ρ x → +∞` as `x → +∞` for every `ρ > 0`. -/
theorem tendsto_gamma_atTop {ρ : ℝ} (hρ : 0 < ρ) : Tendsto (gamma ρ) atTop atTop := by
  by_cases hρ1 : ρ = 1
  · subst hρ1
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx ↦ ?_)
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    rw [gamma_one_eq]
    dsimp only [id_eq]
    nlinarith
  · set c : ℝ := (1 - ρ + ρ * Real.log ρ) / (1 - ρ) ^ 2
    have hc : 0 < c :=
      div_pos (one_sub_add_mul_log_pos hρ hρ1)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hρ1)))
    have hdiff : DifferentiableOn ℝ (gamma ρ) (interior (Set.Ici (0 : ℝ))) := fun x _ ↦
      (hasDerivAt_gamma_ne_one hρ hρ1 x).differentiableAt.differentiableWithinAt
    have hderiv : ∀ x ∈ interior (Set.Ici (0 : ℝ)), c ≤ deriv (gamma ρ) x := fun x hx ↦ by
      rw [interior_Ici] at hx
      rw [(hasDerivAt_gamma_ne_one hρ hρ1 x).deriv]
      exact gamma_deriv_lower_bound hρ hρ1 hx.out.le
    have hlin : ∀ x : ℝ, 0 ≤ x → c * x ≤ gamma ρ x := fun x hx ↦ by
      have hmv := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
        (continuousOn_gamma hρ) hdiff hderiv 0 (Set.mem_Ici.mpr le_rfl) x hx hx
      simpa [gamma_zero] using hmv
    exact tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono hlin)
      (tendsto_id.const_mul_atTop hc)

/-- Existence and uniqueness of `x ≥ 0` solving `gamma ρ x = y` for `ρ > 0` and `y ≥ 0`. -/
theorem existsUnique_gamma_eq {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 ≤ y) :
    ∃! x : ℝ, 0 ≤ x ∧ gamma ρ x = y := by
  have hev : ∀ᶠ b in atTop, y ≤ gamma ρ b := tendsto_atTop.mp (tendsto_gamma_atTop hρ) y
  obtain ⟨b, hb0, hyb⟩ := (eventually_ge_atTop (0 : ℝ) |>.and hev).exists
  have hiv := intermediate_value_Icc hb0 ((continuousOn_gamma hρ).mono Set.Icc_subset_Ici_self)
  obtain ⟨x, hx_mem, hxy⟩ := hiv ⟨by simpa using hy, hyb⟩
  refine ⟨x, ⟨hx_mem.1, hxy⟩, fun z ⟨hz0, hzy⟩ ↦ ?_⟩
  exact (strictMonoOn_gamma hρ).injOn hz0 hx_mem.1 (hzy.trans hxy.symm)

/-- Unique nonnegative solution `x ≥ 0` of `gamma ρ x = y` for `ρ > 0` and `y ≥ 0`, defaulting
to `0` outside that domain. -/
noncomputable def gammaThreshold (ρ y : ℝ) : ℝ :=
  if h : 0 < ρ ∧ 0 ≤ y then Classical.choose (existsUnique_gamma_eq h.1 h.2).exists else 0

/-- Definitional unfolding of `gammaThreshold`. -/
theorem gammaThreshold_def (ρ y : ℝ) :
    gammaThreshold ρ y =
      if h : 0 < ρ ∧ 0 ≤ y then Classical.choose (existsUnique_gamma_eq h.1 h.2).exists else 0 :=
  (rfl)

/-- `gammaThreshold ρ y ≥ 0` unconditionally. -/
theorem gammaThreshold_nonneg (ρ y : ℝ) : 0 ≤ gammaThreshold ρ y := by
  rw [gammaThreshold_def]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_gamma_eq h.1 h.2).exists).1
  · exact le_rfl

/-- `gamma ρ (gammaThreshold ρ y) = y` whenever `ρ > 0` and `y ≥ 0`. -/
theorem gamma_gammaThreshold {ρ y : ℝ} (hρ : 0 < ρ) (hy : 0 ≤ y) :
    gamma ρ (gammaThreshold ρ y) = y := by
  have h : 0 < ρ ∧ 0 ≤ y := ⟨hρ, hy⟩
  rw [gammaThreshold_def, dite_eq_left h]
  exact (Classical.choose_spec (existsUnique_gamma_eq h.1 h.2).exists).2

/-- Uniqueness characterization of `gammaThreshold`: any `x ≥ 0` with `gamma ρ x = y` equals
`gammaThreshold ρ y`. -/
theorem gammaThreshold_unique {ρ x y : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (hxy : gamma ρ x = y) :
    gammaThreshold ρ y = x := by
  have hy : 0 ≤ y := hxy ▸ gamma_nonneg hρ.le hx
  exact (existsUnique_gamma_eq hρ hy).unique
    ⟨gammaThreshold_nonneg ρ y, gamma_gammaThreshold hρ hy⟩ ⟨hx, hxy⟩

/-- `gammaThreshold ρ 0 = 0` for every `ρ ∈ ℝ`. -/
@[simp]
theorem gammaThreshold_zero (ρ : ℝ) : gammaThreshold ρ 0 = 0 := by
  by_cases hρ : 0 < ρ
  · exact gammaThreshold_unique hρ le_rfl (gamma_zero ρ)
  · have h : ¬ (0 < ρ ∧ (0 : ℝ) ≤ 0) := fun h' ↦ hρ h'.1
    rw [gammaThreshold_def, dite_eq_right h]

/-- `gammaThreshold ρ 1 = 1` for every `ρ > 0`. -/
@[simp]
theorem gammaThreshold_one {ρ : ℝ} (hρ : 0 < ρ) : gammaThreshold ρ 1 = 1 :=
  gammaThreshold_unique hρ zero_le_one (gamma_one ρ)

/-- `1 ≤ gammaThreshold ρ y` whenever `ρ > 0` and `1 ≤ y`. -/
theorem one_le_gammaThreshold_of_one_le {ρ y : ℝ} (hρ : 0 < ρ) (hy : 1 ≤ y) :
    1 ≤ gammaThreshold ρ y := by
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  by_contra! hlt
  have hlt' := (strictMonoOn_gamma hρ) (gammaThreshold_nonneg ρ y) zero_le_one hlt
  rw [gamma_gammaThreshold hρ hy0, gamma_one] at hlt'
  linarith

/-- `y ↦ gammaThreshold ρ y` is strictly increasing on `[0, ∞)` for `ρ > 0`. -/
theorem gammaThreshold_strictMono_right {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (gammaThreshold ρ) (Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra! hle
  have hmono := (strictMonoOn_gamma hρ).monotoneOn
    (gammaThreshold_nonneg ρ y₂) (gammaThreshold_nonneg ρ y₁) hle
  rw [gamma_gammaThreshold hρ hy₁, gamma_gammaThreshold hρ hy₂] at hmono
  linarith

/-- Equivalence `gammaThreshold ρ y ≤ x ↔ y ≤ gamma ρ x` for `ρ > 0`, `y ≥ 0`, `x ≥ 0`. -/
theorem gammaThreshold_le_iff {ρ x y : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gammaThreshold ρ y ≤ x ↔ y ≤ gamma ρ x := by
  conv_rhs => rw [← gamma_gammaThreshold hρ hy]
  exact ((strictMonoOn_gamma hρ).le_iff_le (gammaThreshold_nonneg ρ y) hx).symm

/-- Equivalence `x < gammaThreshold ρ y ↔ gamma ρ x < y` for `ρ > 0`, `y ≥ 0`, `x ≥ 0`. -/
theorem lt_gammaThreshold_iff {ρ x y : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x < gammaThreshold ρ y ↔ gamma ρ x < y := by
  conv_rhs => rw [← gamma_gammaThreshold hρ hy]
  exact ((strictMonoOn_gamma hρ).lt_iff_lt hx (gammaThreshold_nonneg ρ y)).symm

/-- Monotonicity of `gamma ρ n` in `ρ ≥ 0` at every natural number `n`. -/
theorem gamma_le_gamma_of_le_nat {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (n : ℕ) :
    gamma ρ₁ n ≤ gamma ρ₂ n := by
  rw [gamma_natCast_eq_sum, gamma_natCast_eq_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁ hρ₁₂ j) (Nat.cast_nonneg _)

end NaorGamma

/-! ### 2. Naor Homogeneous M/M/1/K Queue Model -/

section NaorModel

/-- Individual equilibrium joining threshold `⌊R * μ / C⌋` in Naor's observable $M/M/1$ queue. -/
noncomputable def naorEquilibriumThreshold (R μ C : ℝ) : ℕ :=
  Nat.floor (R * μ / C)

/-- Definitional expansion of `naorEquilibriumThreshold`. -/
theorem naorEquilibriumThreshold_def (R μ C : ℝ) :
    naorEquilibriumThreshold R μ C = Nat.floor (R * μ / C) :=
  (rfl)

/-- Expected payoff `R - (n + 1) * (C / μ)` of a customer joining a queue with `n` customers
ahead in Naor's homogeneous $M/M/1$ model. -/
noncomputable def naorJoinPayoff (R C μ : ℝ) (n : ℕ) : ℝ :=
  R - (n + 1 : ℝ) * (C / μ)

/-- Definitional expansion of `naorJoinPayoff`. -/
theorem naorJoinPayoff_def (R C μ : ℝ) (n : ℕ) :
    naorJoinPayoff R C μ n = R - (n + 1 : ℝ) * (C / μ) :=
  (rfl)

/-- A customer observing `n` customers ahead obtains nonnegative expected payoff if and only if
`n < naorEquilibriumThreshold R μ C`. -/
theorem naorJoinPayoff_nonneg_iff {R C μ : ℝ} (hμ : 0 < μ) (hC : 0 < C) (n : ℕ) :
    0 ≤ naorJoinPayoff R C μ n ↔ n < naorEquilibriumThreshold R μ C := by
  rw [naorJoinPayoff_def, naorEquilibriumThreshold_def]
  have hcm : 0 < C / μ := div_pos hC hμ
  constructor
  · intro h
    have hle : ((n + 1 : ℕ) : ℝ) ≤ R * μ / C := by
      rw [Nat.cast_add, Nat.cast_one]
      have h1 : (n + 1 : ℝ) * (C / μ) ≤ R := sub_nonneg.mp h
      calc
        n + 1 = (n + 1 : ℝ) * (C / μ) / (C / μ) := by field_simp [hcm.ne']
        _ ≤ R / (C / μ) := div_le_div_of_nonneg_right h1 hcm.le
        _ = R * μ / C := by field_simp [hμ.ne', hC.ne']
    exact Nat.lt_of_succ_le (Nat.le_floor hle)
  · intro hlt
    by_cases h0 : 0 ≤ R * μ / C
    · have hle : ((n + 1 : ℕ) : ℝ) ≤ R * μ / C := (Nat.le_floor_iff h0).mp (Nat.succ_le_of_lt hlt)
      have h1 : ((n + 1 : ℕ) : ℝ) * (C / μ) ≤ (R * μ / C) * (C / μ) :=
        mul_le_mul_of_nonneg_right hle hcm.le
      have hr : (R * μ / C) * (C / μ) = R := by field_simp [hμ.ne', hC.ne']
      rw [Nat.cast_add, Nat.cast_one, hr] at h1
      exact sub_nonneg.mpr h1
    · rw [Nat.floor_of_nonpos (le_of_not_ge h0)] at hlt
      exact absurd hlt (Nat.not_lt_zero n)

/-- Threshold characterization of `n^e = naorEquilibriumThreshold R μ C`: nonnegativity at `n^e`
and strict negativity at `n^e + 1`. -/
theorem naorEquilibriumThreshold_spec {R C μ : ℝ} (hR : 0 ≤ R) (hC : 0 < C) (hμ : 0 < μ) :
    0 ≤ R - (naorEquilibriumThreshold R μ C : ℝ) * (C / μ) ∧
      R - ((naorEquilibriumThreshold R μ C : ℝ) + 1) * (C / μ) < 0 := by
  rw [naorEquilibriumThreshold_def]
  have hnonneg : 0 ≤ R * μ / C := div_nonneg (mul_nonneg hR hμ.le) hC.le
  have hcm : 0 < C / μ := div_pos hC hμ
  have hm1 := mul_le_mul_of_nonneg_right (Nat.floor_le hnonneg) hcm.le
  have hm2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (R * μ / C)) hcm
  have hr : (R * μ / C) * (C / μ) = R := by field_simp [hμ.ne', hC.ne']
  rw [hr] at hm1 hm2
  exact ⟨sub_nonneg.mpr hm1, sub_neg.mpr hm2⟩

/-- When `C ≤ R * μ`, at least one customer joins (`1 ≤ naorEquilibriumThreshold R μ C`). -/
theorem one_le_naorEquilibriumThreshold {R C μ : ℝ} (hC : 0 < C) (hRC : C ≤ R * μ) :
    1 ≤ naorEquilibriumThreshold R μ C := by
  rw [naorEquilibriumThreshold_def]
  exact Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hC).mpr hRC)

/-- Two-point probability mass function assigning mass `p` to `a` and `1 - p` to `b`
(summing to `1` when `a = b`). -/
noncomputable def twoPointPMF {α : Type*} (p : unitInterval) (a b : α) : PMF α :=
  (PMF.ofFintype (fun c : Bool ↦ if c then ENNReal.ofReal p.1 else ENNReal.ofReal (1 - p.1))
    (by
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2), add_sub_cancel]
      exact ENNReal.ofReal_one)).map (fun c ↦ if c then a else b)

/-- Pointwise evaluation of `twoPointPMF`. -/
theorem twoPointPMF_apply {α : Type*} [DecidableEq α] (p : unitInterval) (a b x : α) :
    twoPointPMF p a b x =
      (if x = a then ENNReal.ofReal p.1 else 0) +
        (if x = b then ENNReal.ofReal (1 - p.1) else 0) := by
  classical
  simp only [twoPointPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool, PMF.ofFintype_apply,
    ↓reduceIte, Bool.false_eq_true]

/-- Uniformized arrival probability `λ / (λ + μ)` in `[0, 1]`, defaulting to `0` outside
`0 ≤ λ ∧ 0 ≤ μ ∧ 0 < λ + μ`. -/
noncomputable def naorStepProb (lam mu : ℝ) : unitInterval :=
  if h : 0 ≤ lam ∧ 0 ≤ mu ∧ 0 < lam + mu then
    ⟨lam / (lam + mu), div_nonneg h.1 h.2.2.le,
      div_le_one_of_le₀ (by linarith [h.2.1]) h.2.2.le⟩
  else 0

/-- Definitional expansion of `naorStepProb`. -/
theorem naorStepProb_def (lam mu : ℝ) :
    naorStepProb lam mu =
      if h : 0 ≤ lam ∧ 0 ≤ mu ∧ 0 < lam + mu then
        ⟨lam / (lam + mu), div_nonneg h.1 h.2.2.le,
          div_le_one_of_le₀ (by linarith [h.2.1]) h.2.2.le⟩
      else 0 :=
  (rfl)

/-- Evaluation of `naorStepProb` for `0 < λ` and `0 < μ`. -/
theorem naorStepProb_coe {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (naorStepProb lam mu : ℝ) = lam / (lam + mu) := by
  have h : 0 ≤ lam ∧ 0 ≤ mu ∧ 0 < lam + mu := ⟨hlam.le, hmu.le, add_pos hlam hmu⟩
  rw [naorStepProb_def, dite_eq_left h]

/-- Complementary probability `1 - naorStepProb lam mu = μ / (λ + μ)` for `0 < λ` and `0 < μ`. -/
theorem one_sub_naorStepProb_coe {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    1 - (naorStepProb lam mu : ℝ) = mu / (lam + mu) := by
  rw [naorStepProb_coe hlam hmu]
  field_simp [(add_pos hlam hmu).ne']
  ring

/-- Upper neighbor of `j` in `Fin (K + 1)` (clamped at `K`). -/
def naorUp (K : ℕ) (j : Fin (K + 1)) : Fin (K + 1) :=
  if h : j.1 < K then ⟨j.1 + 1, Nat.succ_lt_succ h⟩ else j

/-- Lower neighbor of `j` in `Fin (K + 1)` (clamped at `0`). -/
def naorDown (K : ℕ) (j : Fin (K + 1)) : Fin (K + 1) :=
  if _ : 0 < j.1 then ⟨j.1 - 1, by omega⟩ else j

/-- Row transition PMF of the uniformized $M/M/1/K$ birth-and-death chain on `Fin (K + 1)`. -/
noncomputable def naorQueueRowPMF (lam mu : ℝ) (K : ℕ) (j : Fin (K + 1)) : PMF (Fin (K + 1)) :=
  twoPointPMF (naorStepProb lam mu) (naorUp K j) (naorDown K j)

/-- Entrywise evaluation of `naorQueueRowPMF`. -/
theorem naorQueueRowPMF_apply (lam mu : ℝ) (K : ℕ) (i j : Fin (K + 1)) :
    naorQueueRowPMF lam mu K i j =
      (if j = naorUp K i then ENNReal.ofReal (naorStepProb lam mu : ℝ) else 0) +
        (if j = naorDown K i then ENNReal.ofReal (1 - (naorStepProb lam mu : ℝ)) else 0) :=
  twoPointPMF_apply _ _ _ _

/-- Uniformized discrete-time Markov kernel of the $M/M/1/K$ queue on `Fin (K + 1)`. -/
noncomputable def naorQueueKernel (lam mu : ℝ) (K : ℕ) : Kernel (Fin (K + 1)) (Fin (K + 1)) :=
  Kernel.ofPMF (naorQueueRowPMF lam mu K)

/-- Definitional expansion of `naorQueueKernel`. -/
theorem naorQueueKernel_def (lam mu : ℝ) (K : ℕ) :
    naorQueueKernel lam mu K = Kernel.ofPMF (naorQueueRowPMF lam mu K) :=
  (rfl)

instance (lam mu : ℝ) (K : ℕ) : IsMarkovKernel (naorQueueKernel lam mu K) := by
  rw [naorQueueKernel_def]
  infer_instance

/-- Transition singleton probability of `naorQueueKernel`. -/
theorem naorQueueKernel_apply_singleton (lam mu : ℝ) (K : ℕ) (i j : Fin (K + 1)) :
    naorQueueKernel lam mu K i {j} = naorQueueRowPMF lam mu K i j := by
  rw [naorQueueKernel_def]
  exact Kernel.ofPMF_apply_singleton (naorQueueRowPMF lam mu K) i j

/-- Explicit up-transition probability `(i, i + 1)` of `naorQueueKernel` when `i.1 < K`. -/
theorem naorQueueKernel_apply_up {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {K : ℕ}
    {i j : Fin (K + 1)} (hij : j.1 = i.1 + 1) :
    naorQueueKernel lam mu K i {j} = ENNReal.ofReal (lam / (lam + mu)) := by
  have hik : i.1 < K := by omega
  have hup : j = naorUp K i := Fin.ext (by simp [naorUp, hik, hij])
  have hdown : j ≠ naorDown K i := fun h ↦ by
    have hv := congrArg Fin.val h
    by_cases hi0 : 0 < i.1 <;> simp [naorDown, hi0] at hv <;> omega
  rw [naorQueueKernel_apply_singleton, naorQueueRowPMF_apply, ite_eq_left hup,
    ite_eq_right hdown, add_zero, naorStepProb_coe hlam hmu]

/-- Explicit down-transition probability `(i, i - 1)` of `naorQueueKernel` when `0 < i.1`. -/
theorem naorQueueKernel_apply_down {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {K : ℕ}
    {i j : Fin (K + 1)} (hji : i.1 = j.1 + 1) :
    naorQueueKernel lam mu K i {j} = ENNReal.ofReal (mu / (lam + mu)) := by
  have hi0 : 0 < i.1 := by omega
  have hdown : j = naorDown K i := Fin.ext (by simp [naorDown, hi0]; omega)
  have hup : j ≠ naorUp K i := fun h ↦ by
    have hv := congrArg Fin.val h
    by_cases hik : i.1 < K <;> simp [naorUp, hik] at hv <;> omega
  rw [naorQueueKernel_apply_singleton, naorQueueRowPMF_apply, ite_eq_right hup,
    ite_eq_left hdown, zero_add, one_sub_naorStepProb_coe hlam hmu]

/-- Non-adjacent distinct states have zero transition probability in `naorQueueKernel`. -/
theorem naorQueueKernel_apply_zero_of_ne (lam mu : ℝ) {K : ℕ} {i j : Fin (K + 1)}
    (hij : i ≠ j) (h1 : j.1 ≠ i.1 + 1) (h2 : i.1 ≠ j.1 + 1) :
    naorQueueKernel lam mu K i {j} = 0 := by
  have hup : j ≠ naorUp K i := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [naorUp] at hv
    by_cases hik : i.1 < K
    · rw [dite_eq_left hik] at hv; exact h1 hv
    · rw [dite_eq_right hik] at hv; exact hij (Fin.ext hv.symm)
  have hdown : j ≠ naorDown K i := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [naorDown] at hv
    by_cases hi0 : 0 < i.1
    · rw [dite_eq_left hi0] at hv; dsimp only at hv; exact h2 (by omega)
    · rw [dite_eq_right hi0] at hv; exact hij (Fin.ext hv.symm)
  rw [naorQueueKernel_apply_singleton, naorQueueRowPMF_apply, ite_eq_right hup,
    ite_eq_right hdown, add_zero]

private lemma geomSum_fin_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) :
    0 < ∑ i : Fin (K + 1), ρ ^ i.1 := by
  have hle : (1 : ℝ) ≤ ∑ i : Fin (K + 1), ρ ^ i.1 := by
    simpa only [Fin.val_zero, pow_zero] using
      Finset.single_le_sum (f := fun i : Fin (K + 1) ↦ ρ ^ i.1)
        (fun i _ ↦ pow_nonneg hρ i.1) (Finset.mem_univ (0 : Fin (K + 1)))
  linarith

/-- Stationary probability mass function of the $M/M/1/K$ queue:
$\pi_j = (\lambda / \mu)^j / \sum_{i = 0}^K (\lambda / \mu)^i$. -/
noncomputable def naorStationaryPMF (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (K : ℕ) :
    PMF (Fin (K + 1)) :=
  PMF.ofFintype
    (fun j : Fin (K + 1) ↦
      ENNReal.ofReal ((lam / mu) ^ j.1 / ∑ i : Fin (K + 1), (lam / mu) ^ i.1))
    (by
      have hZ : 0 < ∑ i : Fin (K + 1), (lam / mu) ^ i.1 :=
        geomSum_fin_pos (div_pos hlam hmu).le K
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
        div_nonneg (pow_nonneg (div_pos hlam hmu).le j.1) hZ.le),
        ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])

/-- Pointwise mass of `naorStationaryPMF`. -/
theorem naorStationaryPMF_apply (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (K : ℕ)
    (j : Fin (K + 1)) :
    naorStationaryPMF lam mu hlam hmu K j =
      ENNReal.ofReal ((lam / mu) ^ j.1 / ∑ i : Fin (K + 1), (lam / mu) ^ i.1) := by
  dsimp only [naorStationaryPMF]
  rw [PMF.ofFintype_apply]

private lemma naor_detailed_balance_step {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (K : ℕ)
    {i j : Fin (K + 1)} (hij : j.1 = i.1 + 1) :
    naorStationaryPMF lam mu hlam hmu K i * naorQueueRowPMF lam mu K i j =
      naorStationaryPMF lam mu hlam hmu K j * naorQueueRowPMF lam mu K j i := by
  have hZ : 0 < ∑ k : Fin (K + 1), (lam / mu) ^ k.1 := geomSum_fin_pos (div_pos hlam hmu).le K
  have h1 : naorQueueRowPMF lam mu K i j = ENNReal.ofReal (lam / (lam + mu)) := by
    simpa only [naorQueueKernel_apply_singleton] using naorQueueKernel_apply_up hlam hmu hij
  have h2 : naorQueueRowPMF lam mu K j i = ENNReal.ofReal (mu / (lam + mu)) := by
    simpa only [naorQueueKernel_apply_singleton] using naorQueueKernel_apply_down hlam hmu hij
  rw [h1, h2, naorStationaryPMF_apply, naorStationaryPMF_apply,
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (div_pos hlam hmu).le i.1) hZ.le),
    ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (div_pos hlam hmu).le j.1) hZ.le)]
  congr 1; rw [hij, pow_succ]
  field_simp [hmu.ne', (add_pos hlam hmu).ne', hZ.ne']

/-- Detailed balance (reversibility) of `naorQueueKernel` with respect to `naorStationaryPMF`. -/
theorem naorQueueKernel_isReversible (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (K : ℕ) :
    (naorQueueKernel lam mu K).IsReversible (naorStationaryPMF lam mu hlam hmu K).toMeasure := by
  rw [naorQueueKernel_def, Kernel.isReversible_ofPMF_toMeasure_iff]
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hup : j.1 = i.1 + 1
    · exact naor_detailed_balance_step hlam hmu K hup
    · by_cases hdown : i.1 = j.1 + 1
      · exact (naor_detailed_balance_step hlam hmu K hdown).symm
      · have h1 : naorQueueRowPMF lam mu K i j = 0 := by
          simpa only [naorQueueKernel_apply_singleton] using
            naorQueueKernel_apply_zero_of_ne lam mu hij hup hdown
        have h2 : naorQueueRowPMF lam mu K j i = 0 := by
          simpa only [naorQueueKernel_apply_singleton] using
            naorQueueKernel_apply_zero_of_ne lam mu (Ne.symm hij) hdown hup
        rw [h1, h2, mul_zero, mul_zero]

/-- Invariance of `naorStationaryPMF` under `naorQueueKernel`. -/
theorem naorQueueKernel_invariant (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (K : ℕ) :
    (naorQueueKernel lam mu K).Invariant (naorStationaryPMF lam mu hlam hmu K).toMeasure :=
  (naorQueueKernel_isReversible lam mu hlam hmu K).invariant

private lemma naorQueueKernel_apply_self_interior (lam mu : ℝ) {K : ℕ} {x : Fin (K + 1)}
    (hx0 : 0 < x.1) (hxK : x.1 < K) :
    naorQueueKernel lam mu K x {x} = 0 := by
  have hup : x ≠ naorUp K x := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [naorUp] at hv; rw [dite_eq_left hxK] at hv; dsimp only at hv; omega
  have hdown : x ≠ naorDown K x := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp only [naorDown] at hv; rw [dite_eq_left hx0] at hv; dsimp only at hv; omega
  rw [naorQueueKernel_apply_singleton, naorQueueRowPMF_apply, ite_eq_right hup,
    ite_eq_right hdown, add_zero]

private lemma naor_invariant_weight_rec {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (K : ℕ)
    {π : Measure (Fin (K + 1))} [IsProbabilityMeasure π]
    (hinv : (naorQueueKernel lam mu K).Invariant π) (k : ℕ) (hk : k < K + 1) :
    (π {⟨k, hk⟩}).toReal =
      (lam / mu) ^ k * (π {⟨0, Nat.zero_lt_succ K⟩}).toReal := by
  have hbal := Kernel.invariant_iff_singleton.mp hinv
  have hstep : ∀ y : Fin (K + 1),
      ∑ x : Fin (K + 1), (π {x}).toReal * (naorQueueKernel lam mu K x {y}).toReal =
        (π {y}).toReal := fun y ↦ by
    have hy := congrArg ENNReal.toReal (hbal y)
    rw [tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (measure_ne_top π {x})
      (measure_ne_top _ _))] at hy
    simpa only [ENNReal.toReal_mul] using hy
  have hp : 0 < lam / (lam + mu) := div_pos hlam (add_pos hlam hmu)
  have hq : 0 < mu / (lam + mu) := div_pos hmu (add_pos hlam hmu)
  have hpq : lam / (lam + mu) + mu / (lam + mu) = 1 := by field_simp [(add_pos hlam hmu).ne']
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hmK : m < K := Nat.lt_of_succ_lt_succ hk
      let jm : Fin (K + 1) := ⟨m, Nat.lt_succ_of_lt hmK⟩
      let jms : Fin (K + 1) := ⟨m + 1, hk⟩
      have hbal_m := hstep jm
      have hker_s : (naorQueueKernel lam mu K jms {jm}).toReal = mu / (lam + mu) := by
        rw [naorQueueKernel_apply_down hlam hmu (by simp [jms, jm]), ENNReal.toReal_ofReal hq.le]
      have hsum_split :
          ∑ x : Fin (K + 1), (π {x}).toReal * (naorQueueKernel lam mu K x {jm}).toReal =
            (if h0 : m = 0 then (π {jm}).toReal * (mu / (lam + mu))
            else (π {⟨m - 1, by omega⟩}).toReal * (lam / (lam + mu))) +
              (π {jms}).toReal * (mu / (lam + mu)) := by
        by_cases hm0 : m = 0
        · rw [dite_eq_left hm0]
          have hker_0 : (naorQueueKernel lam mu K jm {jm}).toReal = mu / (lam + mu) := by
            have hdown0 : jm = naorDown K jm := Fin.ext (by dsimp only [naorDown, jm]; simp [hm0])
            have hup0 : jm ≠ naorUp K jm := fun h ↦ by
              have hv := congrArg Fin.val h
              dsimp only [naorUp, jm] at hv; rw [dite_eq_left hmK] at hv; dsimp only at hv; omega
            rw [naorQueueKernel_apply_singleton, naorQueueRowPMF_apply, ite_eq_right hup0,
              ite_eq_left hdown0, zero_add, one_sub_naorStepProb_coe hlam hmu,
              ENNReal.toReal_ofReal hq.le]
          have hne : jm ≠ jms := fun h ↦ by
            have hv := congrArg Fin.val h; simp [jm, jms] at hv
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jms⟩)]
          have hrest :
              ∑ x ∈ (Finset.univ.erase jm).erase jms,
                (π {x}).toReal * (naorQueueKernel lam mu K x {jm}).toReal = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hxj : x ≠ jm := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              have hxjs : x ≠ jms := (Finset.mem_erase.mp hx).1
              have h1 : jm.1 ≠ x.1 + 1 := by simp [jm, hm0]
              have h2 : x.1 ≠ jm.1 + 1 := fun h ↦ hxjs (Fin.ext (by simpa [jms, jm] using h))
              rw [naorQueueKernel_apply_zero_of_ne lam mu hxj h1 h2, ENNReal.toReal_zero, mul_zero]
          rw [hrest, add_zero, hker_0, hker_s]
        · rw [dite_eq_right hm0]
          let jpred : Fin (K + 1) := ⟨m - 1, by omega⟩
          have hne_ps : jpred ≠ jms := fun h ↦ by
            have hv := congrArg Fin.val h; dsimp only [jpred, jms] at hv; omega
          have hker_p : (naorQueueKernel lam mu K jpred {jm}).toReal = lam / (lam + mu) := by
            rw [naorQueueKernel_apply_up hlam hmu (by dsimp only [jpred, jm]; omega),
              ENNReal.toReal_ofReal hp.le]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jpred),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_ps.symm, Finset.mem_univ jms⟩)]
          have hrest :
              ∑ x ∈ (Finset.univ.erase jpred).erase jms,
                (π {x}).toReal * (naorQueueKernel lam mu K x {jm}).toReal = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hxp : x ≠ jpred := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              have hxs : x ≠ jms := (Finset.mem_erase.mp hx).1
              have h1 : jm.1 ≠ x.1 + 1 := fun h ↦ hxp (Fin.ext (by
                dsimp only [jpred]; dsimp only [jm] at h; omega))
              have h2 : x.1 ≠ jm.1 + 1 := fun h ↦ hxs (Fin.ext (by simpa [jms, jm] using h))
              by_cases hxj : x = jm
              · rw [hxj, naorQueueKernel_apply_self_interior lam mu
                  (by dsimp only [jm]; omega) (by dsimp only [jm]; omega),
                  ENNReal.toReal_zero, mul_zero]
              · rw [naorQueueKernel_apply_zero_of_ne lam mu hxj h1 h2, ENNReal.toReal_zero,
                  mul_zero]
          rw [hrest, add_zero, hker_p, hker_s]
      rw [hsum_split] at hbal_m
      have ih_m := ih m (Nat.lt_succ_self m) (Nat.lt_succ_of_lt hmK)
      have h1 : (π {jm}).toReal =
          (π {jm}).toReal * (lam / (lam + mu)) + (π {jm}).toReal * (mu / (lam + mu)) := by
        calc
          (π {jm}).toReal = (π {jm}).toReal * 1 := (mul_one _).symm
          _ = (π {jm}).toReal * (lam / (lam + mu) + mu / (lam + mu)) := by rw [hpq]
          _ = _ := by ring
      have hbal_eq : (π {jms}).toReal * (mu / (lam + mu)) =
          (π {jm}).toReal * (lam / (lam + mu)) := by
        by_cases hm0 : m = 0
        · rw [dite_eq_left hm0] at hbal_m; linarith
        · rw [dite_eq_right hm0] at hbal_m
          have ih_pred := ih (m - 1) (by omega) (by omega)
          have hflux :
              (π {⟨m - 1, by omega⟩}).toReal * (lam / (lam + mu)) =
                (π {jm}).toReal * (mu / (lam + mu)) := by
            rw [ih_pred, ih_m]
            conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            field_simp [hmu.ne', (add_pos hlam hmu).ne']
          linarith
      have hrec : (π {jms}).toReal = (lam / mu) * (π {jm}).toReal := by
        have hmul := congrArg (· * ((lam + mu) / mu)) hbal_eq
        have hL : (π {jms}).toReal * (mu / (lam + mu)) * ((lam + mu) / mu) =
            (π {jms}).toReal := by field_simp [hmu.ne', (add_pos hlam hmu).ne']
        have hR : (π {jm}).toReal * (lam / (lam + mu)) * ((lam + mu) / mu) =
            (lam / mu) * (π {jm}).toReal := by field_simp [hmu.ne', (add_pos hlam hmu).ne']
        rw [hL, hR] at hmul
        exact hmul
      rw [hrec, ih_m, pow_succ', mul_assoc]

/-- Uniqueness of the invariant probability measure for `naorQueueKernel` on `Fin (K + 1)`. -/
theorem eq_naorStationaryPMF_of_invariant {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (K : ℕ)
    {π : Measure (Fin (K + 1))} [IsProbabilityMeasure π]
    (hinv : (naorQueueKernel lam mu K).Invariant π) :
    π = (naorStationaryPMF lam mu hlam hmu K).toMeasure := by
  refine Measure.ext_iff_singleton.mpr fun j ↦ ?_
  have hrec : ∀ i : Fin (K + 1),
      (π {i}).toReal = (lam / mu) ^ i.1 * (π {⟨0, Nat.zero_lt_succ K⟩}).toReal :=
    fun i ↦ naor_invariant_weight_rec hlam hmu K hinv i.1 i.isLt
  have hsum_one : ∑ i : Fin (K + 1), (π {i}).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ ↦ measure_ne_top π {i})]
    have hsum_eq : ∑ i : Fin (K + 1), π {i} = π Set.univ := by
      simpa only [Finset.coe_univ] using sum_measure_singleton (μ := π) (s := Finset.univ)
    rw [hsum_eq, measure_univ, ENNReal.toReal_one]
  have hZ : 0 < ∑ i : Fin (K + 1), (lam / mu) ^ i.1 :=
    geomSum_fin_pos (div_pos hlam hmu).le K
  have h0 : (π {⟨0, Nat.zero_lt_succ K⟩}).toReal =
      (∑ i : Fin (K + 1), (lam / mu) ^ i.1)⁻¹ := by
    have hs : (∑ i : Fin (K + 1), (lam / mu) ^ i.1) *
        (π {⟨0, Nat.zero_lt_succ K⟩}).toReal = 1 := by
      rw [Finset.sum_mul]
      exact (Finset.sum_congr rfl fun i _ ↦ (hrec i).symm).trans hsum_one
    exact eq_inv_of_mul_eq_one_right (by simpa only [mul_comm] using hs)
  have hj_real : (π {j}).toReal =
      (lam / mu) ^ j.1 / ∑ i : Fin (K + 1), (lam / mu) ^ i.1 := by
    rw [hrec j, h0, ← div_eq_mul_inv]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), naorStationaryPMF_apply]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top π {j}) ENNReal.ofReal_ne_top).mp
  rw [hj_real, ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg (div_pos hlam hmu).le j.1) hZ.le)]

/-- PMF form of uniqueness of the stationary distribution of `naorQueueKernel`. -/
theorem eq_naorStationaryPMF_of_invariant_pmf {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (K : ℕ) {π : PMF (Fin (K + 1))} (hinv : (naorQueueKernel lam mu K).Invariant π.toMeasure) :
    π = naorStationaryPMF lam mu hlam hmu K :=
  PMF.toMeasure_injective (eq_naorStationaryPMF_of_invariant hlam hmu K hinv)

/-- Steady-state mean number of customers `L(K)` in the $M/M/1/K$ queue. -/
noncomputable def naorMeanQueueLength (lam mu : ℝ) (K : ℕ) : ℝ :=
  (∑ j : Fin (K + 1), (j.1 : ℝ) * (lam / mu) ^ j.1) / (∑ i : Fin (K + 1), (lam / mu) ^ i.1)

/-- Definitional expansion of `naorMeanQueueLength`. -/
theorem naorMeanQueueLength_def (lam mu : ℝ) (K : ℕ) :
    naorMeanQueueLength lam mu K =
      (∑ j : Fin (K + 1), (j.1 : ℝ) * (lam / mu) ^ j.1) /
        (∑ i : Fin (K + 1), (lam / mu) ^ i.1) :=
  (rfl)

/-- Expectation characterization of `naorMeanQueueLength` under `naorStationaryPMF`. -/
theorem naorMeanQueueLength_eq_expectation {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (K : ℕ) :
    naorMeanQueueLength lam mu K =
      ∑ j : Fin (K + 1), (j.1 : ℝ) * (naorStationaryPMF lam mu hlam hmu K j).toReal := by
  have hZ : 0 < ∑ i : Fin (K + 1), (lam / mu) ^ i.1 :=
    geomSum_fin_pos (div_pos hlam hmu).le K
  rw [naorMeanQueueLength_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [naorStationaryPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg (div_pos hlam hmu).le j.1) hZ.le), mul_div_assoc']

/-- Effective customer joining throughput `λ * (1 - π_K)` in the $M/M/1/K$ queue. -/
noncomputable def naorThroughput (lam mu : ℝ) (K : ℕ) : ℝ :=
  lam * (1 - (lam / mu) ^ K / ∑ i : Fin (K + 1), (lam / mu) ^ i.1)

/-- Definitional expansion of `naorThroughput`. -/
theorem naorThroughput_def (lam mu : ℝ) (K : ℕ) :
    naorThroughput lam mu K =
      lam * (1 - (lam / mu) ^ K / ∑ i : Fin (K + 1), (lam / mu) ^ i.1) :=
  (rfl)

/-- `naorThroughput` expressed via the blocking probability `π_K` of `naorStationaryPMF`. -/
theorem naorThroughput_eq_lam_one_sub_pi_full {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (K : ℕ) :
    naorThroughput lam mu K =
      lam * (1 - (naorStationaryPMF lam mu hlam hmu K ⟨K, Nat.lt_succ_self K⟩).toReal) := by
  have hZ : 0 < ∑ i : Fin (K + 1), (lam / mu) ^ i.1 :=
    geomSum_fin_pos (div_pos hlam hmu).le K
  rw [naorThroughput_def, naorStationaryPMF_apply, ENNReal.toReal_ofReal
    (div_nonneg (pow_nonneg (div_pos hlam hmu).le K) hZ.le)]

/-- Service-rate identity `naorThroughput lam mu K = μ * (1 - π_0)` via idle probability `π_0`. -/
theorem naorThroughput_eq_mu_one_sub_pi_zero {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (K : ℕ) :
    naorThroughput lam mu K =
      mu * (1 - (naorStationaryPMF lam mu hlam hmu K ⟨0, Nat.zero_lt_succ K⟩).toReal) := by
  have hZ : 0 < ∑ i : Fin (K + 1), (lam / mu) ^ i.1 :=
    geomSum_fin_pos (div_pos hlam hmu).le K
  rw [naorThroughput_def, naorStationaryPMF_apply]
  dsimp only
  rw [pow_zero, ENNReal.toReal_ofReal (div_nonneg zero_le_one hZ.le)]
  have hZ_sum : ∑ i : Fin (K + 1), (lam / mu) ^ i.1 = ∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i :=
    Fin.sum_univ_eq_sum_range (fun i ↦ (lam / mu) ^ i) K.succ
  rw [hZ_sum]
  have htop :
      ∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i - (lam / mu) ^ K =
        ∑ i ∈ Finset.range K, (lam / mu) ^ i := by
    rw [Finset.sum_range_succ, add_sub_cancel_right]
  have hbot :
      ∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i - 1 =
        (lam / mu) * ∑ i ∈ Finset.range K, (lam / mu) ^ i := by
    rw [Finset.sum_range_succ', pow_zero, add_sub_cancel_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ pow_succ' _ _
  have hZ' : ∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i ≠ 0 := hZ_sum ▸ hZ.ne'
  calc
    lam * (1 - (lam / mu) ^ K / ∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i)
        = lam * ((∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i - (lam / mu) ^ K) /
            ∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i) := by field_simp [hZ']
    _ = mu * ((lam / mu) * ∑ i ∈ Finset.range K, (lam / mu) ^ i) /
          ∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i := by
          rw [htop, mul_div_assoc', ← mul_assoc, mul_div_cancel₀ lam hmu.ne']
    _ = mu * (1 - 1 / ∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i) := by
          rw [← hbot]; field_simp [hZ']

/-- Steady-state social welfare per unit time in the $M/M/1/K$ queue:
$W(K) = R \lambda_{\mathrm{eff}}(K) - C L(K)$. -/
noncomputable def naorSocialWelfare (R C lam mu : ℝ) (K : ℕ) : ℝ :=
  R * naorThroughput lam mu K - C * naorMeanQueueLength lam mu K

/-- Definitional expansion of `naorSocialWelfare`. -/
theorem naorSocialWelfare_def (R C lam mu : ℝ) (K : ℕ) :
    naorSocialWelfare R C lam mu K =
      R * naorThroughput lam mu K - C * naorMeanQueueLength lam mu K :=
  (rfl)

/-- At threshold `0`, throughput and mean queue length vanish so social welfare is `0`. -/
@[simp]
theorem naorSocialWelfare_zero (R C lam mu : ℝ) : naorSocialWelfare R C lam mu 0 = 0 := by
  simp [naorSocialWelfare_def, naorThroughput_def, naorMeanQueueLength_def]

/-- Exact marginal social welfare increment `W(K + 1) - W(K)` in terms of `gamma`. -/
theorem naorSocialWelfare_succ_sub {R C lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hC : C ≠ 0) (K : ℕ) :
    naorSocialWelfare R C lam mu (K + 1) - naorSocialWelfare R C lam mu K =
      (C * (lam / mu) ^ (K + 1) /
        ((∑ i ∈ Finset.range (K + 2), (lam / mu) ^ i) *
          (∑ i ∈ Finset.range (K + 1), (lam / mu) ^ i))) *
        (R * mu / C - gamma (lam / mu) (K + 1)) := by
  set ρ : ℝ := lam / mu
  have hρ : 0 ≤ ρ := (div_pos hlam hmu).le
  set Z0 : ℝ := ∑ i ∈ Finset.range (K + 1), ρ ^ i
  set Z1 : ℝ := ∑ i ∈ Finset.range (K + 2), ρ ^ i
  have hZ0_eq : ∑ i : Fin (K + 1), ρ ^ i.1 = Z0 :=
    Fin.sum_univ_eq_sum_range (fun i ↦ ρ ^ i) (K + 1)
  have hZ1_eq : ∑ i : Fin (K + 2), ρ ^ i.1 = Z1 :=
    Fin.sum_univ_eq_sum_range (fun i ↦ ρ ^ i) (K + 2)
  have hZ0_pos : 0 < Z0 := hZ0_eq ▸ geomSum_fin_pos hρ K
  have hZ1_pos : 0 < Z1 := hZ1_eq ▸ geomSum_fin_pos hρ (K + 1)
  have hZ1_Z0 : Z1 = Z0 + ρ ^ (K + 1) := Finset.sum_range_succ (fun i ↦ ρ ^ i) (K + 1)
  set L0 : ℝ := ∑ j ∈ Finset.range (K + 1), (j : ℝ) * ρ ^ j
  set L1 : ℝ := ∑ j ∈ Finset.range (K + 2), (j : ℝ) * ρ ^ j
  have hL0_eq : ∑ j : Fin (K + 1), (j.1 : ℝ) * ρ ^ j.1 = L0 :=
    Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) * ρ ^ j) (K + 1)
  have hL1_eq : ∑ j : Fin (K + 2), (j.1 : ℝ) * ρ ^ j.1 = L1 :=
    Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) * ρ ^ j) (K + 2)
  have hL1_L0 : L1 = L0 + ((K + 1 : ℕ) : ℝ) * ρ ^ (K + 1) :=
    Finset.sum_range_succ (fun j ↦ (j : ℝ) * ρ ^ j) (K + 1)
  have hT_diff :
      naorThroughput lam mu (K + 1) - naorThroughput lam mu K =
        mu * ρ ^ (K + 1) / (Z1 * Z0) := by
    rw [naorThroughput_eq_mu_one_sub_pi_zero hlam hmu (K + 1),
      naorThroughput_eq_mu_one_sub_pi_zero hlam hmu K,
      naorStationaryPMF_apply, naorStationaryPMF_apply]
    dsimp only
    rw [pow_zero, hZ1_eq, hZ0_eq,
      ENNReal.toReal_ofReal (div_nonneg zero_le_one hZ1_pos.le),
      ENNReal.toReal_ofReal (div_nonneg zero_le_one hZ0_pos.le), hZ1_Z0]
    have hZ01 : Z0 + ρ ^ (K + 1) ≠ 0 := hZ1_Z0 ▸ hZ1_pos.ne'
    field_simp [hZ0_pos.ne', hZ01]
    ring
  have hL_diff :
      naorMeanQueueLength lam mu (K + 1) - naorMeanQueueLength lam mu K =
        ρ ^ (K + 1) * gamma ρ (K + 1) / (Z1 * Z0) := by
    rw [naorMeanQueueLength_def, naorMeanQueueLength_def, hL1_eq, hZ1_eq, hL0_eq, hZ0_eq]
    have hgam : ((K + 1 : ℕ) : ℝ) * Z0 - L0 = gamma ρ (K + 1) := by
      rw [show (K : ℝ) + 1 = ((K + 1 : ℕ) : ℝ) by push_cast; rfl, gamma_natCast_eq_sum]
      dsimp [Z0, L0]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← sub_mul, ← Nat.cast_sub (Nat.le_of_lt (Finset.mem_range.mp hj))]
    have hnum : L1 * Z0 - L0 * Z1 = ρ ^ (K + 1) * gamma ρ (K + 1) := by
      rw [hL1_L0, hZ1_Z0]
      calc
        (L0 + ((K + 1 : ℕ) : ℝ) * ρ ^ (K + 1)) * Z0 - L0 * (Z0 + ρ ^ (K + 1))
            = ρ ^ (K + 1) * (((K + 1 : ℕ) : ℝ) * Z0 - L0) := by ring
        _ = ρ ^ (K + 1) * gamma ρ (K + 1) := by rw [hgam]
    calc
      L1 / Z1 - L0 / Z0 = (L1 * Z0 - L0 * Z1) / (Z1 * Z0) := by
        field_simp [hZ1_pos.ne', hZ0_pos.ne']
      _ = ρ ^ (K + 1) * gamma ρ (K + 1) / (Z1 * Z0) := by rw [hnum]
  rw [naorSocialWelfare_def, naorSocialWelfare_def]
  have hW_diff :
      R * naorThroughput lam mu (K + 1) - C * naorMeanQueueLength lam mu (K + 1) -
          (R * naorThroughput lam mu K - C * naorMeanQueueLength lam mu K) =
        R * (naorThroughput lam mu (K + 1) - naorThroughput lam mu K) -
          C * (naorMeanQueueLength lam mu (K + 1) - naorMeanQueueLength lam mu K) := by ring
  rw [hW_diff, hT_diff, hL_diff]
  change R * (mu * ρ ^ (K + 1) / (Z1 * Z0)) - C * (ρ ^ (K + 1) * gamma ρ (K + 1) / (Z1 * Z0)) =
    (C * ρ ^ (K + 1) / (Z1 * Z0)) * (R * mu / C - gamma ρ (K + 1))
  field_simp [hC, hZ1_pos.ne', hZ0_pos.ne']

/-- Socially optimal admission threshold `K^* = ⌊γ(ρ, ·)⁻¹(R μ / C)⌋` in Naor's $M/M/1/K$
model. -/
noncomputable def naorSocialOptThreshold (R C lam mu : ℝ) : ℕ :=
  Nat.floor (gammaThreshold (lam / mu) (R * mu / C))

/-- Definitional expansion of `naorSocialOptThreshold`. -/
theorem naorSocialOptThreshold_def (R C lam mu : ℝ) :
    naorSocialOptThreshold R C lam mu = Nat.floor (gammaThreshold (lam / mu) (R * mu / C)) :=
  (rfl)

/-- `naorSocialOptThreshold R C lam mu` maximizes `naorSocialWelfare R C lam mu K` over all
thresholds `K : ℕ`. -/
theorem naorSocialOptThreshold_maximizes {R C lam mu : ℝ} (hR : 0 ≤ R) (hC : 0 < C)
    (hlam : 0 < lam) (hmu : 0 < mu) (K : ℕ) :
    naorSocialWelfare R C lam mu K ≤
      naorSocialWelfare R C lam mu (naorSocialOptThreshold R C lam mu) := by
  set ρ : ℝ := lam / mu
  set y : ℝ := R * mu / C
  have hρ : 0 < ρ := div_pos hlam hmu
  have hy : 0 ≤ y := div_nonneg (mul_nonneg hR hmu.le) hC.le
  set xstar : ℝ := gammaThreshold ρ y
  set Kstar : ℕ := naorSocialOptThreshold R C lam mu
  have hxstar_nn : 0 ≤ xstar := gammaThreshold_nonneg ρ y
  have hKstar_le : (Kstar : ℝ) ≤ xstar := Nat.floor_le hxstar_nn
  have hxstar_lt : xstar < (Kstar : ℝ) + 1 := Nat.lt_floor_add_one xstar
  have hpref : ∀ n : ℕ,
      0 < C * ρ ^ (n + 1) /
        ((∑ i ∈ Finset.range (n + 2), ρ ^ i) * (∑ i ∈ Finset.range (n + 1), ρ ^ i)) := fun n ↦
    div_pos (mul_pos hC (pow_pos hρ (n + 1)))
      (mul_pos (by simpa only [Fin.sum_univ_eq_sum_range] using geomSum_fin_pos hρ.le (n + 1))
        (by simpa only [Fin.sum_univ_eq_sum_range] using geomSum_fin_pos hρ.le n))
  have hstep_le : ∀ n : ℕ, n < Kstar →
      naorSocialWelfare R C lam mu n ≤ naorSocialWelfare R C lam mu (n + 1) := fun n hn ↦ by
    have hns : ((n + 1 : ℕ) : ℝ) ≤ xstar := (Nat.cast_le.mpr hn).trans hKstar_le
    have hgam : gamma ρ (n + 1) ≤ y := calc
      gamma ρ (n + 1) = gamma ρ ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ gamma ρ xstar := (strictMonoOn_gamma hρ).monotoneOn (Nat.cast_nonneg _) hxstar_nn hns
      _ = y := gamma_gammaThreshold hρ hy
    have hsub := naorSocialWelfare_succ_sub (R := R) hlam hmu hC.ne' n
    have hpos : 0 ≤ naorSocialWelfare R C lam mu (n + 1) - naorSocialWelfare R C lam mu n := by
      rw [hsub]; exact mul_nonneg (hpref n).le (sub_nonneg.mpr hgam)
    linarith
  have hstep_ge : ∀ n : ℕ, Kstar ≤ n →
      naorSocialWelfare R C lam mu (n + 1) ≤ naorSocialWelfare R C lam mu n := fun n hn ↦ by
    have hns : xstar < ((n + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hxstar_lt (by exact_mod_cast Nat.succ_le_succ hn)
    have hgam : y < gamma ρ (n + 1) := calc
      y = gamma ρ xstar := (gamma_gammaThreshold hρ hy).symm
      _ < gamma ρ ((n + 1 : ℕ) : ℝ) := (strictMonoOn_gamma hρ) hxstar_nn (Nat.cast_nonneg _) hns
      _ = gamma ρ (n + 1) := by push_cast; rfl
    have hsub := naorSocialWelfare_succ_sub (R := R) hlam hmu hC.ne' n
    have hneg : naorSocialWelfare R C lam mu (n + 1) - naorSocialWelfare R C lam mu n ≤ 0 := by
      rw [hsub]; exact mul_nonpos_of_nonneg_of_nonpos (hpref n).le (sub_nonpos.mpr hgam.le)
    linarith
  rcases le_or_gt K Kstar with hle | hgt
  · have hmono : ∀ d : ℕ, K + d ≤ Kstar →
        naorSocialWelfare R C lam mu K ≤ naorSocialWelfare R C lam mu (K + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have h1 := ih (Nat.le_of_succ_le hd)
        have h2 := hstep_le (K + d) (by omega)
        simpa only [Nat.add_assoc] using h1.trans h2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    simpa only [← hd] using hmono d hd.symm.le
  · have hanti : ∀ d : ℕ,
        naorSocialWelfare R C lam mu (Kstar + d) ≤ naorSocialWelfare R C lam mu Kstar := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := hstep_ge (Kstar + d) (Nat.le_add_right _ _)
        simpa only [Nat.add_assoc] using h1.trans ih
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
    simpa only [← hd] using hanti d

/-- Negative-externality comparison: the socially optimal threshold never exceeds the individual
equilibrium threshold (`K^* ≤ n^e`). -/
theorem naorSocialOptThreshold_le_equilibrium {R C lam mu : ℝ} (hR : 0 ≤ R) (hC : 0 < C)
    (hlam : 0 < lam) (hmu : 0 < mu) :
    naorSocialOptThreshold R C lam mu ≤ naorEquilibriumThreshold R mu C := by
  set ρ : ℝ := lam / mu
  set y : ℝ := R * mu / C
  have hρ : 0 < ρ := div_pos hlam hmu
  have hy : 0 ≤ y := div_nonneg (mul_nonneg hR hmu.le) hC.le
  set Kstar : ℕ := naorSocialOptThreshold R C lam mu
  have hKstar_le : (Kstar : ℝ) ≤ gammaThreshold ρ y := Nat.floor_le (gammaThreshold_nonneg ρ y)
  have hle : (Kstar : ℝ) ≤ y := calc
    (Kstar : ℝ) ≤ gamma ρ Kstar := natCast_le_gamma_of_nonneg hρ.le Kstar
    _ ≤ gamma ρ (gammaThreshold ρ y) :=
      (strictMonoOn_gamma hρ).monotoneOn (Nat.cast_nonneg _) (gammaThreshold_nonneg ρ y) hKstar_le
    _ = y := gamma_gammaThreshold hρ hy
  exact Nat.le_floor hle

/-- Under the nontriviality condition `C ≤ R * μ`, the social optimum admits at least one
customer (`1 ≤ K^*`). -/
theorem one_le_naorSocialOptThreshold {R C lam mu : ℝ} (hC : 0 < C) (hlam : 0 < lam)
    (hmu : 0 < mu) (hRC : C ≤ R * mu) : 1 ≤ naorSocialOptThreshold R C lam mu := by
  rw [naorSocialOptThreshold_def]
  exact Nat.le_floor (by
    rw [Nat.cast_one]
    exact one_le_gammaThreshold_of_one_le (div_pos hlam hmu) ((one_le_div hC).mpr hRC))

end NaorModel

/-! ### 3. Exponential Sojourn Times, Clock Races, Poisson Superposition, and Uniformization -/

section ContinuousTimePrimitives

/-- Expected total service time of `n + 1` exponentially distributed service intervals of rate
`μ > 0` equals `(n + 1) / μ`. -/
theorem sojournExpSum_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {mu : ℝ}
    (hmu : 0 < mu) (n : ℕ) {S : Fin (n + 1) → Ω → ℝ}
    (hS : ∀ i, HasLaw (S i) (expMeasure mu) P) :
    ∫ ω, ∑ i : Fin (n + 1), S i ω ∂P = (n + 1 : ℝ) / mu := by
  have hint_id : Integrable id (expMeasure mu) := by
    rw [show (id : ℝ → ℝ) = fun x ↦ x ^ 1 from funext fun x ↦ (pow_one x).symm]
    exact integrable_pow_expMeasure hmu 1
  have hint : ∀ i : Fin (n + 1), Integrable (S i) P := fun i ↦ (hS i).integrable hint_id
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint i)]
  have hmean : ∀ i : Fin (n + 1), ∫ ω, S i ω ∂P = mu⁻¹ := fun i ↦
    (hS i).integral_eq.trans (integral_id_expMeasure hmu)
  simp only [hmean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    div_eq_mul_inv]

/-- Two independent exponential clocks are almost surely distinct. -/
theorem raceExp_ae_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_A T_S : Ω → ℝ}
    {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (hind : IndepFun T_A T_S P)
    (hTA : HasLaw T_A (expMeasure lamA) P) (hTS : HasLaw T_S (expMeasure mu) P) :
    ∀ᵐ ω ∂P, T_A ω ≠ T_S ω := by
  have _ : IsProbabilityMeasure (expMeasure lamA) := isProbabilityMeasure_expMeasure hlamA
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have _ : IsProbabilityMeasure P := hTA.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (T_A ω, T_S ω)) ((expMeasure lamA).prod (expMeasure mu)) P :=
    hind.hasLaw_prod hTA hTS
  have hdiag : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hnull : P {ω | T_A ω = T_S ω} = 0 := calc
    P {ω | T_A ω = T_S ω}
        = Measure.map (fun ω ↦ (T_A ω, T_S ω)) P {z : ℝ × ℝ | z.1 = z.2} :=
          (Measure.map_apply_of_aemeasurable hpair.aemeasurable hdiag).symm
    _ = ((expMeasure lamA).prod (expMeasure mu)) {z : ℝ × ℝ | z.1 = z.2} := by rw [hpair.map_eq]
    _ = ∫⁻ x, expMeasure mu {y | x = y} ∂expMeasure lamA := Measure.prod_apply hdiag
    _ = 0 := by
          have hsing : ∀ x : ℝ, expMeasure mu {y | x = y} = 0 := fun x ↦ by
            rw [show {y : ℝ | x = y} = {x} from by ext y; simp [eq_comm], measure_singleton]
          simp only [hsing, lintegral_zero]
  exact ae_iff.mpr (by simpa only [ne_eq, not_not] using hnull)

/-- Two independent exponential clocks tie with real probability `0`. -/
theorem raceExp_prob_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_A T_S : Ω → ℝ}
    {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (hind : IndepFun T_A T_S P)
    (hTA : HasLaw T_A (expMeasure lamA) P) (hTS : HasLaw T_S (expMeasure mu) P) :
    P.real {ω | T_A ω = T_S ω} = 0 := by
  have hae := raceExp_ae_ne hlamA hmu hind hTA hTS
  have hnull : P {ω | T_A ω = T_S ω} = 0 := by simpa only [ae_iff, ne_eq, not_not] using hae
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- Minimum of two independent exponential clocks has exponential law of summed rate `λ_A + μ`. -/
theorem raceExp_min_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_A T_S : Ω → ℝ}
    {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (hind : IndepFun T_A T_S P)
    (hTA : HasLaw T_A (expMeasure lamA) P) (hTS : HasLaw T_S (expMeasure mu) P) :
    HasLaw (fun ω ↦ min (T_A ω) (T_S ω)) (expMeasure (lamA + mu)) P :=
  hasLaw_min_expMeasure_of_indepFun hlamA hmu hind hTA hTS

/-- Expected inter-event time of two competing independent exponential clocks equals
`1 / (λ_A + μ)`. -/
theorem raceExp_min_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_A T_S : Ω → ℝ}
    {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (hind : IndepFun T_A T_S P)
    (hTA : HasLaw T_A (expMeasure lamA) P) (hTS : HasLaw T_S (expMeasure mu) P) :
    ∫ ω, min (T_A ω) (T_S ω) ∂P = 1 / (lamA + mu) := by
  rw [(raceExp_min_hasLaw hlamA hmu hind hTA hTS).integral_eq,
    integral_id_expMeasure (add_pos hlamA hmu), inv_eq_one_div]

/-- Exact winning probability `P.real {ω | T_A ω < T_S ω} = λ_A / (λ_A + μ)` for two
independent exponential clocks. -/
theorem raceExp_prob_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_A T_S : Ω → ℝ}
    {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (hind : IndepFun T_A T_S P)
    (hTA : HasLaw T_A (expMeasure lamA) P) (hTS : HasLaw T_S (expMeasure mu) P) :
    P.real {ω | T_A ω < T_S ω} = lamA / (lamA + mu) := by
  have _ : IsProbabilityMeasure (expMeasure lamA) := isProbabilityMeasure_expMeasure hlamA
  have _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have _ : IsProbabilityMeasure P := hTA.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (T_A ω, T_S ω)) ((expMeasure lamA).prod (expMeasure mu)) P :=
    hind.hasLaw_prod hTA hTS
  have hlt : MeasurableSet {z : ℝ × ℝ | z.1 < z.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hprod : P {ω | T_A ω < T_S ω} = ∫⁻ x, expMeasure mu (Ioi x) ∂expMeasure lamA := calc
    P {ω | T_A ω < T_S ω}
        = Measure.map (fun ω ↦ (T_A ω, T_S ω)) P {z : ℝ × ℝ | z.1 < z.2} :=
          (Measure.map_apply_of_aemeasurable hpair.aemeasurable hlt).symm
    _ = ((expMeasure lamA).prod (expMeasure mu)) {z : ℝ × ℝ | z.1 < z.2} := by rw [hpair.map_eq]
    _ = ∫⁻ x, expMeasure mu {y | x < y} ∂expMeasure lamA := Measure.prod_apply hlt
    _ = ∫⁻ x, expMeasure mu (Ioi x) ∂expMeasure lamA := rfl
  have hae : (fun x ↦ expMeasure mu (Ioi x)) =ᵐ[expMeasure lamA]
      fun x ↦ ENNReal.ofReal (Real.exp (-mu * x)) := by
    filter_upwards [ae_pos_expMeasure lamA] with x hx
    rw [measure_Ioi_expMeasure hmu x, ite_eq_left hx.le]
    ring_nf
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-mu * x)) (expMeasure lamA) :=
    (integrable_exp_mul_expMeasure_iff hlamA).mpr (by linarith)
  have hval : ∫⁻ x, ENNReal.ofReal (Real.exp (-mu * x)) ∂expMeasure lamA =
      ENNReal.ofReal (lamA / (lamA + mu)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
    congr 1
    rw [integral_expMeasure_eq_integral_Ioi hlamA]
    have hfun : (fun x : ℝ ↦ (lamA * Real.exp (-(lamA * x))) • Real.exp (-mu * x)) =
        fun x : ℝ ↦ lamA * Real.exp (-(lamA + mu) * x) := by
      funext x; rw [smul_eq_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfun, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos hlamA hmu)) 0,
      mul_zero, Real.exp_zero]
    field_simp [(add_pos hlamA hmu).ne']
  rw [measureReal_def, hprod, lintegral_congr_ae hae, hval,
    ENNReal.toReal_ofReal (div_nonneg hlamA.le (add_pos hlamA hmu).le)]

/-- Exact complementary winning probability `P.real {ω | T_S ω < T_A ω} = μ / (λ_A + μ)`. -/
theorem raceExp_prob_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_A T_S : Ω → ℝ}
    {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (hind : IndepFun T_A T_S P)
    (hTA : HasLaw T_A (expMeasure lamA) P) (hTS : HasLaw T_S (expMeasure mu) P) :
    P.real {ω | T_S ω < T_A ω} = mu / (lamA + mu) := by
  simpa only [add_comm] using raceExp_prob_lt hmu hlamA hind.symm hTS hTA

/-- Competing exponential clocks: minimum law, expected inter-event time, and exact winning
probabilities for `T_A ~ Exp(λ_A)` and `T_S ~ Exp(μ)`. -/
theorem raceExp_min_and_winProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T_A T_S : Ω → ℝ}
    {lamA mu : ℝ} (hlamA : 0 < lamA) (hmu : 0 < mu) (hind : IndepFun T_A T_S P)
    (hTA : HasLaw T_A (expMeasure lamA) P) (hTS : HasLaw T_S (expMeasure mu) P) :
    HasLaw (fun ω ↦ min (T_A ω) (T_S ω)) (expMeasure (lamA + mu)) P ∧
      ∫ ω, min (T_A ω) (T_S ω) ∂P = 1 / (lamA + mu) ∧
      P.real {ω | T_A ω < T_S ω} = lamA / (lamA + mu) ∧
      P.real {ω | T_S ω < T_A ω} = mu / (lamA + mu) :=
  ⟨raceExp_min_hasLaw hlamA hmu hind hTA hTS, raceExp_min_integral hlamA hmu hind hTA hTS,
    raceExp_prob_lt hlamA hmu hind hTA hTS, raceExp_prob_gt hlamA hmu hind hTA hTS⟩

private lemma iIndepFun_bool_of_indepFun {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → α}
    (hXY : IndepFun X Y P) :
    iIndepFun (fun b : Bool ↦ if b then X else Y) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hs
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · have hS : S = {true, false} := by ext b; cases b <;> simp [ht, hf]
    rw [hS, Finset.prod_pair (by decide : true ≠ false), Finset.set_biInter_insert,
      Finset.set_biInter_singleton]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact hXY.measure_inter_preimage_eq_mul (sets true) (sets false)
      (hs true (by simp [ht])) (hs false (by simp [hf]))
  · have hS : S = {true} := by ext b; cases b <;> simp [ht, hf]
    rw [hS]; simp
  · have hS : S = {false} := by ext b; cases b <;> simp [ht, hf]
    rw [hS]; simp
  · have hS : S = ∅ := by ext b; cases b <;> simp [ht, hf]
    rw [hS]; simp

/-- Superposition of two independent Poisson random measures with rates `c_A` and `c_B` against
`nnvolume` is a Poisson random measure with intensity `(c_A + c_B) • nnvolume`. -/
theorem poisson_superposition_ennreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_A N_B : Ω → Measure ℝ≥0} {cA cB : ℝ≥0∞} (hind : IndepFun N_A N_B P)
    (hNA : IsPoissonRandomMeasure P N_A (cA • nnvolume))
    (hNB : IsPoissonRandomMeasure P N_B (cB • nnvolume)) :
    IsPoissonRandomMeasure P (fun ω ↦ N_A ω + N_B ω) ((cA + cB) • nnvolume) := by
  have _ : IsProbabilityMeasure P := hNA.isProbabilityMeasure
  let N : Bool → Ω → Measure ℝ≥0 := fun b ↦ if b then N_A else N_B
  let Λ : Bool → Measure ℝ≥0 := fun b ↦ if b then cA • nnvolume else cB • nnvolume
  have hindBool : iIndepFun (fun i : (Finset.univ : Finset Bool) ↦ N i) P :=
    (iIndepFun_bool_of_indepFun hind).precomp Subtype.val_injective
  have hsup := isPoissonRandomMeasure_finsetSum (s := (Finset.univ : Finset Bool))
    (Λ := Λ) (fun b _ ↦ by cases b <;> simpa [N, Λ] using ‹_›) hindBool
  have hN : (fun ω ↦ ∑ b : Bool, N b ω) = fun ω ↦ N_A ω + N_B ω := by
    funext ω
    rw [Fintype.sum_bool]
    simp only [N, ↓reduceIte, Bool.false_eq_true]
  have hΛ : ∑ b : Bool, Λ b = (cA + cB) • nnvolume := by
    rw [Fintype.sum_bool]
    simp only [Λ, ↓reduceIte, Bool.false_eq_true, ← add_smul]
  simpa only [hN, hΛ] using hsup

/-- Superposition of two independent Poisson arrival processes on `ℝ≥0` with real intensities
`λ_A ≥ 0` and `λ_B ≥ 0` is a Poisson random measure of intensity `(λ_A + λ_B) • nnvolume`. -/
theorem poisson_superposition_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_A N_B : Ω → Measure ℝ≥0} {lamA lamB : ℝ} (hlamA : 0 ≤ lamA) (hlamB : 0 ≤ lamB)
    (hind : IndepFun N_A N_B P)
    (hNA : IsPoissonRandomMeasure P N_A (ENNReal.ofReal lamA • nnvolume))
    (hNB : IsPoissonRandomMeasure P N_B (ENNReal.ofReal lamB • nnvolume)) :
    IsPoissonRandomMeasure P (fun ω ↦ N_A ω + N_B ω)
      (ENNReal.ofReal (lamA + lamB) • nnvolume) := by
  rw [ENNReal.ofReal_add hlamA hlamB]
  exact poisson_superposition_ennreal hind hNA hNB

/-- `ℝ≥0`-rate version of `poisson_superposition_rate`. -/
theorem poisson_superposition_rate_nnreal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_A N_B : Ω → Measure ℝ≥0} {lamA lamB : ℝ≥0} (hind : IndepFun N_A N_B P)
    (hNA : IsPoissonRandomMeasure P N_A ((lamA : ℝ≥0∞) • nnvolume))
    (hNB : IsPoissonRandomMeasure P N_B ((lamB : ℝ≥0∞) • nnvolume)) :
    IsPoissonRandomMeasure P (fun ω ↦ N_A ω + N_B ω)
      (((lamA + lamB : ℝ≥0) : ℝ≥0∞) • nnvolume) := by
  rw [ENNReal.coe_add]
  exact poisson_superposition_ennreal hind hNA hNB

/-- Step-up probability `λ_A / (λ_A + μ)` in `[0, 1]` for the number of customers ahead of a
tagged low-priority customer. -/
noncomputable def priorityStepProb (lamA mu : ℝ) (hlamA : 0 < lamA) (hmu : 0 < mu) :
    unitInterval :=
  ⟨lamA / (lamA + mu), div_nonneg hlamA.le (add_pos hlamA hmu).le,
    div_le_one_of_le₀ (by linarith) (add_pos hlamA hmu).le⟩

/-- Definitional expansion of `priorityStepProb`. -/
theorem priorityStepProb_def (lamA mu : ℝ) (hlamA : 0 < lamA) (hmu : 0 < mu) :
    priorityStepProb lamA mu hlamA hmu =
      ⟨lamA / (lamA + mu), div_nonneg hlamA.le (add_pos hlamA hmu).le,
        div_le_one_of_le₀ (by linarith) (add_pos hlamA hmu).le⟩ :=
  (rfl)

/-- Real value of `priorityStepProb`. -/
@[simp]
theorem priorityStepProb_coe (lamA mu : ℝ) (hlamA : 0 < lamA) (hmu : 0 < mu) :
    (priorityStepProb lamA mu hlamA hmu : ℝ) = lamA / (lamA + mu) :=
  (rfl)

/-- Complementary real value `1 - priorityStepProb = μ / (λ_A + μ)`. -/
theorem one_sub_priorityStepProb_coe (lamA mu : ℝ) (hlamA : 0 < lamA) (hmu : 0 < mu) :
    1 - (priorityStepProb lamA mu hlamA hmu : ℝ) = mu / (lamA + mu) := by
  rw [priorityStepProb_coe]
  field_simp [(add_pos hlamA hmu).ne']
  ring

/-- Row PMF of the reflected random walk tracking customers ahead of a tagged type-B customer. -/
noncomputable def priorityAheadRowPMF (p : unitInterval) (n : ℕ) : PMF ℕ :=
  twoPointPMF p (n + 1) (n - 1)

/-- Entrywise evaluation of `priorityAheadRowPMF`. -/
theorem priorityAheadRowPMF_apply (p : unitInterval) (n m : ℕ) :
    priorityAheadRowPMF p n m =
      (if m = n + 1 then ENNReal.ofReal p.1 else 0) +
        (if m = n - 1 then ENNReal.ofReal (1 - p.1) else 0) :=
  twoPointPMF_apply p (n + 1) (n - 1) m

/-- Uniformized Markov transition kernel on `ℕ` tracking the number of customers ahead of a
tagged low-priority customer: from `0` it jumps to `1` with probability `p` and stays at `0`
with probability `1 - p`; from `n + 1` it jumps to `n + 2` with probability `p` and to `n`
with probability `1 - p`. -/
noncomputable def priorityAheadKernel (p : unitInterval) : Kernel ℕ ℕ :=
  Kernel.ofPMF (priorityAheadRowPMF p)

/-- Definitional expansion of `priorityAheadKernel`. -/
theorem priorityAheadKernel_def (p : unitInterval) :
    priorityAheadKernel p = Kernel.ofPMF (priorityAheadRowPMF p) :=
  (rfl)

instance (p : unitInterval) : IsMarkovKernel (priorityAheadKernel p) := by
  rw [priorityAheadKernel_def]
  infer_instance

/-- Singleton transition mass of `priorityAheadKernel`. -/
theorem priorityAheadKernel_apply_singleton (p : unitInterval) (n m : ℕ) :
    priorityAheadKernel p n {m} = priorityAheadRowPMF p n m := by
  rw [priorityAheadKernel_def]
  exact Kernel.ofPMF_apply_singleton (priorityAheadRowPMF p) n m

/-- Upward transition from `0` to `1` has probability `p`. -/
@[simp]
theorem priorityAheadKernel_zero_one (p : unitInterval) :
    priorityAheadKernel p 0 {1} = ENNReal.ofReal p.1 := by
  simp [priorityAheadKernel_apply_singleton, priorityAheadRowPMF_apply]

/-- Self-loop at `0` has probability `1 - p`. -/
@[simp]
theorem priorityAheadKernel_zero_zero (p : unitInterval) :
    priorityAheadKernel p 0 {0} = ENNReal.ofReal (1 - p.1) := by
  simp [priorityAheadKernel_apply_singleton, priorityAheadRowPMF_apply]

/-- Upward transition from `n + 1` to `n + 2` has probability `p`. -/
@[simp]
theorem priorityAheadKernel_succ_add_two (p : unitInterval) (n : ℕ) :
    priorityAheadKernel p (n + 1) {n + 2} = ENNReal.ofReal p.1 := by
  rw [priorityAheadKernel_apply_singleton, priorityAheadRowPMF_apply]
  have h1 : n + 2 = (n + 1) + 1 := by omega
  have h2 : n + 2 ≠ (n + 1) - 1 := by omega
  rw [ite_eq_left h1, ite_eq_right h2, add_zero]

/-- Downward transition from `n + 1` to `n` has probability `1 - p`. -/
@[simp]
theorem priorityAheadKernel_succ_self (p : unitInterval) (n : ℕ) :
    priorityAheadKernel p (n + 1) {n} = ENNReal.ofReal (1 - p.1) := by
  rw [priorityAheadKernel_apply_singleton, priorityAheadRowPMF_apply]
  have h1 : n ≠ (n + 1) + 1 := by omega
  have h2 : n = (n + 1) - 1 := by omega
  rw [ite_eq_right h1, ite_eq_left h2, zero_add]

/-- Off-support transitions of `priorityAheadKernel` have mass `0`. -/
theorem priorityAheadKernel_apply_singleton_of_ne (p : unitInterval) {n m : ℕ}
    (h1 : m ≠ n + 1) (h2 : m ≠ n - 1) :
    priorityAheadKernel p n {m} = 0 := by
  rw [priorityAheadKernel_apply_singleton, priorityAheadRowPMF_apply,
    ite_eq_right h1, ite_eq_right h2, add_zero]

/-- Continuous-time total duration accumulated over steps `k < τ` with holding times `e k`. -/
noncomputable def continuousHittingTime (τ : WithTop ℕ) (e : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, if (k : WithTop ℕ) < τ then ENNReal.ofReal (e k) else 0

/-- Definitional expansion of `continuousHittingTime`. -/
theorem continuousHittingTime_def (τ : WithTop ℕ) (e : ℕ → ℝ) :
    continuousHittingTime τ e =
      ∑' k : ℕ, if (k : WithTop ℕ) < τ then ENNReal.ofReal (e k) else 0 :=
  (rfl)

/-- At a finite discrete stopping time `n : ℕ`, `continuousHittingTime` reduces to the finite
sum over `k ∈ Finset.range n`. -/
theorem continuousHittingTime_coe (n : ℕ) (e : ℕ → ℝ) :
    continuousHittingTime (n : WithTop ℕ) e =
      ∑ k ∈ Finset.range n, ENNReal.ofReal (e k) := by
  rw [continuousHittingTime_def]
  have hsum :
      ∑' k : ℕ, (if (k : WithTop ℕ) < (n : WithTop ℕ) then ENNReal.ofReal (e k) else 0) =
        ∑ k ∈ Finset.range n,
          (if (k : WithTop ℕ) < (n : WithTop ℕ) then ENNReal.ofReal (e k) else 0) := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have hnot : ¬ ((k : WithTop ℕ) < (n : WithTop ℕ)) :=
      WithTop.coe_lt_coe.not.mpr (Finset.mem_range.not.mp hk)
    rw [ite_eq_right hnot]
  rw [hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact ite_eq_left (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hk))

/-- **Uniformized continuous hitting-time expectation.** Coupling the embedded Markov chain
`markovChainLaw (Measure.dirac x) κ` independently with i.i.d. `Exp(r)` holding times
(`r > 0`), the expected continuous hitting time of a measurable target set `A` started from `x`
equals `κ.meanSetHittingTime A x / ENNReal.ofReal r`. -/
theorem lintegral_continuousHittingTime_eq_meanSetHittingTime_div
    {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]
    {A : Set S} (hA : MeasurableSet A) (x : S) {r : ℝ} (hr : 0 < r) :
    ∫⁻ ω, continuousHittingTime (hittingAfter (fun n u ↦ u n) A 0 ω.1) ω.2
      ∂((markovChainLaw (Measure.dirac x) κ).prod
          (Measure.infinitePi (fun _ : ℕ ↦ expMeasure r))) =
      κ.meanSetHittingTime A x / ENNReal.ofReal r := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let μ : Measure (ℕ → S) := markovChainLaw (Measure.dirac x) κ
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure r
  let τ : (ℕ → S) → WithTop ℕ := hittingAfter (fun n u ↦ u n) A 0
  have hτ : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hA).measurable'
  let f : ℕ → (ℕ → S) × (ℕ → ℝ) → ℝ≥0∞ := fun k ω ↦
    if (k : WithTop ℕ) < τ ω.1 then ENNReal.ofReal (ω.2 k) else 0
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦ by
    have hk_set : MeasurableSet {ω : (ℕ → S) × (ℕ → ℝ) | (k : WithTop ℕ) < τ ω.1} :=
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (k : WithTop ℕ))).preimage
        (hτ.comp measurable_fst)
    exact Measurable.ite hk_set
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply k).comp measurable_snd))
      measurable_const
  have hexp_int : ∫⁻ y : ℝ, ENNReal.ofReal y ∂expMeasure r = (ENNReal.ofReal r)⁻¹ := by
    have hint : Integrable (fun y : ℝ ↦ y) (expMeasure r) := by
      simpa using integrable_pow_expMeasure hr 1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_pos_expMeasure r).mono fun _ hy ↦ hy.le),
      integral_id_expMeasure hr, ENNReal.ofReal_inv_of_pos hr]
  have hterm : ∀ k : ℕ,
      ∫⁻ ω, f k ω ∂(μ.prod ν) =
        (ENNReal.ofReal r)⁻¹ * μ {u | (k : WithTop ℕ) < τ u} := fun k ↦ by
    rw [lintegral_prod _ (hf_meas k).aemeasurable]
    have hinner : ∀ u : ℕ → S,
        (∫⁻ e : ℕ → ℝ, f k (u, e) ∂ν) =
          {u' : ℕ → S | (k : WithTop ℕ) < τ u'}.indicator (fun _ ↦ (ENNReal.ofReal r)⁻¹) u :=
      fun u ↦ by
        by_cases hu : (k : WithTop ℕ) < τ u
        · have heq : (fun e : ℕ → ℝ ↦ f k (u, e)) = fun e ↦ ENNReal.ofReal (e k) := by
            funext e; simp [f, hu]
          rw [heq, (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure r) k).lintegral_comp
            ENNReal.measurable_ofReal, hexp_int, Set.indicator_of_mem hu]
        · have heq : (fun e : ℕ → ℝ ↦ f k (u, e)) = fun _ ↦ 0 := by
            funext e; simp [f, hu]
          rw [heq, lintegral_zero, Set.indicator_of_notMem hu]
    simp_rw [hinner]
    have hAk : MeasurableSet {u' : ℕ → S | (k : WithTop ℕ) < τ u'} :=
      (measurableSet_Ioi : MeasurableSet (Set.Ioi (k : WithTop ℕ))).preimage hτ
    exact lintegral_indicator_const hAk (ENNReal.ofReal r)⁻¹
  have hsum_eq :
      (∫⁻ ω, continuousHittingTime (τ ω.1) ω.2 ∂(μ.prod ν)) =
        ∫⁻ ω, ∑' k : ℕ, f k ω ∂(μ.prod ν) := by
    refine lintegral_congr fun ω ↦ ?_
    exact continuousHittingTime_def (τ ω.1) ω.2
  rw [hsum_eq, lintegral_tsum (fun k ↦ (hf_meas k).aemeasurable)]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← lintegral_toENNReal_eq_tsum_measure_gt μ hτ,
    ← Kernel.meanSetHittingTime_def, div_eq_mul_inv, mul_comm]

end ContinuousTimePrimitives

end Papers.arxiv_2502_05906
