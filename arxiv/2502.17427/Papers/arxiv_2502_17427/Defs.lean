module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgy Noarov, Riccardo Fogliato, Martin
   Bertran, Aaron Roth, "Stronger Neyman Regret Guarantees for Adaptive Experimental Design",
   arXiv:2502.17427 (v1), https://arxiv.org/abs/2502.17427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions: Potential Outcomes, Neyman Objectives, and Design Protocols

This module formalizes the core definitions and standing hypotheses of *Stronger Neyman
Regret Guarantees for Adaptive Experimental Design* (`arXiv:2502.17427v1`,
`arXiv:2502.17427`), covering Section 2, Assumptions 1--2, clipping schedules, sequential
Bernoulli adaptive
designs, and Definition C.5.

## Main declarations

- `Papers.arxiv_2502_17427.ate`: finite-population average treatment effect $\tau_T$.
- `Papers.arxiv_2502_17427.ipwRoundEstimate`, `Papers.arxiv_2502_17427.adaptiveIPW`:
  adaptive Horvitz--Thompson IPW estimator $\hat{\tau}_T$.
- `Papers.arxiv_2502_17427.neymanObjective`, `Papers.arxiv_2502_17427.neymanObjectiveDeriv`,
  `Papers.arxiv_2502_17427.neymanObjectiveSecondDeriv`: per-round Neyman objective $f_t(p)$ and
  its first two derivatives.
- `Papers.arxiv_2502_17427.secondRawMoment`, `Papers.arxiv_2502_17427.optimalPropensity`,
  `Papers.arxiv_2502_17427.designIndependentVarianceConst`,
  `Papers.arxiv_2502_17427.neymanRegret`, `Papers.arxiv_2502_17427.runningCorrelation`:
  empirical second raw moments $S_T(b)^2$, optimal nonadaptive propensity $p^*_T$, variance
  offset $k_{\mathrm{ATE}}$, Neyman regret $\mathrm{RegVar}_T$, and running correlation $\rho_T$.
- `Papers.arxiv_2502_17427.OutcomeBounds`, `Papers.arxiv_2502_17427.ClippingSchedule`,
  `Papers.arxiv_2502_17427.CorrelationBound`: Assumptions 1--2 and clipping schedules.
- `Papers.arxiv_2502_17427.IsAdaptiveDesign`, `Papers.arxiv_2502_17427.IsClippedDesign`,
  `Papers.arxiv_2502_17427.IsFirstOrderNeymanAlgorithm`: sequential design and first-order
  protocol structures.

## Source correspondence

- `arxiv_version.tex` (Sections 2 and 3): Definitions 2.1--2.3,
  Assumptions 1--2.
- `appendix.tex` (Appendix C.3): Definition C.5.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_17427

/-! ### Finite-Population Potential Outcomes, ATE, and Adaptive IPW Estimator -/

section EstimatorsAndObjectives

variable {Ω : Type*}

/-- Finite-population average treatment effect (ATE)
$$
  \tau_T = \frac{1}{T} \sum_{t = 0}^{T - 1} \bigl(y_t(\mathrm{true}) - y_t(\mathrm{false})\bigr)
$$
for potential outcomes $y : \mathbb{N} \to \mathrm{Bool} \to \mathbb{R}$ over horizon
$T \in \mathbb{N}$. -/
noncomputable def ate (y : ℕ → Bool → ℝ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (y t true - y t false)

/-- Definitional unfolding of `ate`. -/
lemma ate_def (y : ℕ → Bool → ℝ) (T : ℕ) :
    ate y T = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (y t true - y t false) := by
  rfl

@[simp]
lemma ate_zero (y : ℕ → Bool → ℝ) : ate y 0 = 0 := by
  simp [ate]

/-- Single-unit adaptive inverse-probability-weighted (IPW) contrast
$$
  Y_t \left(\frac{Z_t}{p_t} - \frac{1 - Z_t}{1 - p_t}\right)
$$
at round $t \in \mathbb{N}$ where $Y_t = y_t(Z_t)$. -/
noncomputable def ipwRoundEstimate (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (Z : ℕ → Ω → Bool)
    (t : ℕ) (ω : Ω) : ℝ :=
  if Z t ω then y t true / p t ω else -(y t false / (1 - p t ω))

/-- Definitional unfolding of `ipwRoundEstimate`. -/
lemma ipwRoundEstimate_def (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (Z : ℕ → Ω → Bool)
    (t : ℕ) (ω : Ω) :
    ipwRoundEstimate y p Z t ω =
      if Z t ω then y t true / p t ω else -(y t false / (1 - p t ω)) := by
  rfl

/-- Adaptive IPW estimator
$$
  \hat{\tau}_T = \frac{1}{T} \sum_{t = 0}^{T - 1}
    Y_t \left(\frac{Z_t}{p_t} - \frac{1 - Z_t}{1 - p_t}\right)
$$
of the average treatment effect over horizon $T \in \mathbb{N}$. -/
noncomputable def adaptiveIPW (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (Z : ℕ → Ω → Bool)
    (T : ℕ) (ω : Ω) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ipwRoundEstimate y p Z t ω

/-- Definitional unfolding of `adaptiveIPW`. -/
lemma adaptiveIPW_def (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (Z : ℕ → Ω → Bool)
    (T : ℕ) (ω : Ω) :
    adaptiveIPW y p Z T ω =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ipwRoundEstimate y p Z t ω := by
  rfl

@[simp]
lemma adaptiveIPW_zero (y : ℕ → Bool → ℝ) (p : ℕ → Ω → ℝ) (Z : ℕ → Ω → Bool) (ω : Ω) :
    adaptiveIPW y p Z 0 ω = 0 := by
  simp [adaptiveIPW]

/-- Per-round Neyman variance objective
$$
  f_t(p) = \frac{y_t(\mathrm{true})^2}{p} + \frac{y_t(\mathrm{false})^2}{1 - p}
$$
for $p \in \mathbb{R}$. -/
noncomputable def neymanObjective (y : ℕ → Bool → ℝ) (t : ℕ) (p : ℝ) : ℝ :=
  y t true ^ 2 / p + y t false ^ 2 / (1 - p)

/-- Definitional unfolding of `neymanObjective`. -/
lemma neymanObjective_def (y : ℕ → Bool → ℝ) (t : ℕ) (p : ℝ) :
    neymanObjective y t p = y t true ^ 2 / p + y t false ^ 2 / (1 - p) := by
  rfl

/-- First derivative
$f_t'(p) = -\frac{y_t(\mathrm{true})^2}{p^2} + \frac{y_t(\mathrm{false})^2}{(1 - p)^2}$
of the per-round Neyman objective. -/
noncomputable def neymanObjectiveDeriv (y : ℕ → Bool → ℝ) (t : ℕ) (p : ℝ) : ℝ :=
  -(y t true ^ 2 / p ^ 2) + y t false ^ 2 / (1 - p) ^ 2

/-- Definitional unfolding of `neymanObjectiveDeriv`. -/
lemma neymanObjectiveDeriv_def (y : ℕ → Bool → ℝ) (t : ℕ) (p : ℝ) :
    neymanObjectiveDeriv y t p =
      -(y t true ^ 2 / p ^ 2) + y t false ^ 2 / (1 - p) ^ 2 := by
  rfl

/-- Second derivative
$f_t''(p) = \frac{2 y_t(\mathrm{true})^2}{p^3} + \frac{2 y_t(\mathrm{false})^2}{(1 - p)^3}$
of the per-round Neyman objective. -/
noncomputable def neymanObjectiveSecondDeriv (y : ℕ → Bool → ℝ) (t : ℕ) (p : ℝ) : ℝ :=
  2 * y t true ^ 2 / p ^ 3 + 2 * y t false ^ 2 / (1 - p) ^ 3

/-- Definitional unfolding of `neymanObjectiveSecondDeriv`. -/
lemma neymanObjectiveSecondDeriv_def (y : ℕ → Bool → ℝ) (t : ℕ) (p : ℝ) :
    neymanObjectiveSecondDeriv y t p =
      2 * y t true ^ 2 / p ^ 3 + 2 * y t false ^ 2 / (1 - p) ^ 3 := by
  rfl

/-- Empirical second raw moment
$$
  S_T(b)^2 = \frac{1}{T} \sum_{t = 0}^{T - 1} y_t(b)^2
$$
of arm $b \in \mathrm{Bool}$ over horizon $T \in \mathbb{N}$. -/
noncomputable def secondRawMoment (y : ℕ → Bool → ℝ) (b : Bool) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t b ^ 2

/-- Definitional unfolding of `secondRawMoment`. -/
lemma secondRawMoment_def (y : ℕ → Bool → ℝ) (b : Bool) (T : ℕ) :
    secondRawMoment y b T = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t b ^ 2 := by
  rfl

lemma secondRawMoment_nonneg (y : ℕ → Bool → ℝ) (b : Bool) (T : ℕ) :
    0 ≤ secondRawMoment y b T := by
  unfold secondRawMoment
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Optimal nonadaptive Neyman allocation probability
$$
  p^*_T = \frac{\sqrt{S_T(\mathrm{true})^2}}{\sqrt{S_T(\mathrm{true})^2} +
    \sqrt{S_T(\mathrm{false})^2}}
$$
(defaulting to $1/2$ if both second raw moments vanish). -/
noncomputable def optimalPropensity (y : ℕ → Bool → ℝ) (T : ℕ) : ℝ :=
  let s1 := Real.sqrt (secondRawMoment y true T)
  let s0 := Real.sqrt (secondRawMoment y false T)
  if s1 + s0 = 0 then 1 / 2 else s1 / (s1 + s0)

/-- Definitional unfolding of `optimalPropensity`. -/
lemma optimalPropensity_def (y : ℕ → Bool → ℝ) (T : ℕ) :
    optimalPropensity y T =
      let s1 := Real.sqrt (secondRawMoment y true T)
      let s0 := Real.sqrt (secondRawMoment y false T)
      if s1 + s0 = 0 then 1 / 2 else s1 / (s1 + s0) := by
  rfl

/-- Design-independent variance offset
$$
  k_{\mathrm{ATE}} = \frac{1}{T^2} \sum_{t = 0}^{T - 1}
    \bigl(y_t(\mathrm{true}) - y_t(\mathrm{false})\bigr)^2.
$$ -/
noncomputable def designIndependentVarianceConst (y : ℕ → Bool → ℝ) (T : ℕ) : ℝ :=
  (1 / (T : ℝ) ^ 2) * ∑ t ∈ Finset.range T, (y t true - y t false) ^ 2

/-- Definitional unfolding of `designIndependentVarianceConst`. -/
lemma designIndependentVarianceConst_def (y : ℕ → Bool → ℝ) (T : ℕ) :
    designIndependentVarianceConst y T =
      (1 / (T : ℝ) ^ 2) * ∑ t ∈ Finset.range T, (y t true - y t false) ^ 2 := by
  rfl

/-- Running empirical correlation
$$
  \rho_T = \frac{\frac{1}{T} \sum_{t = 0}^{T - 1} y_t(\mathrm{true}) y_t(\mathrm{false})}
    {\sqrt{S_T(\mathrm{true})^2} \, \sqrt{S_T(\mathrm{false})^2}}
$$
of the two potential outcome sequences over horizon $T \in \mathbb{N}$ (Section 3.3). -/
noncomputable def runningCorrelation (y : ℕ → Bool → ℝ) (T : ℕ) : ℝ :=
  ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t true * y t false) /
    (Real.sqrt (secondRawMoment y true T) * Real.sqrt (secondRawMoment y false T))

/-- Definitional unfolding of `runningCorrelation`. -/
lemma runningCorrelation_def (y : ℕ → Bool → ℝ) (T : ℕ) :
    runningCorrelation y T =
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t true * y t false) /
        (Real.sqrt (secondRawMoment y true T) * Real.sqrt (secondRawMoment y false T)) := by
  rfl

/-- Neyman regret
$$
  \mathrm{RegVar}_T = \sup_{p^* \in (0, 1)} \sum_{t = 0}^{T - 1} \bigl(f_t(p_t) - f_t(p^*)\bigr)
$$
comparing an adaptive design's cumulative Neyman variance against the best nonadaptive
Bernoulli design over horizon $T \in \mathbb{N}$. -/
noncomputable def neymanRegret (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (T : ℕ) : ℝ :=
  sSup ((fun pStar : ℝ ↦ ∑ t ∈ Finset.range T, (neymanObjective y t (p t) -
    neymanObjective y t pStar)) '' Set.Ioo 0 1)

/-- Definitional unfolding of `neymanRegret`. -/
lemma neymanRegret_def (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (T : ℕ) :
    neymanRegret y p T =
      sSup ((fun pStar : ℝ ↦ ∑ t ∈ Finset.range T, (neymanObjective y t (p t) -
        neymanObjective y t pStar)) '' Set.Ioo 0 1) := by
  rfl

@[simp]
lemma neymanRegret_zero (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) : neymanRegret y p 0 = 0 := by
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  simp [neymanRegret, hne.image_const]

lemma sum_neymanObjective_eq (y : ℕ → Bool → ℝ) (T : ℕ) {q : ℝ} (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0) :
    ∑ t ∈ Finset.range T, neymanObjective y t q =
      (T : ℝ) * (secondRawMoment y true T / q + secondRawMoment y false T / (1 - q)) := by
  by_cases hT : T = 0
  · subst hT
    simp [secondRawMoment]
  · have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
    simp only [neymanObjective, secondRawMoment, ← Finset.sum_div, Finset.sum_add_distrib]
    field_simp [hT_ne, hq0, hq1]

lemma sum_neymanObjective_sub_min_sq (y : ℕ → Bool → ℝ) (T : ℕ) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (T : ℝ) *
        (Real.sqrt (secondRawMoment y true T) + Real.sqrt (secondRawMoment y false T)) ^ 2 ≤
      ∑ t ∈ Finset.range T, neymanObjective y t q := by
  have hq0 : 0 < q := hq.1
  have hq1 : 0 < 1 - q := sub_pos.mpr hq.2
  rw [sum_neymanObjective_eq y T (ne_of_gt hq0) (ne_of_gt hq1)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
  set s1 := Real.sqrt (secondRawMoment y true T)
  set s0 := Real.sqrt (secondRawMoment y false T)
  have hs1_sq : s1 ^ 2 = secondRawMoment y true T :=
    Real.sq_sqrt (secondRawMoment_nonneg y true T)
  have hs0_sq : s0 ^ 2 = secondRawMoment y false T :=
    Real.sq_sqrt (secondRawMoment_nonneg y false T)
  rw [← hs1_sq, ← hs0_sq]
  have hnonneg : 0 ≤ (s1 * (1 - q) - s0 * q) ^ 2 / (q * (1 - q)) := by positivity
  have hident : s1 ^ 2 / q + s0 ^ 2 / (1 - q) - (s1 + s0) ^ 2 =
      (s1 * (1 - q) - s0 * q) ^ 2 / (q * (1 - q)) := by
    field_simp [ne_of_gt hq0, ne_of_gt hq1]
    ring
  linarith

lemma sum_neymanObjective_optimalPropensity (y : ℕ → Bool → ℝ) (T : ℕ)
    (hpos : 0 < Real.sqrt (secondRawMoment y true T) + Real.sqrt (secondRawMoment y false T)) :
    ∑ t ∈ Finset.range T, neymanObjective y t (optimalPropensity y T) =
      (T : ℝ) *
        (Real.sqrt (secondRawMoment y true T) + Real.sqrt (secondRawMoment y false T)) ^ 2 := by
  set s1 := Real.sqrt (secondRawMoment y true T)
  set s0 := Real.sqrt (secondRawMoment y false T)
  have hs_ne : s1 + s0 ≠ 0 := ne_of_gt hpos
  have hp_eq : optimalPropensity y T = s1 / (s1 + s0) := by
    rw [optimalPropensity_def]
    simp [s1, s0, hs_ne]
  rw [hp_eq]
  have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs0_nn : 0 ≤ s0 := Real.sqrt_nonneg _
  by_cases hs1 : s1 = 0
  · have hs0_sq : s0 ^ 2 = secondRawMoment y false T :=
      Real.sq_sqrt (secondRawMoment_nonneg y false T)
    simp only [neymanObjective, hs1, zero_div, zero_add, sub_zero, div_one, div_zero]
    rw [hs0_sq, secondRawMoment]
    by_cases hT : T = 0
    · subst hT; simp
    · have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
      field_simp [hT_ne]
  · by_cases hs0 : s0 = 0
    · have hs1_sq : s1 ^ 2 = secondRawMoment y true T :=
        Real.sq_sqrt (secondRawMoment_nonneg y true T)
      simp only [neymanObjective, hs0, add_zero, div_self hs1, sub_self, div_zero, div_one]
      rw [hs1_sq, secondRawMoment]
      by_cases hT : T = 0
      · subst hT; simp
      · have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
        field_simp [hT_ne]
    · have hq0 : s1 / (s1 + s0) ≠ 0 := div_ne_zero hs1 hs_ne
      have h1_sub : 1 - s1 / (s1 + s0) = s0 / (s1 + s0) := by
        field_simp [hs_ne]
        ring
      have hq1 : 1 - s1 / (s1 + s0) ≠ 0 := by
        rw [h1_sub]
        exact div_ne_zero hs0 hs_ne
      rw [sum_neymanObjective_eq y T hq0 hq1, h1_sub]
      have hs1_sq : s1 ^ 2 = secondRawMoment y true T :=
        Real.sq_sqrt (secondRawMoment_nonneg y true T)
      have hs0_sq : s0 ^ 2 = secondRawMoment y false T :=
        Real.sq_sqrt (secondRawMoment_nonneg y false T)
      rw [← hs1_sq, ← hs0_sq]
      congr 1
      field_simp [hs_ne, hs1, hs0]

lemma neymanRegret_ge_sub_optimalPropensity (y : ℕ → Bool → ℝ) (p : ℕ → ℝ) (T : ℕ)
    (hpStar : optimalPropensity y T ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ t ∈ Finset.range T, (neymanObjective y t (p t) -
        neymanObjective y t (optimalPropensity y T)) ≤
      neymanRegret y p T := by
  rw [neymanRegret_def]
  refine le_csSup ?_ ⟨optimalPropensity y T, hpStar, rfl⟩
  refine ⟨∑ t ∈ Finset.range T, neymanObjective y t (p t) -
      (T : ℝ) * (Real.sqrt (secondRawMoment y true T) +
        Real.sqrt (secondRawMoment y false T)) ^ 2, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  dsimp only
  rw [Finset.sum_sub_distrib]
  linarith [sum_neymanObjective_sub_min_sq y T hq]

lemma neymanObjective_convexOn (y : ℕ → Bool → ℝ) (t : ℕ) :
    ConvexOn ℝ (Set.Ioo (0 : ℝ) 1) (neymanObjective y t) := by
  refine ⟨convex_Ioo 0 1, ?_⟩
  intro x hx y' hy' a b ha hb hab
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hy0 : 0 < y' := hy'.1
  have hy1 : 0 < 1 - y' := sub_pos.mpr hy'.2
  have hz0 : 0 < a * x + b * y' := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hy0
    · linarith [mul_pos ha_pos hx0, mul_nonneg hb (le_of_lt hy0)]
  have h1z_eq : 1 - (a * x + b * y') = a * (1 - x) + b * (1 - y') := by
    calc
      1 - (a * x + b * y') = (a + b) - (a * x + b * y') := by rw [hab]
      _ = a * (1 - x) + b * (1 - y') := by ring
  have hz1 : 0 < a * (1 - x) + b * (1 - y') := by
    rw [← h1z_eq]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab
      subst hab
      simpa using hy1
    · linarith [mul_pos ha_pos hx1, mul_nonneg hb (le_of_lt hy1)]
  have hinv1 : 1 / (a * x + b * y') ≤ a * (1 / x) + b * (1 / y') := by
    have hsq : 0 ≤ a * b * (x - y') ^ 2 / (x * y' * (a * x + b * y')) := by positivity
    have hid : a * (1 / x) + b * (1 / y') - 1 / (a * x + b * y') =
        a * b * (x - y') ^ 2 / (x * y' * (a * x + b * y')) := by
      have hab1 : a ^ 2 + a * b = a := by linear_combination a * hab
      have hab2 : b ^ 2 + a * b = b := by linear_combination b * hab
      field_simp [ne_of_gt hx0, ne_of_gt hy0, ne_of_gt hz0]
      linear_combination x * y' * hab1 + x * y' * hab2 + x * y' * hab
    linarith
  have hinv2 : 1 / (a * (1 - x) + b * (1 - y')) ≤ a * (1 / (1 - x)) + b * (1 / (1 - y')) := by
    have hsq : 0 ≤ a * b * ((1 - x) - (1 - y')) ^ 2 /
        ((1 - x) * (1 - y') * (a * (1 - x) + b * (1 - y'))) := by positivity
    have hid : a * (1 / (1 - x)) + b * (1 / (1 - y')) -
        1 / (a * (1 - x) + b * (1 - y')) =
        a * b * ((1 - x) - (1 - y')) ^ 2 /
          ((1 - x) * (1 - y') * (a * (1 - x) + b * (1 - y'))) := by
      have hab1 : a ^ 2 + a * b = a := by linear_combination a * hab
      have hab2 : b ^ 2 + a * b = b := by linear_combination b * hab
      field_simp [ne_of_gt hx1, ne_of_gt hy1, ne_of_gt hz1]
      linear_combination (1 - x) * (1 - y') * hab1 + (1 - x) * (1 - y') * hab2 +
        (1 - x) * (1 - y') * hab
    linarith
  simp only [neymanObjective, smul_eq_mul, h1z_eq]
  have hy1_sq : 0 ≤ y t true ^ 2 := sq_nonneg _
  have hy0_sq : 0 ≤ y t false ^ 2 := sq_nonneg _
  calc
    y t true ^ 2 / (a * x + b * y') + y t false ^ 2 / (a * (1 - x) + b * (1 - y'))
      = y t true ^ 2 * (1 / (a * x + b * y')) +
          y t false ^ 2 * (1 / (a * (1 - x) + b * (1 - y'))) := by ring
    _ ≤ y t true ^ 2 * (a * (1 / x) + b * (1 / y')) +
          y t false ^ 2 * (a * (1 / (1 - x)) + b * (1 / (1 - y'))) :=
        add_le_add (mul_le_mul_of_nonneg_left hinv1 hy1_sq)
          (mul_le_mul_of_nonneg_left hinv2 hy0_sq)
    _ = a * (y t true ^ 2 / x + y t false ^ 2 / (1 - x)) +
          b * (y t true ^ 2 / y' + y t false ^ 2 / (1 - y')) := by ring

end EstimatorsAndObjectives

/-! ### Standing Assumptions and Adaptive Design Protocols -/

section AssumptionsAndProtocols

/-- Assumption 1 (`\label{ass:bounds}`, Bounds on Potential Outcomes): there exist constants
$0 < c \le C$ such that $|y_t(b)| \le C$ for all $t \in \mathbb{N}$ and $b \in \mathrm{Bool}$,
$y_t(\mathrm{true})^2 + y_t(\mathrm{false})^2 \ge c^2$ for every round $t$, and
$S_T(b)^2 \ge c^2$ for every horizon $T \ge 1$ and arm $b \in \mathrm{Bool}$. -/
structure OutcomeBounds (y : ℕ → Bool → ℝ) (c C : ℝ) : Prop where
  c_pos : 0 < c
  c_le_C : c ≤ C
  abs_le : ∀ (t : ℕ) (b : Bool), |y t b| ≤ C
  round_sq_ge : ∀ t : ℕ, c ^ 2 ≤ y t true ^ 2 + y t false ^ 2
  avg_sq_ge : ∀ (T : ℕ) (b : Bool), 0 < T → c ^ 2 ≤ secondRawMoment y b T

lemma OutcomeBounds.C_pos {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C) : 0 < C :=
  lt_of_lt_of_le hB.c_pos hB.c_le_C

lemma OutcomeBounds.sq_le {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    (t : ℕ) (b : Bool) : y t b ^ 2 ≤ C ^ 2 := by
  have h1 : |y t b| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hB.abs_le t b) 2
  simpa [sq_abs] using h1

lemma OutcomeBounds.secondRawMoment_le {y : ℕ → Bool → ℝ} {c C : ℝ} (hB : OutcomeBounds y c C)
    (b : Bool) (T : ℕ) : secondRawMoment y b T ≤ C ^ 2 := by
  rw [secondRawMoment_def]
  by_cases hT : T = 0
  · subst hT
    simp only [CharP.cast_eq_zero, div_zero, zero_mul]
    exact sq_nonneg C
  · have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    calc
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, y t b ^ 2
        ≤ (1 / (T : ℝ)) * ∑ _ ∈ Finset.range T, C ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun t _ ↦ hB.sq_le t b) (by positivity)
      _ = C ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [ne_of_gt hT_pos]

/-- Strictly increasing clipping schedule $h : \mathbb{R} \to \mathbb{R}$ with $h(x) > 2$ for
$x \ge 1$ and inverse $h_{\mathrm{inv}} : \mathbb{R} \to \mathbb{R}$ satisfying
$h_{\mathrm{inv}} \circ h = \mathrm{id}$ on $[1, \infty)$ and
$h \circ h_{\mathrm{inv}} = \mathrm{id}$ on $[h(1), \infty)$. -/
structure ClippingSchedule (h hInv : ℝ → ℝ) : Prop where
  h_gt_two : ∀ x : ℝ, 1 ≤ x → 2 < h x
  h_strictMono : StrictMonoOn h (Set.Ici 1)
  left_inv : ∀ x : ℝ, 1 ≤ x → hInv (h x) = x
  right_inv : ∀ y : ℝ, h 1 ≤ y → h (hInv y) = y
  hInv_ge_one : ∀ y : ℝ, 1 ≤ hInv y

/-- Assumption 2 (`\label{ass:correlation}`, Correlation of Outcome Populations): there is a
constant $c_\rho > 0$ such that $\rho_T \ge -1 + c_\rho$ for every horizon $T \ge 1$. -/
structure CorrelationBound (y : ℕ → Bool → ℝ) (cRho : ℝ) : Prop where
  cRho_pos : 0 < cRho
  corr_ge : ∀ T : ℕ, 0 < T → -1 + cRho ≤ runningCorrelation y T

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Sequential Bernoulli adaptive experimental design on a filtered probability space
$(\Omega, \mathcal{F}, P)$: at each round $t \in \mathbb{N}$, the treatment probability $p_t$ is
$\mathcal{F}_t$-measurable and takes values in $(0, 1)$, the realized treatment decision $Z_t$ is
$\mathcal{F}_{t+1}$-measurable, and $\mathbb{P}[Z_t = \mathrm{true} \mid \mathcal{F}_t] = p_t$
$P$-almost everywhere. -/
structure IsAdaptiveDesign (ℱ : Filtration ℕ m0) (P : Measure Ω)
    (p : ℕ → Ω → ℝ) (Z : ℕ → Ω → Bool) : Prop where
  prob_stronglyMeasurable : ∀ t : ℕ, StronglyMeasurable[ℱ t] (p t)
  prob_mem_Ioo : ∀ (t : ℕ) (ω : Ω), p t ω ∈ Set.Ioo 0 1
  treatment_measurable : ∀ t : ℕ, Measurable[ℱ (t + 1)] (Z t)
  condExp_treatment : ∀ t : ℕ,
    P[{ω | Z t ω = true}.indicator (fun _ ↦ (1 : ℝ)) | ℱ t] =ᵐ[P] p t

/-- An adaptive design $(p_t)_{t \in \mathbb{N}}$ is $h$-clipped for clipping function
$h : \mathbb{R} \to \mathbb{R}$ if $1 / h(t + 1) \leq p_t(\omega) \leq 1 - 1 / h(t + 1)$ for all
$t \in \mathbb{N}$ and $\omega \in \Omega$. -/
def IsClippedDesign (h : ℝ → ℝ) (p : ℕ → Ω → ℝ) : Prop :=
  ∀ (t : ℕ) (ω : Ω), 1 / h (t + 1) ≤ p t ω ∧ p t ω ≤ 1 - 1 / h (t + 1)

/-- Definitional unfolding of `IsClippedDesign`. -/
lemma isClippedDesign_def (h : ℝ → ℝ) (p : ℕ → Ω → ℝ) :
    IsClippedDesign h p =
      ∀ (t : ℕ) (ω : Ω), 1 / h (t + 1) ≤ p t ω ∧ p t ω ≤ 1 - 1 / h (t + 1) := by
  rfl

lemma inv_le_of_clipped_bounds {p H : ℝ} (hp0 : 0 < p) (hp1 : 0 < 1 - p) (hH : 0 < H)
    (hlo : 1 / H ≤ p) (hhi : p ≤ 1 - 1 / H) :
    1 / p ≤ H ∧ 1 / (1 - p) ≤ H :=
  ⟨(div_le_iff₀ hp0).mpr (by have := (div_le_iff₀ hH).mp hlo; linarith),
   (div_le_iff₀ hp1).mpr
     (by have := (div_le_iff₀ hH).mp (show 1 / H ≤ 1 - p by linarith); linarith)⟩

/-- First-order Neyman regret minimization protocol $\mathcal{A}_{\mathrm{ATE}}$
(`\label{def:first_order_ATE}`, Definition C.5). -/
structure IsFirstOrderNeymanAlgorithm (ℱ : Filtration ℕ m0) (P : Measure Ω)
    (y : ℕ → Bool → ℝ) (h : ℝ → ℝ) (p gTilde : ℕ → Ω → ℝ) : Prop where
  prob_stronglyMeasurable : ∀ t : ℕ, StronglyMeasurable[ℱ t] (p t)
  prob_mem_Ioo : ∀ (t : ℕ) (ω : Ω), p t ω ∈ Set.Ioo (0 : ℝ) 1
  clipped : IsClippedDesign h p
  grad_stronglyMeasurable : ∀ t : ℕ, StronglyMeasurable[ℱ (t + 1)] (gTilde t)
  grad_unbiased : ∀ t : ℕ, P[gTilde t | ℱ t] =ᵐ[P] fun ω ↦ neymanObjectiveDeriv y t (p t ω)

end AssumptionsAndProtocols

end Papers.arxiv_2502_17427
