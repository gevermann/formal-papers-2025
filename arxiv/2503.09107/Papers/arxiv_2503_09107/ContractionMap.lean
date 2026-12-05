module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gökçe Dayanıklı, "Modeling of
   Rumor Propagation in Large Populations with Network via Graphon Games", arXiv:2503.09107,
   https://arxiv.org/abs/2503.09107. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2503_09107.AggregateContraction

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Aggregate Contraction Operator, Fixed Point, and Continuous Dependence

This module establishes the Lipschitz estimates for the clamped optimal feedback control, the
self-mapping and contraction properties of the graphon aggregate operator `aggregateMap`, the
existence and uniqueness of its Banach fixed point (`existsUnique_fixedPoint_aggregateMap`) in
`NonnegAggregateSpace`, continuous dependence of the fixed point on `(u, p)`, and a
counterexample documenting the missing terminal-penalty term in Appendix A of `arXiv:2503.09107`.
All results are proved under standard Lean axioms.

## Main declarations

- `abs_clampedOptRate_sub_fixed_time`, `abs_clampedOptRate_sub_S`, `abs_clampedOptRate_sub_K`,
  `abs_clampedOptRate_sub_I`, `abs_clampedOptRate_sub_le_bounds`, `abs_clampedOptRate_sub_joint`,
  `abs_clampedOptRate_K_add_I_sub_le`: pointwise Lipschitz estimates for `clampedOptRate` with
  respect to time, aggregates `(zK, zI)`, and costates `u`, yielding the exact `K`/`I`-channel
  contraction constant `3 * βBar * M` (matching `3 * βBar * (T * L_f(Abar) + cBar)` when
  `|u| ≤ T * L_f(Abar) + cBar`).
- `aggregateMap`, `aggregateMap_mem_nonnegAggregateBoxSet`, `aggregateDist_aggregateMap_le`,
  `aggregateMapSpace`, `contractingWith_aggregateMapSpace`: the graphon aggregate fixed-point
  operator `Φ^{(u, p)} : NonnegAggregateSpace T Abar → NonnegAggregateSpace T Abar` and its
  contraction estimate with constant `3 * βBar * M`.
- `existsUnique_fixedPoint_aggregateMap`, `aggregateDist_fixedPoint_le`:
  Banach existence/uniqueness of the aggregate fixed point `Ẑ^{(u, p)}` and its quantitative
  continuous dependence on `(u, p)`.
- `exists_standingBoundsII_aggregateMap_not_contraction`: concrete game counterexample satisfying
  `HasStandingBoundsI`, `HasStandingBoundsII`, and `T * βBar * L_f(Abar) < 1` for which the
  terminal-penalty term `cBar` causes Eq. `(9)` and the `T * βBar * L_f(Abar)` contraction
  estimate to fail.

## Source correspondence

Formalizes Eqs. `(8)`--`(11)` in Appendix A (and the Banach fixed-point step of Theorem III.3
in Section III) of `arXiv:2503.09107`.

## Formalization notes

In Appendix A (Eqs. `(9)`--`(10)` of `arXiv:2503.09107`),
the Lipschitz bound for the optimal control with respect to `(z_K, z_I)` is written as
`T * βBar * L_f(Abar)` while omitting the terminal penalty bound `cBar` (and the factor from
`|u(e₁) - u(e₂)| ≤ 2 * M`) present in the costate bound `|u^x(t, ·)| ≤ (T - t) * L_f(Abar) + cBar`
of Eq. `\label{ubound}`; `exists_standingBoundsII_aggregateMap_not_contraction` exhibits a genuine
game satisfying all standing assumptions and `T * βBar * L_f(Abar) < 1` where Eq. `\label{lipsahat}`
and the `T * βBar * L_f(Abar)` contraction bound fail.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2503_09107

/-! ## Pointwise Lipschitz Estimates for `clampedOptRate` -/

/-- Exact pointwise Lipschitz bound for `clampedOptRate` in compartment `S` at fixed time `t`. -/
theorem abs_clampedOptRate_sub_S (Abar βS βK βI : ℝ) (lamI : ℝ → ℝ) (t : ℝ)
    (zK₁ zI₁ zK₂ zI₂ : ℝ) (u₁ u₂ : SKIRState → ℝ) :
    |clampedOptRate Abar βS βK βI lamI t .S zK₁ zI₁ u₁ -
        clampedOptRate Abar βS βK βI lamI t .S zK₂ zI₂ u₂| ≤
      |βS| * |u₁ .S - u₁ .K| * |zK₁ - zK₂| + |βS| * |u₁ .S - u₁ .I| * |zI₁ - zI₂| +
        |βS| * (|zK₂| + |zI₂|) *
          (2 * max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I|) := by
  refine (abs_clampedOptRate_sub_le Abar βS βK βI βS βK βI lamI lamI t t .S .S
    zK₁ zI₁ zK₂ zI₂ u₁ u₂).trans ?_
  rw [unconstrainedOptRate_S, unconstrainedOptRate_S]
  let dU := 2 * max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I|
  have hdSK : |(u₁ .S - u₁ .K) - (u₂ .S - u₂ .K)| ≤ dU := by
    have htri : |(u₁ .S - u₂ .S) - (u₁ .K - u₂ .K)| ≤ |u₁ .S - u₂ .S| + |u₁ .K - u₂ .K| :=
      abs_sub _ _
    have heq : (u₁ .S - u₁ .K) - (u₂ .S - u₂ .K) = (u₁ .S - u₂ .S) - (u₁ .K - u₂ .K) := by ring
    rw [heq]
    have h1 : |u₁ .S - u₂ .S| ≤ max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I| :=
      (le_max_left _ _).trans (le_max_left _ _)
    have h2 : |u₁ .K - u₂ .K| ≤ max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I| :=
      (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have hdSI : |(u₁ .S - u₁ .I) - (u₂ .S - u₂ .I)| ≤ dU := by
    have htri : |(u₁ .S - u₂ .S) - (u₁ .I - u₂ .I)| ≤ |u₁ .S - u₂ .S| + |u₁ .I - u₂ .I| :=
      abs_sub _ _
    have heq : (u₁ .S - u₁ .I) - (u₂ .S - u₂ .I) = (u₁ .S - u₂ .S) - (u₁ .I - u₂ .I) := by ring
    rw [heq]
    have h1 : |u₁ .S - u₂ .S| ≤ max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I| :=
      (le_max_left _ _).trans (le_max_left _ _)
    have h2 : |u₁ .I - u₂ .I| ≤ max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I| :=
      le_max_right _ _
    linarith
  have hid : (1 + βS * zK₁ * (u₁ .S - u₁ .K) + βS * zI₁ * (u₁ .S - u₁ .I)) -
      (1 + βS * zK₂ * (u₂ .S - u₂ .K) + βS * zI₂ * (u₂ .S - u₂ .I)) =
      βS * (zK₁ - zK₂) * (u₁ .S - u₁ .K) + βS * zK₂ * ((u₁ .S - u₁ .K) - (u₂ .S - u₂ .K)) +
      (βS * (zI₁ - zI₂) * (u₁ .S - u₁ .I) +
        βS * zI₂ * ((u₁ .S - u₁ .I) - (u₂ .S - u₂ .I))) := by ring
  rw [hid]
  calc |βS * (zK₁ - zK₂) * (u₁ .S - u₁ .K) + βS * zK₂ * ((u₁ .S - u₁ .K) - (u₂ .S - u₂ .K)) +
        (βS * (zI₁ - zI₂) * (u₁ .S - u₁ .I) + βS * zI₂ * ((u₁ .S - u₁ .I) - (u₂ .S - u₂ .I)))|
      ≤ |βS * (zK₁ - zK₂) * (u₁ .S - u₁ .K)| + |βS * zK₂ * ((u₁ .S - u₁ .K) - (u₂ .S - u₂ .K))| +
        (|βS * (zI₁ - zI₂) * (u₁ .S - u₁ .I)| +
          |βS * zI₂ * ((u₁ .S - u₁ .I) - (u₂ .S - u₂ .I))|) := by
        linarith [abs_add_le
          (βS * (zK₁ - zK₂) * (u₁ .S - u₁ .K) + βS * zK₂ * ((u₁ .S - u₁ .K) - (u₂ .S - u₂ .K)))
          (βS * (zI₁ - zI₂) * (u₁ .S - u₁ .I) + βS * zI₂ * ((u₁ .S - u₁ .I) - (u₂ .S - u₂ .I))),
          abs_add_le (βS * (zK₁ - zK₂) * (u₁ .S - u₁ .K))
            (βS * zK₂ * ((u₁ .S - u₁ .K) - (u₂ .S - u₂ .K))),
          abs_add_le (βS * (zI₁ - zI₂) * (u₁ .S - u₁ .I))
            (βS * zI₂ * ((u₁ .S - u₁ .I) - (u₂ .S - u₂ .I)))]
    _ = |βS| * |u₁ .S - u₁ .K| * |zK₁ - zK₂| + |βS| * |zK₂| * |(u₁ .S - u₁ .K) - (u₂ .S - u₂ .K)| +
          |βS| * |u₁ .S - u₁ .I| * |zI₁ - zI₂| +
          |βS| * |zI₂| * |(u₁ .S - u₁ .I) - (u₂ .S - u₂ .I)| := by
        simp only [abs_mul]; ring
    _ ≤ |βS| * |u₁ .S - u₁ .K| * |zK₁ - zK₂| + |βS| * |zK₂| * dU +
          |βS| * |u₁ .S - u₁ .I| * |zI₁ - zI₂| + |βS| * |zI₂| * dU := by
        gcongr
    _ = _ := by ring

/-- Sharp compartment-`K` Lipschitz estimate for `clampedOptRate` at fixed time `t`. -/
theorem abs_clampedOptRate_sub_K (Abar βS βK βI : ℝ) (lamI : ℝ → ℝ) (t : ℝ)
    (zK₁ zI₁ zK₂ zI₂ : ℝ) (u₁ u₂ : SKIRState → ℝ) :
    |clampedOptRate Abar βS βK βI lamI t .K zK₁ zI₁ u₁ -
        clampedOptRate Abar βS βK βI lamI t .K zK₂ zI₂ u₂| ≤
      |βK| * |u₁ .K - u₁ .I| * |zI₁ - zI₂| +
        |βK| * |zI₂| * (|u₁ .K - u₂ .K| + |u₁ .I - u₂ .I|) := by
  refine (abs_clampedOptRate_sub_le Abar βS βK βI βS βK βI lamI lamI t t .K .K
    zK₁ zI₁ zK₂ zI₂ u₁ u₂).trans ?_
  rw [unconstrainedOptRate_K, unconstrainedOptRate_K]
  have hid : (1 + βK * zI₁ * (u₁ .K - u₁ .I)) - (1 + βK * zI₂ * (u₂ .K - u₂ .I)) =
      βK * (zI₁ - zI₂) * (u₁ .K - u₁ .I) + βK * zI₂ * ((u₁ .K - u₂ .K) - (u₁ .I - u₂ .I)) := by
    ring
  rw [hid]
  calc |βK * (zI₁ - zI₂) * (u₁ .K - u₁ .I) + βK * zI₂ * ((u₁ .K - u₂ .K) - (u₁ .I - u₂ .I))|
      ≤ |βK * (zI₁ - zI₂) * (u₁ .K - u₁ .I)| +
          |βK * zI₂ * ((u₁ .K - u₂ .K) - (u₁ .I - u₂ .I))| := abs_add_le _ _
    _ = |βK| * |u₁ .K - u₁ .I| * |zI₁ - zI₂| +
          |βK| * |zI₂| * |(u₁ .K - u₂ .K) - (u₁ .I - u₂ .I)| := by
        simp only [abs_mul]; ring
    _ ≤ |βK| * |u₁ .K - u₁ .I| * |zI₁ - zI₂| +
          |βK| * |zI₂| * (|u₁ .K - u₂ .K| + |u₁ .I - u₂ .I|) := by
        gcongr
        exact abs_sub _ _

/-- Sharp compartment-`I` Lipschitz estimate for `clampedOptRate` at fixed time `t`. -/
theorem abs_clampedOptRate_sub_I (Abar βS βK βI : ℝ) (lamI : ℝ → ℝ) (t : ℝ)
    (zK₁ zI₁ zK₂ zI₂ : ℝ) (u₁ u₂ : SKIRState → ℝ) :
    |clampedOptRate Abar βS βK βI lamI t .I zK₁ zI₁ u₁ -
        clampedOptRate Abar βS βK βI lamI t .I zK₂ zI₂ u₂| ≤
      (1 / 2 : ℝ) * |βI| * |u₁ .I - u₁ .K| * |zK₁ - zK₂| +
        (1 / 2 : ℝ) * |βI| * |zK₂| * (|u₁ .I - u₂ .I| + |u₁ .K - u₂ .K|) := by
  refine (abs_clampedOptRate_sub_le Abar βS βK βI βS βK βI lamI lamI t t .I .I
    zK₁ zI₁ zK₂ zI₂ u₁ u₂).trans ?_
  rw [unconstrainedOptRate_I, unconstrainedOptRate_I]
  have hid : (1 / 2 : ℝ) * (lamI t + 1 + βI * zK₁ * (u₁ .I - u₁ .K)) -
      (1 / 2 : ℝ) * (lamI t + 1 + βI * zK₂ * (u₂ .I - u₂ .K)) =
      (1 / 2 : ℝ) * βI * (zK₁ - zK₂) * (u₁ .I - u₁ .K) +
        (1 / 2 : ℝ) * βI * zK₂ * ((u₁ .I - u₂ .I) - (u₁ .K - u₂ .K)) := by ring
  rw [hid]
  calc |(1 / 2 : ℝ) * βI * (zK₁ - zK₂) * (u₁ .I - u₁ .K) +
        (1 / 2 : ℝ) * βI * zK₂ * ((u₁ .I - u₂ .I) - (u₁ .K - u₂ .K))|
      ≤ |(1 / 2 : ℝ) * βI * (zK₁ - zK₂) * (u₁ .I - u₁ .K)| +
          |(1 / 2 : ℝ) * βI * zK₂ * ((u₁ .I - u₂ .I) - (u₁ .K - u₂ .K))| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * |βI| * |u₁ .I - u₁ .K| * |zK₁ - zK₂| +
          (1 / 2 : ℝ) * |βI| * |zK₂| * |(u₁ .I - u₂ .I) - (u₁ .K - u₂ .K)| := by
        simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    _ ≤ (1 / 2 : ℝ) * |βI| * |u₁ .I - u₁ .K| * |zK₁ - zK₂| +
          (1 / 2 : ℝ) * |βI| * |zK₂| * (|u₁ .I - u₂ .I| + |u₁ .K - u₂ .K|) := by
        gcongr
        exact abs_sub _ _

/-- Exact pointwise Lipschitz bound for `clampedOptRate` at fixed time `t` across all compartments
`e : SKIRState`. -/
theorem abs_clampedOptRate_sub_fixed_time (Abar βS βK βI : ℝ) (lamI : ℝ → ℝ) (t : ℝ)
    (e : SKIRState) (zK₁ zI₁ zK₂ zI₂ : ℝ) (u₁ u₂ : SKIRState → ℝ) :
    |clampedOptRate Abar βS βK βI lamI t e zK₁ zI₁ u₁ -
        clampedOptRate Abar βS βK βI lamI t e zK₂ zI₂ u₂| ≤
      |βS| * |u₁ .S - u₁ .K| * |zK₁ - zK₂| + |βS| * |u₁ .S - u₁ .I| * |zI₁ - zI₂| +
        |βK| * |u₁ .K - u₁ .I| * |zI₁ - zI₂| +
        (1 / 2 : ℝ) * |βI| * |u₁ .I - u₁ .K| * |zK₁ - zK₂| +
        (|βS| * (|zK₂| + |zI₂|) + |βK| * |zI₂| + (1 / 2 : ℝ) * |βI| * |zK₂|) *
          (2 * max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I|) := by
  let dU := max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I|
  have hKI : |u₁ .K - u₂ .K| + |u₁ .I - u₂ .I| ≤ 2 * dU := by
    have h1 : |u₁ .K - u₂ .K| ≤ dU := (le_max_right _ _).trans (le_max_left _ _)
    have h2 : |u₁ .I - u₂ .I| ≤ dU := le_max_right _ _
    linarith
  cases e
  · have hS := abs_clampedOptRate_sub_S Abar βS βK βI lamI t zK₁ zI₁ zK₂ zI₂ u₁ u₂
    have h1 : 0 ≤ |βK| * |u₁ .K - u₁ .I| * |zI₁ - zI₂| := by positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * |βI| * |u₁ .I - u₁ .K| * |zK₁ - zK₂| := by positivity
    have h3 : 0 ≤ (|βK| * |zI₂| + (1 / 2 : ℝ) * |βI| * |zK₂|) * (2 * dU) := by positivity
    linarith
  · have hK := abs_clampedOptRate_sub_K Abar βS βK βI lamI t zK₁ zI₁ zK₂ zI₂ u₁ u₂
    have h1 : 0 ≤ |βS| * |u₁ .S - u₁ .K| * |zK₁ - zK₂| := by positivity
    have h2 : 0 ≤ |βS| * |u₁ .S - u₁ .I| * |zI₁ - zI₂| := by positivity
    have h3 : 0 ≤ (1 / 2 : ℝ) * |βI| * |u₁ .I - u₁ .K| * |zK₁ - zK₂| := by positivity
    have h4 : |βK| * |zI₂| * (|u₁ .K - u₂ .K| + |u₁ .I - u₂ .I|) ≤ |βK| * |zI₂| * (2 * dU) := by
      gcongr
    have h5 : 0 ≤ (|βS| * (|zK₂| + |zI₂|) + (1 / 2 : ℝ) * |βI| * |zK₂|) * (2 * dU) := by positivity
    linarith
  · have hI := abs_clampedOptRate_sub_I Abar βS βK βI lamI t zK₁ zI₁ zK₂ zI₂ u₁ u₂
    have h1 : 0 ≤ |βS| * |u₁ .S - u₁ .K| * |zK₁ - zK₂| := by positivity
    have h2 : 0 ≤ |βS| * |u₁ .S - u₁ .I| * |zI₁ - zI₂| := by positivity
    have h3 : 0 ≤ |βK| * |u₁ .K - u₁ .I| * |zI₁ - zI₂| := by positivity
    have h4 : (1 / 2 : ℝ) * |βI| * |zK₂| * (|u₁ .I - u₂ .I| + |u₁ .K - u₂ .K|) ≤
        (1 / 2 : ℝ) * |βI| * |zK₂| * (2 * dU) := by
      rw [add_comm |u₁ .I - u₂ .I|]; gcongr
    have h5 : 0 ≤ (|βS| * (|zK₂| + |zI₂|) + |βK| * |zI₂|) * (2 * dU) := by positivity
    linarith
  · simp only [clampedOptRate_def, unconstrainedOptRate_R, sub_self, abs_zero]
    positivity

/-- Compartment-uniform bound at fixed time `t` when `0 ≤ βS, βK, βI ≤ βBar`, `|u₁ e| ≤ M`, and
`|zK₂|, |zI₂| ≤ Abar`. -/
theorem abs_clampedOptRate_sub_le_bounds {Abar βS βK βI βBar M : ℝ}
    (hβS0 : 0 ≤ βS) (hβK0 : 0 ≤ βK) (hβI0 : 0 ≤ βI)
    (hβS : βS ≤ βBar) (hβK : βK ≤ βBar) (hβI : βI ≤ βBar)
    (hA : 0 ≤ Abar) (hM : 0 ≤ M) (lamI : ℝ → ℝ) (t : ℝ) (e : SKIRState)
    {zK₁ zI₁ zK₂ zI₂ : ℝ} (hzK₂ : |zK₂| ≤ Abar) (hzI₂ : |zI₂| ≤ Abar)
    {u₁ u₂ : SKIRState → ℝ} (hu₁ : ∀ s, |u₁ s| ≤ M) :
    |clampedOptRate Abar βS βK βI lamI t e zK₁ zI₁ u₁ -
        clampedOptRate Abar βS βK βI lamI t e zK₂ zI₂ u₂| ≤
      2 * βBar * M * (|zK₁ - zK₂| + |zI₁ - zI₂|) +
        4 * βBar * Abar * max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I| := by
  have hβBar : 0 ≤ βBar := hβS0.trans hβS
  let dU := max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I|
  have hdU : 0 ≤ dU := le_trans (abs_nonneg _) (le_max_right _ _)
  have huSK : |u₁ .S - u₁ .K| ≤ 2 * M :=
    (abs_sub (u₁ .S) (u₁ .K)).trans (by linarith [hu₁ .S, hu₁ .K])
  have huSI : |u₁ .S - u₁ .I| ≤ 2 * M :=
    (abs_sub (u₁ .S) (u₁ .I)).trans (by linarith [hu₁ .S, hu₁ .I])
  have huKI : |u₁ .K - u₁ .I| ≤ 2 * M :=
    (abs_sub (u₁ .K) (u₁ .I)).trans (by linarith [hu₁ .K, hu₁ .I])
  have huIK : |u₁ .I - u₁ .K| ≤ 2 * M := by rw [abs_sub_comm]; exact huKI
  have hβabsS : |βS| ≤ βBar := by rwa [abs_of_nonneg hβS0]
  have hβabsK : |βK| ≤ βBar := by rwa [abs_of_nonneg hβK0]
  have hβabsI : |βI| ≤ βBar := by rwa [abs_of_nonneg hβI0]
  have hd1 : |u₁ .K - u₂ .K| + |u₁ .I - u₂ .I| ≤ 2 * dU := by
    have hK : |u₁ .K - u₂ .K| ≤ dU := (le_max_right _ _).trans (le_max_left _ _)
    have hI : |u₁ .I - u₂ .I| ≤ dU := le_max_right _ _
    linarith
  cases e
  · have hS := abs_clampedOptRate_sub_S Abar βS βK βI lamI t zK₁ zI₁ zK₂ zI₂ u₁ u₂
    have ht1 : |βS| * |u₁ .S - u₁ .K| * |zK₁ - zK₂| ≤ βBar * (2 * M) * |zK₁ - zK₂| := by gcongr
    have ht2 : |βS| * |u₁ .S - u₁ .I| * |zI₁ - zI₂| ≤ βBar * (2 * M) * |zI₁ - zI₂| := by gcongr
    have ht3 : |βS| * (|zK₂| + |zI₂|) * (2 * dU) ≤ βBar * (Abar + Abar) * (2 * dU) := by gcongr
    linarith
  · have hK := abs_clampedOptRate_sub_K Abar βS βK βI lamI t zK₁ zI₁ zK₂ zI₂ u₁ u₂
    have ht1 : |βK| * |u₁ .K - u₁ .I| * |zI₁ - zI₂| ≤ βBar * (2 * M) * |zI₁ - zI₂| := by gcongr
    have ht2 : |βK| * |zI₂| * (|u₁ .K - u₂ .K| + |u₁ .I - u₂ .I|) ≤ βBar * Abar * (2 * dU) := by
      gcongr
    have hnn1 : 0 ≤ 2 * βBar * M * |zK₁ - zK₂| := by positivity
    have hnn2 : 0 ≤ 2 * βBar * Abar * dU := by positivity
    linarith
  · have hI := abs_clampedOptRate_sub_I Abar βS βK βI lamI t zK₁ zI₁ zK₂ zI₂ u₁ u₂
    have ht1 : (1 / 2 : ℝ) * |βI| * |u₁ .I - u₁ .K| * |zK₁ - zK₂| ≤
        (1 / 2 : ℝ) * βBar * (2 * M) * |zK₁ - zK₂| := by gcongr
    have ht2 : (1 / 2 : ℝ) * |βI| * |zK₂| * (|u₁ .I - u₂ .I| + |u₁ .K - u₂ .K|) ≤
        (1 / 2 : ℝ) * βBar * Abar * (2 * dU) := by
      rw [add_comm |u₁ .I - u₂ .I|]
      gcongr
    have hnn1 : 0 ≤ βBar * M * |zK₁ - zK₂| := by positivity
    have hnn2 : 0 ≤ 2 * βBar * M * |zI₁ - zI₂| := by positivity
    have hnn3 : 0 ≤ 3 * βBar * Abar * dU := by positivity
    linarith
  · simp only [clampedOptRate_def, unconstrainedOptRate_R, sub_self, abs_zero]
    positivity

/-- Joint Lipschitz estimate in `(t, zK, zI, u)` for `clampedOptRate` when
`|lamI t₁ - lamI t₂| ≤ LlamI * |t₁ - t₂|`, `0 ≤ βS, βK, βI ≤ βBar`, `|u₁ e| ≤ M`, and
`|zK₂|, |zI₂| ≤ Abar`. -/
theorem abs_clampedOptRate_sub_joint {Abar βS βK βI βBar M LlamI : ℝ}
    (hβS0 : 0 ≤ βS) (hβK0 : 0 ≤ βK) (hβI0 : 0 ≤ βI)
    (hβS : βS ≤ βBar) (hβK : βK ≤ βBar) (hβI : βI ≤ βBar)
    (hA : 0 ≤ Abar) (hM : 0 ≤ M) {lamI : ℝ → ℝ}
    {t₁ t₂ : ℝ} (hlamI : |lamI t₁ - lamI t₂| ≤ LlamI * |t₁ - t₂|) (e : SKIRState)
    {zK₁ zI₁ zK₂ zI₂ : ℝ} (hzK₂ : |zK₂| ≤ Abar) (hzI₂ : |zI₂| ≤ Abar)
    {u₁ u₂ : SKIRState → ℝ} (hu₁ : ∀ s, |u₁ s| ≤ M) :
    |clampedOptRate Abar βS βK βI lamI t₁ e zK₁ zI₁ u₁ -
        clampedOptRate Abar βS βK βI lamI t₂ e zK₂ zI₂ u₂| ≤
      (1 / 2 : ℝ) * LlamI * |t₁ - t₂| +
        2 * βBar * M * (|zK₁ - zK₂| + |zI₁ - zI₂|) +
        4 * βBar * Abar * max (max |u₁ .S - u₂ .S| |u₁ .K - u₂ .K|) |u₁ .I - u₂ .I| := by
  have htime : |clampedOptRate Abar βS βK βI lamI t₁ e zK₁ zI₁ u₁ -
      clampedOptRate Abar βS βK βI lamI t₂ e zK₁ zI₁ u₁| ≤ (1 / 2 : ℝ) * LlamI * |t₁ - t₂| := by
    refine (abs_clampedOptRate_sub_le Abar βS βK βI βS βK βI lamI lamI t₁ t₂ e e
      zK₁ zI₁ zK₁ zI₁ u₁ u₁).trans ?_
    have hL0 : 0 ≤ LlamI * |t₁ - t₂| := (abs_nonneg _).trans hlamI
    cases e
    · simp only [unconstrainedOptRate_S, sub_self, abs_zero]; linarith
    · simp only [unconstrainedOptRate_K, sub_self, abs_zero]; linarith
    · rw [unconstrainedOptRate_I, unconstrainedOptRate_I]
      have hid : (1 / 2 : ℝ) * (lamI t₁ + 1 + βI * zK₁ * (u₁ .I - u₁ .K)) -
          (1 / 2 : ℝ) * (lamI t₂ + 1 + βI * zK₁ * (u₁ .I - u₁ .K)) =
          (1 / 2 : ℝ) * (lamI t₁ - lamI t₂) := by ring
      rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      nlinarith
    · simp only [unconstrainedOptRate_R, sub_self, abs_zero]; linarith
  have hspace := abs_clampedOptRate_sub_le_bounds hβS0 hβK0 hβI0 hβS hβK hβI hA hM lamI t₂ e
    hzK₂ hzI₂ hu₁ (zK₁ := zK₁) (zI₁ := zI₁) (u₂ := u₂)
  linarith [abs_sub_le (clampedOptRate Abar βS βK βI lamI t₁ e zK₁ zI₁ u₁)
    (clampedOptRate Abar βS βK βI lamI t₂ e zK₁ zI₁ u₁)
    (clampedOptRate Abar βS βK βI lamI t₂ e zK₂ zI₂ u₂)]

/-- Summed `(K, I)` aggregate Lipschitz estimate at fixed time `t` and common costate `u`,
yielding the exact constant `3 * βBar * M` (matching `3 * βBar * ((T - t) * L_f(Abar) + cBar)`
when `|u| ≤ (T - t) * L_f(Abar) + cBar`). -/
theorem abs_clampedOptRate_K_add_I_sub_le {Abar βS βK βI βBar M : ℝ}
    (hβK0 : 0 ≤ βK) (hβI0 : 0 ≤ βI) (hβK : βK ≤ βBar) (hβI : βI ≤ βBar)
    (hM : 0 ≤ M) (lamI : ℝ → ℝ) (t : ℝ) (zK₁ zI₁ zK₂ zI₂ : ℝ)
    {u : SKIRState → ℝ} (hu : ∀ s, |u s| ≤ M) :
    |clampedOptRate Abar βS βK βI lamI t .K zK₁ zI₁ u -
        clampedOptRate Abar βS βK βI lamI t .K zK₂ zI₂ u| +
      |clampedOptRate Abar βS βK βI lamI t .I zK₁ zI₁ u -
        clampedOptRate Abar βS βK βI lamI t .I zK₂ zI₂ u| ≤
      3 * βBar * M * (|zK₁ - zK₂| + |zI₁ - zI₂|) := by
  have hβBar : 0 ≤ βBar := hβK0.trans hβK
  have hK := abs_clampedOptRate_sub_K Abar βS βK βI lamI t zK₁ zI₁ zK₂ zI₂ u u
  have hI := abs_clampedOptRate_sub_I Abar βS βK βI lamI t zK₁ zI₁ zK₂ zI₂ u u
  simp only [sub_self, abs_zero, add_zero, mul_zero] at hK hI
  have huKI : |u .K - u .I| ≤ 2 * M := (abs_sub (u .K) (u .I)).trans (by linarith [hu .K, hu .I])
  have huIK : |u .I - u .K| ≤ 2 * M := by rw [abs_sub_comm]; exact huKI
  have hβabsK : |βK| ≤ βBar := by rwa [abs_of_nonneg hβK0]
  have hβabsI : |βI| ≤ βBar := by rwa [abs_of_nonneg hβI0]
  have hK' : |βK| * |u .K - u .I| * |zI₁ - zI₂| ≤ 2 * βBar * M * |zI₁ - zI₂| := by
    calc |βK| * |u .K - u .I| * |zI₁ - zI₂| ≤ βBar * (2 * M) * |zI₁ - zI₂| := by gcongr
      _ = 2 * βBar * M * |zI₁ - zI₂| := by ring
  have hI' : (1 / 2 : ℝ) * |βI| * |u .I - u .K| * |zK₁ - zK₂| ≤ βBar * M * |zK₁ - zK₂| := by
    calc (1 / 2 : ℝ) * |βI| * |u .I - u .K| * |zK₁ - zK₂|
        ≤ (1 / 2 : ℝ) * βBar * (2 * M) * |zK₁ - zK₂| := by gcongr
      _ = βBar * M * |zK₁ - zK₂| := by ring
  have hnnK : 0 ≤ βBar * M * |zK₁ - zK₂| := by positivity
  have hnnI : 0 ≤ βBar * M * |zI₁ - zI₂| := by positivity
  linarith

/-! ## The Graphon Aggregate Fixed-Point Operator `Φ^{(u, p)}` -/

/-- The integrand `(y ↦ clampedOptRate ... (z t).1 y (z t).2 y (u y t) * p y t e)` inside the
aggregate operator `Φ^{(u, p)}`. -/
def aggregateFlowSlice (G : GraphonRumorGame) (u p : I → ℝ → SKIRState → ℝ)
    (e : SKIRState)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) (y : I) : ℝ :=
  clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t e
    ((z t).1 y) ((z t).2 y) (u y t) * p y t e

/-- Defining equality for `aggregateFlowSlice`. -/
theorem aggregateFlowSlice_def (G : GraphonRumorGame) (u p : I → ℝ → SKIRState → ℝ)
    (e : SKIRState)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) (y : I) :
    aggregateFlowSlice G u p e z t y =
      clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t e
        ((z t).1 y) ((z t).2 y) (u y t) * p y t e := rfl

private lemma measurable_clampedOptRate_agent (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u : I → ℝ → SKIRState → ℝ}
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    {t : Icc (0 : ℝ) G.horizon} {zK zI : I → ℝ} (hzK : Measurable zK) (hzI : Measurable zI)
    (e : SKIRState) :
    Measurable (fun y : I ↦
      clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t e
        (zK y) (zI y) (u y t)) := by
  have hβS := hG.2.2.2.2.2.2.1
  have hβK := hG.2.2.2.2.2.2.2.1
  have hβI := hG.2.2.2.2.2.2.2.2.1
  have hunc : Measurable (fun y : I ↦
      unconstrainedOptRate (G.βS y) (G.βK y) (G.βI y) G.lamI t e (zK y) (zI y) (u y t)) := by
    cases e
    · simp only [unconstrainedOptRate_S]
      exact (measurable_const.add
        ((hβS.mul hzK).mul ((hu_meas t t.2 .S).sub (hu_meas t t.2 .K)))).add
        ((hβS.mul hzI).mul ((hu_meas t t.2 .S).sub (hu_meas t t.2 .I)))
    · simp only [unconstrainedOptRate_K]
      exact measurable_const.add ((hβK.mul hzI).mul ((hu_meas t t.2 .K).sub (hu_meas t t.2 .I)))
    · simp only [unconstrainedOptRate_I]
      exact measurable_const.mul (measurable_const.add
        ((hβI.mul hzK).mul ((hu_meas t t.2 .I).sub (hu_meas t t.2 .K))))
    · simp only [unconstrainedOptRate_R]
      exact measurable_const
  exact measurable_const.max (measurable_const.min hunc)

private lemma aeMeasurable_aggregateFlowSlice (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (e : SKIRState)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) :
    AEStronglyMeasurable (aggregateFlowSlice G u p e z t) (volume : Measure I) := by
  have hzK_aem : AEStronglyMeasurable (fun y : I ↦ (z t).1 y) volume :=
    Lp.aestronglyMeasurable (z t).1
  have hzI_aem : AEStronglyMeasurable (fun y : I ↦ (z t).2 y) volume :=
    Lp.aestronglyMeasurable (z t).2
  let mK : I → ℝ := hzK_aem.mk (fun y : I ↦ (z t).1 y)
  let mI : I → ℝ := hzI_aem.mk (fun y : I ↦ (z t).2 y)
  have hmK : Measurable mK := hzK_aem.stronglyMeasurable_mk.measurable
  have hmI : Measurable mI := hzI_aem.stronglyMeasurable_mk.measurable
  have haeK : (fun y : I ↦ (z t).1 y) =ᵐ[volume] mK := hzK_aem.ae_eq_mk
  have haeI : (fun y : I ↦ (z t).2 y) =ᵐ[volume] mI := hzI_aem.ae_eq_mk
  have hmeas_mk : Measurable (fun y : I ↦
      clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t e
        (mK y) (mI y) (u y t) * p y t e) :=
    (measurable_clampedOptRate_agent G hG hu_meas hmK hmI e).mul (hp_meas t t.2 e)
  refine hmeas_mk.aestronglyMeasurable.congr ?_
  filter_upwards [haeK, haeI] with y hyK hyI
  simp only [aggregateFlowSlice, ← hyK, ← hyI]

/-- Square-integrability of `aggregateFlowSlice G u p e z t`. -/
theorem memLp_aggregateFlowSlice (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (e : SKIRState)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) :
    MemLp (aggregateFlowSlice G u p e z t) 2 (volume : Measure I) := by
  refine MemLp.of_bound (aeMeasurable_aggregateFlowSlice G hG hu_meas hp_meas e z t)
    G.controlBound (ae_of_all _ fun y ↦ ?_)
  have hphi := clampedOptRate_mem_Icc hG.2.1 (G.βS y) (G.βK y) (G.βI y) G.lamI t e
    ((z t).1 y) ((z t).2 y) (u y t)
  have hp0 := (hp_simp y t t.2).nonneg e
  have hp1 := (hp_simp y t t.2).le_one e
  change |aggregateFlowSlice G u p e z t y| ≤ G.controlBound
  rw [aggregateFlowSlice_def, abs_of_nonneg (mul_nonneg hphi.1 hp0)]
  exact (mul_le_of_le_one_right hphi.1 hp1).trans hphi.2

/-- The `L²(I)` element representing `y ↦ φ^y(t, e) * p^y(t, e)` before applying the graphon
kernel `graphonKernelCLM G.graphon`. -/
def aggregateFlowLp (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (e : SKIRState)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) : Lp ℝ 2 (volume : Measure I) :=
  (memLp_aggregateFlowSlice G hG hu_meas hp_meas hp_simp e z t).toLp
    (aggregateFlowSlice G u p e z t)

private lemma coeFn_aggregateFlowLp (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (e : SKIRState)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) :
    (aggregateFlowLp G hG hu_meas hp_meas hp_simp e z t : I → ℝ) =ᵐ[volume]
      aggregateFlowSlice G u p e z t :=
  MemLp.coeFn_toLp (memLp_aggregateFlowSlice G hG hu_meas hp_meas hp_simp e z t)

private lemma aggregateFlowLp_ae_mem_Icc (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (e : SKIRState)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) :
    ∀ᵐ y : I,
      aggregateFlowLp G hG hu_meas hp_meas hp_simp e z t y ∈ Icc (0 : ℝ) G.controlBound := by
  filter_upwards [coeFn_aggregateFlowLp G hG hu_meas hp_meas hp_simp e z t] with y hy
  rw [hy]
  have hphi := clampedOptRate_mem_Icc hG.2.1 (G.βS y) (G.βK y) (G.βI y) G.lamI t e
    ((z t).1 y) ((z t).2 y) (u y t)
  have hp0 := (hp_simp y t t.2).nonneg e
  have hp1 := (hp_simp y t t.2).le_one e
  exact ⟨mul_nonneg hphi.1 hp0, (mul_le_of_le_one_right hphi.1 hp1).trans hphi.2⟩

/-- Time continuity of `aggregateFlowLp G hG hu_meas hp_meas hp_simp e z` on
`Icc (0 : ℝ) G.horizon`. -/
theorem continuous_aggregateFlowLp (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (e : SKIRState)
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    Continuous (aggregateFlowLp G hG hu_meas hp_meas hp_simp e z) := by
  let F := aggregateFlowLp G hG hu_meas hp_meas hp_simp e z
  rw [continuous_iff_seqContinuous]
  intro s t hst
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  let s' := s ∘ ns
  have hst' : Tendsto s' atTop (𝓝 t) := hst.comp hns
  have hzK_L2 : Tendsto (fun n ↦ (z (s' n)).1) atTop (𝓝 ((z t).1)) :=
    (continuous_fst.comp z.continuous).continuousAt.tendsto.comp hst'
  have hzI_L2 : Tendsto (fun n ↦ (z (s' n)).2) atTop (𝓝 ((z t).2)) :=
    (continuous_snd.comp z.continuous).continuousAt.tendsto.comp hst'
  have hzK_meas : TendstoInMeasure (volume : Measure I) (fun n y ↦ (z (s' n)).1 y) atTop
      (fun y ↦ (z t).1 y) :=
    tendstoInMeasure_of_tendsto_Lp hzK_L2
  have hzI_meas : TendstoInMeasure (volume : Measure I) (fun n y ↦ (z (s' n)).2 y) atTop
      (fun y ↦ (z t).2 y) :=
    tendstoInMeasure_of_tendsto_Lp hzI_L2
  obtain ⟨m₁, hm₁, hK_ae⟩ := hzK_meas.exists_seq_tendsto_ae
  obtain ⟨m₂, hm₂, hI_ae⟩ := (hzI_meas.comp hm₁.tendsto_atTop).exists_seq_tendsto_ae
  let m := m₁ ∘ m₂
  have hm : StrictMono m := hm₁.comp hm₂
  have hK_ae' : ∀ᵐ y : I, Tendsto (fun n ↦ (z (s' (m n))).1 y) atTop (𝓝 ((z t).1 y)) :=
    hK_ae.mono fun y hy ↦ hy.comp hm₂.tendsto_atTop
  have hI_ae' : ∀ᵐ y : I, Tendsto (fun n ↦ (z (s' (m n))).2 y) atTop (𝓝 ((z t).2 y)) := hI_ae
  have hsm_tend : Tendsto (fun n ↦ (s' (m n) : ℝ)) atTop (𝓝 (t : ℝ)) :=
    (continuous_subtype_val.continuousAt.tendsto.comp (hst'.comp hm.tendsto_atTop))
  have hslice_ae : ∀ᵐ y : I,
      Tendsto (fun n ↦ aggregateFlowSlice G u p e z (s' (m n)) y) atTop
        (𝓝 (aggregateFlowSlice G u p e z t y)) := by
    filter_upwards [hK_ae', hI_ae'] with y hyK hyI
    have hu_y : ∀ e', Tendsto (fun n ↦ u y (s' (m n)) e') atTop (𝓝 (u y t e')) := fun e' ↦
      ((hu_cont y e').continuousWithinAt t.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsm_tend
          (Eventually.of_forall fun n ↦ (s' (m n)).2))
    have hlamI_y : Tendsto (fun n ↦ G.lamI (s' (m n))) atTop (𝓝 (G.lamI t)) :=
      (hG.2.2.1.continuousWithinAt t.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsm_tend
          (Eventually.of_forall fun n ↦ (s' (m n)).2))
    have hp_y : Tendsto (fun n ↦ p y (s' (m n)) e) atTop (𝓝 (p y t e)) :=
      ((hp_cont y e).continuousWithinAt t.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsm_tend
          (Eventually.of_forall fun n ↦ (s' (m n)).2))
    have hunc_y : Tendsto (fun n ↦ unconstrainedOptRate (G.βS y) (G.βK y) (G.βI y) G.lamI
        (s' (m n)) e ((z (s' (m n))).1 y) ((z (s' (m n))).2 y) (u y (s' (m n)))) atTop
        (𝓝 (unconstrainedOptRate (G.βS y) (G.βK y) (G.βI y) G.lamI t e
          ((z t).1 y) ((z t).2 y) (u y t))) := by
      cases e
      · simp only [unconstrainedOptRate_S]
        exact (tendsto_const_nhds.add ((tendsto_const_nhds.mul hyK).mul
          ((hu_y .S).sub (hu_y .K)))).add ((tendsto_const_nhds.mul hyI).mul
            ((hu_y .S).sub (hu_y .I)))
      · simp only [unconstrainedOptRate_K]
        exact tendsto_const_nhds.add ((tendsto_const_nhds.mul hyI).mul ((hu_y .K).sub (hu_y .I)))
      · simp only [unconstrainedOptRate_I]
        exact tendsto_const_nhds.mul ((hlamI_y.add tendsto_const_nhds).add
          ((tendsto_const_nhds.mul hyK).mul ((hu_y .I).sub (hu_y .K))))
      · simp only [unconstrainedOptRate_R]
        exact tendsto_const_nhds
    have hcl_y : Tendsto (fun n ↦ clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI
        (s' (m n)) e ((z (s' (m n))).1 y) ((z (s' (m n))).2 y) (u y (s' (m n)))) atTop
        (𝓝 (clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t e
          ((z t).1 y) ((z t).2 y) (u y t))) :=
      (continuous_const.max (continuous_const.min continuous_id)).continuousAt.tendsto.comp hunc_y
    exact hcl_y.mul hp_y
  have hsq_tend : Tendsto (fun n ↦ ∫ y : I,
      (aggregateFlowSlice G u p e z (s' (m n)) y - aggregateFlowSlice G u p e z t y) ^ 2)
      atTop (𝓝 0) := by
    have hz_int : ∫ _ : I, (0 : ℝ) = 0 := by simp
    rw [← hz_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * G.controlBound) ^ 2)
      (fun n ↦ (((aeMeasurable_aggregateFlowSlice G hG hu_meas hp_meas e z (s' (m n))).sub
        (aeMeasurable_aggregateFlowSlice G hG hu_meas hp_meas e z t)).pow 2))
      (integrable_const _) (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
    · have h1 := clampedOptRate_mem_Icc hG.2.1 (G.βS y) (G.βK y) (G.βI y) G.lamI (s' (m n)) e
        ((z (s' (m n))).1 y) ((z (s' (m n))).2 y) (u y (s' (m n)))
      have h2 := clampedOptRate_mem_Icc hG.2.1 (G.βS y) (G.βK y) (G.βI y) G.lamI t e
        ((z t).1 y) ((z t).2 y) (u y t)
      have hp1 := hp_simp y (s' (m n)) (s' (m n)).2
      have hp2 := hp_simp y t t.2
      have ha : |aggregateFlowSlice G u p e z (s' (m n)) y| ≤ G.controlBound := by
        rw [aggregateFlowSlice_def, abs_of_nonneg (mul_nonneg h1.1 (hp1.nonneg e))]
        exact (mul_le_of_le_one_right h1.1 (hp1.le_one e)).trans h1.2
      have hb : |aggregateFlowSlice G u p e z t y| ≤ G.controlBound := by
        rw [aggregateFlowSlice_def, abs_of_nonneg (mul_nonneg h2.1 (hp2.nonneg e))]
        exact (mul_le_of_le_one_right h2.1 (hp2.le_one e)).trans h2.2
      have hsub : |aggregateFlowSlice G u p e z (s' (m n)) y -
          aggregateFlowSlice G u p e z t y| ≤ 2 * G.controlBound :=
        (abs_sub _ _).trans (by linarith)
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (aggregateFlowSlice G u p e z (s' (m n)) y -
        aggregateFlowSlice G u p e z t y)]) hsub
    · filter_upwards [hslice_ae] with y hy
      have hsub := hy.sub (tendsto_const_nhds (x := aggregateFlowSlice G u p e z t y))
      simpa using hsub.pow 2
  refine ⟨m, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_sq : ∀ n : ℕ, ‖F (s' (m n)) - F t‖ ^ 2 =
      ∫ y : I, (aggregateFlowSlice G u p e z (s' (m n)) y -
        aggregateFlowSlice G u p e z t y) ^ 2 := fun n ↦ by
    rw [← real_inner_self_eq_norm_sq (F (s' (m n)) - F t), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F (s' (m n))) (F t),
      coeFn_aggregateFlowLp G hG hu_meas hp_meas hp_simp e z (s' (m n)),
      coeFn_aggregateFlowLp G hG hu_meas hp_meas hp_simp e z t]
      with y hsub h1 h2
    change inner ℝ ((F (s' (m n)) - F t) y) ((F (s' (m n)) - F t) y) = _
    rw [hsub, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (∫ y : I,
      (aggregateFlowSlice G u p e z (s' (m n)) y - aggregateFlowSlice G u p e z t y) ^ 2))
      atTop (𝓝 0) :=
    (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend).trans_eq (by simp)
  refine hsqrt.congr fun n ↦ ?_
  change Real.sqrt _ = ‖F (s' (m n)) - F t‖
  rw [← hnorm_sq n, Real.sqrt_sq (norm_nonneg _)]

/-- The graphon aggregate fixed-point map `Φ^{(u, p)}` on
`C(Icc 0 G.horizon, Lp ℝ 2 volume × Lp ℝ 2 volume)`.
Its first component represents the `K`-compartment aggregate `Z_{t, K}` (integrating
`W(x, y) φ^y(t, K) p^y(t, K)`) and its second component represents the `I`-compartment aggregate
`Z_{t, I}` (integrating `W(x, y) φ^y(t, I) p^y(t, I)`), matching `((z t).1, (z t).2)`. -/
def aggregateMap (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) where
  toFun t :=
    (graphonKernelCLM G.graphon (aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z t),
     graphonKernelCLM G.graphon (aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z t))
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (graphonKernelCLM G.graphon).continuous.comp
        (continuous_aggregateFlowLp G hG hu_cont hp_cont hu_meas hp_meas hp_simp .K z)
    · exact (graphonKernelCLM G.graphon).continuous.comp
        (continuous_aggregateFlowLp G hG hu_cont hp_cont hu_meas hp_meas hp_simp .I z)

/-- Defining equality for `aggregateMap` at time `t`. -/
@[simp]
theorem aggregateMap_apply (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) :
    aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z t =
      (graphonKernelCLM G.graphon (aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z t),
       graphonKernelCLM G.graphon (aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z t)) := rfl

/-- Almost-everywhere integral formula for both components of `aggregateMap` at time `t`. -/
theorem ae_coeFn_aggregateMap (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)))
    (t : Icc (0 : ℝ) G.horizon) :
    ((aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z t).1 : I → ℝ) =ᵐ[volume]
        (fun x : I ↦ ∫ y : I, G.graphon x y *
          clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
            ((z t).1 y) ((z t).2 y) (u y t) * p y t .K) ∧
      ((aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z t).2 : I → ℝ) =ᵐ[volume]
        (fun x : I ↦ ∫ y : I, G.graphon x y *
          clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
            ((z t).1 y) ((z t).2 y) (u y t) * p y t .I) := by
  have hcomp : ∀ e : SKIRState,
      ((graphonKernelCLM G.graphon (aggregateFlowLp G hG hu_meas hp_meas hp_simp e z t) :
          Lp ℝ 2 (volume : Measure I)) : I → ℝ) =ᵐ[volume]
        fun x : I ↦ ∫ y : I, G.graphon x y *
          clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t e
            ((z t).1 y) ((z t).2 y) (u y t) * p y t e := fun e ↦ by
    filter_upwards [coeFn_graphonKernelCLM G.graphon
        (aggregateFlowLp G hG hu_meas hp_meas hp_simp e z t)] with x hx
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_aggregateFlowLp G hG hu_meas hp_meas hp_simp e z t] with y hy
    rw [hy, aggregateFlowSlice_def, mul_assoc]
  exact ⟨hcomp .K, hcomp .I⟩

/-- Self-mapping property `Φ^{(u, p)}(Z) ∈ nonnegAggregateBoxSet G.horizon G.controlBound`. -/
theorem aggregateMap_mem_nonnegAggregateBoxSet (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z ∈
      nonnegAggregateBoxSet G.horizon G.controlBound := fun t ↦
  ⟨ae_mem_Icc_graphonKernelCLM G.graphon
      (aggregateFlowLp_ae_mem_Icc G hG hu_meas hp_meas hp_simp .K z t),
   ae_mem_Icc_graphonKernelCLM G.graphon
      (aggregateFlowLp_ae_mem_Icc G hG hu_meas hp_meas hp_simp .I z t)⟩

/-- Self-mapping property `Φ^{(u, p)}(Z) ∈ aggregateBoxSet G.horizon G.controlBound`. -/
theorem aggregateMap_mem_aggregateBoxSet (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z ∈
      aggregateBoxSet G.horizon G.controlBound :=
  nonnegAggregateBoxSet_subset_aggregateBoxSet G.horizon G.controlBound
    (aggregateMap_mem_nonnegAggregateBoxSet G hG hu_cont hp_cont hu_meas hp_meas hp_simp z)

/-! ## Contraction Estimate, Banach Fixed Point, and Continuous Dependence -/

/-- General `aggregateDist`-Lipschitz estimate (Eq. `(10)` corrected for arbitrary costate bound
`|u y t e| ≤ M`):
`aggregateDist G.horizon (Φ^{(u, p)} z₁) (Φ^{(u, p)} z₂) ≤ 3 * βBar * M * aggregateDist ... z₁ z₂`.
-/
theorem aggregateDist_aggregateMap_le (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {βBar M : ℝ} (hβBar : 0 ≤ βBar) (hM : 0 ≤ M)
    (hβK : ∀ y, G.βK y ≤ βBar) (hβI : ∀ y, G.βI y ≤ βBar)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (hu_bound : ∀ y, ∀ t ∈ Icc 0 G.horizon, ∀ e, |u y t e| ≤ M)
    (z₁ z₂ : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateDist G.horizon
        (aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z₁)
        (aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z₂) ≤
      3 * βBar * M * aggregateDist G.horizon z₁ z₂ := by
  let Φ := aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp
  rw [aggregateDist_def, aggregateNorm_le_iff hG.1.le]
  intro t
  have hae_sub : (fun x : I ↦ |((Φ z₁ - Φ z₂) t).1 x| + |((Φ z₁ - Φ z₂) t).2 x|) =ᵐ[volume]
      fun x : I ↦ |((Φ z₁ t).1 - (Φ z₂ t).1) x| + |((Φ z₁ t).2 - (Φ z₂ t).2) x| := by
    filter_upwards with x
    rfl
  rw [integral_congr_ae hae_sub]
  have hint_K : Integrable (fun x : I ↦ |((Φ z₁ t).1 - (Φ z₂ t).1) x|) volume := by
    refine (Lp.memLp ((Φ z₁ t).1 - (Φ z₂ t).1)).integrable one_le_two |>.abs
  have hint_I : Integrable (fun x : I ↦ |((Φ z₁ t).2 - (Φ z₂ t).2) x|) volume := by
    refine (Lp.memLp ((Φ z₁ t).2 - (Φ z₂ t).2)).integrable one_le_two |>.abs
  rw [integral_add hint_K hint_I]
  have hL1_K : ∫ x : I, |((Φ z₁ t).1 - (Φ z₂ t).1) x| ≤
      ∫ y : I, |(aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₁ t -
        aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₂ t) y| := by
    have heq : (Φ z₁ t).1 - (Φ z₂ t).1 = graphonKernelCLM G.graphon
        (aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₁ t -
          aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₂ t) := by
      rw [map_sub]; rfl
    rw [heq]
    exact integral_abs_graphonKernelCLM_le G.graphon _
  have hL1_I : ∫ x : I, |((Φ z₁ t).2 - (Φ z₂ t).2) x| ≤
      ∫ y : I, |(aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₁ t -
        aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₂ t) y| := by
    have heq : (Φ z₁ t).2 - (Φ z₂ t).2 = graphonKernelCLM G.graphon
        (aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₁ t -
          aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₂ t) := by
      rw [map_sub]; rfl
    rw [heq]
    exact integral_abs_graphonKernelCLM_le G.graphon _
  have hae_diff_K : (fun y : I ↦ |(aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₁ t -
      aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₂ t) y|) =ᵐ[volume]
      fun y : I ↦ |aggregateFlowSlice G u p .K z₁ t y - aggregateFlowSlice G u p .K z₂ t y| := by
    filter_upwards [Lp.coeFn_sub (aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₁ t)
        (aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₂ t),
      coeFn_aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₁ t,
      coeFn_aggregateFlowLp G hG hu_meas hp_meas hp_simp .K z₂ t]
      with y hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hae_diff_I : (fun y : I ↦ |(aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₁ t -
      aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₂ t) y|) =ᵐ[volume]
      fun y : I ↦ |aggregateFlowSlice G u p .I z₁ t y - aggregateFlowSlice G u p .I z₂ t y| := by
    filter_upwards [Lp.coeFn_sub (aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₁ t)
        (aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₂ t),
      coeFn_aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₁ t,
      coeFn_aggregateFlowLp G hG hu_meas hp_meas hp_simp .I z₂ t]
      with y hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  have hint_sK : Integrable (fun y : I ↦
      |aggregateFlowSlice G u p .K z₁ t y - aggregateFlowSlice G u p .K z₂ t y|) volume :=
    ((memLp_aggregateFlowSlice G hG hu_meas hp_meas hp_simp .K z₁ t).integrable one_le_two |>.sub
      ((memLp_aggregateFlowSlice G hG hu_meas hp_meas hp_simp .K z₂ t).integrable one_le_two)).abs
  have hint_sI : Integrable (fun y : I ↦
      |aggregateFlowSlice G u p .I z₁ t y - aggregateFlowSlice G u p .I z₂ t y|) volume :=
    ((memLp_aggregateFlowSlice G hG hu_meas hp_meas hp_simp .I z₁ t).integrable one_le_two |>.sub
      ((memLp_aggregateFlowSlice G hG hu_meas hp_meas hp_simp .I z₂ t).integrable one_le_two)).abs
  have hint_z : Integrable (fun y : I ↦ |(z₁ t).1 y - (z₂ t).1 y| + |(z₁ t).2 y - (z₂ t).2 y|)
      volume := by
    have h1 : Integrable (fun y : I ↦ |(z₁ t).1 y - (z₂ t).1 y|) volume :=
      ((Lp.memLp ((z₁ t).1 - (z₂ t).1)).integrable one_le_two).abs.congr (by
        filter_upwards [Lp.coeFn_sub (z₁ t).1 (z₂ t).1] with y hy; rw [hy, Pi.sub_apply])
    have h2 : Integrable (fun y : I ↦ |(z₁ t).2 y - (z₂ t).2 y|) volume :=
      ((Lp.memLp ((z₁ t).2 - (z₂ t).2)).integrable one_le_two).abs.congr (by
        filter_upwards [Lp.coeFn_sub (z₁ t).2 (z₂ t).2] with y hy; rw [hy, Pi.sub_apply])
    exact h1.add h2
  have hpt : ∀ y : I,
      |aggregateFlowSlice G u p .K z₁ t y - aggregateFlowSlice G u p .K z₂ t y| +
        |aggregateFlowSlice G u p .I z₁ t y - aggregateFlowSlice G u p .I z₂ t y| ≤
      3 * βBar * M * (|(z₁ t).1 y - (z₂ t).1 y| + |(z₁ t).2 y - (z₂ t).2 y|) := fun y ↦ by
    have hpyK : 0 ≤ p y t .K ∧ p y t .K ≤ 1 :=
      ⟨(hp_simp y t t.2).nonneg .K, (hp_simp y t t.2).le_one .K⟩
    have hpyI : 0 ≤ p y t .I ∧ p y t .I ≤ 1 :=
      ⟨(hp_simp y t t.2).nonneg .I, (hp_simp y t t.2).le_one .I⟩
    have hsK : |aggregateFlowSlice G u p .K z₁ t y - aggregateFlowSlice G u p .K z₂ t y| ≤
        |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
            ((z₁ t).1 y) ((z₁ t).2 y) (u y t) -
          clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
            ((z₂ t).1 y) ((z₂ t).2 y) (u y t)| := by
      rw [aggregateFlowSlice_def, aggregateFlowSlice_def, ← sub_mul, abs_mul,
        abs_of_nonneg hpyK.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hpyK.2
    have hsI : |aggregateFlowSlice G u p .I z₁ t y - aggregateFlowSlice G u p .I z₂ t y| ≤
        |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
            ((z₁ t).1 y) ((z₁ t).2 y) (u y t) -
          clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
            ((z₂ t).1 y) ((z₂ t).2 y) (u y t)| := by
      rw [aggregateFlowSlice_def, aggregateFlowSlice_def, ← sub_mul, abs_mul,
        abs_of_nonneg hpyI.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hpyI.2
    have hKI := abs_clampedOptRate_K_add_I_sub_le (Abar := G.controlBound)
      (βS := G.βS y) (hG.2.2.2.2.1 y).2.1 (hG.2.2.2.2.1 y).2.2.1 (hβK y) (hβI y) hM
      G.lamI t ((z₁ t).1 y) ((z₁ t).2 y) ((z₂ t).1 y) ((z₂ t).2 y) (hu_bound y t t.2)
    exact (add_le_add hsK hsI).trans hKI
  have hae_z : (fun y : I ↦ |(z₁ t).1 y - (z₂ t).1 y| + |(z₁ t).2 y - (z₂ t).2 y|) =ᵐ[volume]
      fun y : I ↦ |((z₁ - z₂) t).1 y| + |((z₁ - z₂) t).2 y| := by
    filter_upwards [Lp.coeFn_sub (z₁ t).1 (z₂ t).1, Lp.coeFn_sub (z₁ t).2 (z₂ t).2]
      with y h1 h2
    change |(z₁ t).1 y - (z₂ t).1 y| + |(z₁ t).2 y - (z₂ t).2 y| =
      |((z₁ t).1 - (z₂ t).1) y| + |((z₁ t).2 - (z₂ t).2) y|
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply]
  calc (∫ x : I, |((Φ z₁ t).1 - (Φ z₂ t).1) x|) + ∫ x : I, |((Φ z₁ t).2 - (Φ z₂ t).2) x|
      ≤ (∫ y : I, |aggregateFlowSlice G u p .K z₁ t y - aggregateFlowSlice G u p .K z₂ t y|) +
          ∫ y : I, |aggregateFlowSlice G u p .I z₁ t y - aggregateFlowSlice G u p .I z₂ t y| :=
        add_le_add (hL1_K.trans_eq (integral_congr_ae hae_diff_K))
          (hL1_I.trans_eq (integral_congr_ae hae_diff_I))
    _ = ∫ y : I, (|aggregateFlowSlice G u p .K z₁ t y - aggregateFlowSlice G u p .K z₂ t y| +
          |aggregateFlowSlice G u p .I z₁ t y - aggregateFlowSlice G u p .I z₂ t y|) :=
        (integral_add hint_sK hint_sI).symm
    _ ≤ ∫ y : I, (3 * βBar * M * (|(z₁ t).1 y - (z₂ t).1 y| + |(z₁ t).2 y - (z₂ t).2 y|)) :=
        integral_mono (hint_sK.add hint_sI) (hint_z.const_mul _) hpt
    _ = 3 * βBar * M * ∫ y : I, (|(z₁ t).1 y - (z₂ t).1 y| + |(z₁ t).2 y - (z₂ t).2 y|) :=
        integral_const_mul _ _
    _ = 3 * βBar * M * ∫ y : I, (|((z₁ - z₂) t).1 y| + |((z₁ - z₂) t).2 y|) := by
        rw [integral_congr_ae hae_z]
    _ ≤ 3 * βBar * M * aggregateDist G.horizon z₁ z₂ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [aggregateDist_def]
        exact integral_abs_add_le_aggregateNorm (z₁ - z₂) t

/-- Bundled operator `aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp` acting on
`NonnegAggregateSpace G.horizon G.controlBound`. -/
def aggregateMapSpace (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (z : NonnegAggregateSpace G.horizon G.controlBound) :
    NonnegAggregateSpace G.horizon G.controlBound :=
  ⟨aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z.toContinuousMap,
   aggregateMap_mem_nonnegAggregateBoxSet G hG hu_cont hp_cont hu_meas hp_meas hp_simp
    z.toContinuousMap⟩

/-- Contraction witness `ContractingWith` for `aggregateMapSpace` on
`NonnegAggregateSpace G.horizon G.controlBound` when `3 * βBar * M < 1`. -/
theorem contractingWith_aggregateMapSpace (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {βBar M : ℝ} (hβBar : 0 ≤ βBar) (hM : 0 ≤ M)
    (hβK : ∀ y, G.βK y ≤ βBar) (hβI : ∀ y, G.βI y ≤ βBar)
    (hcontr : 3 * βBar * M < 1)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (hu_bound : ∀ y, ∀ t ∈ Icc 0 G.horizon, ∀ e, |u y t e| ≤ M) :
    @ContractingWith (NonnegAggregateSpace G.horizon G.controlBound)
      (@MetricSpace.toEMetricSpace _ (NonnegAggregateSpace.instMetricSpace hG.1.le))
      (⟨3 * βBar * M, by positivity⟩ : ℝ≥0)
      (aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp) := by
  let instM : MetricSpace (NonnegAggregateSpace G.horizon G.controlBound) :=
    NonnegAggregateSpace.instMetricSpace hG.1.le
  refine ⟨NNReal.coe_lt_coe.mp hcontr, ?_⟩
  refine @LipschitzWith.of_dist_le_mul (NonnegAggregateSpace G.horizon G.controlBound)
    (NonnegAggregateSpace G.horizon G.controlBound)
    instM.toPseudoMetricSpace instM.toPseudoMetricSpace
    (⟨3 * βBar * M, by positivity⟩ : ℝ≥0)
    (aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp) fun z₁ z₂ ↦ ?_
  change aggregateDist G.horizon
      (aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z₁.toContinuousMap)
      (aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z₂.toContinuousMap) ≤
    3 * βBar * M * aggregateDist G.horizon z₁.toContinuousMap z₂.toContinuousMap
  exact aggregateDist_aggregateMap_le G hG hβBar hM hβK hβI hu_cont hp_cont hu_meas hp_meas
    hp_simp hu_bound z₁.toContinuousMap z₂.toContinuousMap

/-- Existence and uniqueness of the fixed point `Ẑ^{(u, p)} ∈ nonnegAggregateBoxSet` of
`aggregateMap` when `3 * βBar * M < 1` and `|u| ≤ M`. -/
theorem existsUnique_fixedPoint_aggregateMap (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {βBar M : ℝ} (hβBar : 0 ≤ βBar) (hM : 0 ≤ M)
    (hβK : ∀ y, G.βK y ≤ βBar) (hβI : ∀ y, G.βI y ≤ βBar)
    (hcontr : 3 * βBar * M < 1)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (hu_bound : ∀ y, ∀ t ∈ Icc 0 G.horizon, ∀ e, |u y t e| ≤ M) :
    ∃! z : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)),
      z ∈ nonnegAggregateBoxSet G.horizon G.controlBound ∧
        aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z = z := by
  let instM : MetricSpace (NonnegAggregateSpace G.horizon G.controlBound) :=
    NonnegAggregateSpace.instMetricSpace hG.1.le
  let instEM : EMetricSpace (NonnegAggregateSpace G.horizon G.controlBound) :=
    instM.toEMetricSpace
  have hcomplete :
      @CompleteSpace (NonnegAggregateSpace G.horizon G.controlBound)
        instEM.toUniformSpace :=
    NonnegAggregateSpace.completeSpace hG.1.le hG.2.1
  have hc := contractingWith_aggregateMapSpace G hG hβBar hM hβK hβI hcontr hu_cont hp_cont
    hu_meas hp_meas hp_simp hu_bound
  let z0 : NonnegAggregateSpace G.horizon G.controlBound :=
    ⟨0, zero_mem_nonnegAggregateBoxSet G.horizon hG.2.1⟩
  have hz0_edist : @edist (NonnegAggregateSpace G.horizon G.controlBound)
      instEM.toEDist z0
      (aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp z0) ≠ ⊤ :=
    @edist_ne_top (NonnegAggregateSpace G.horizon G.controlBound) instM.toPseudoMetricSpace
      z0 (aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp z0)
  let zStar := @ContractingWith.efixedPoint (NonnegAggregateSpace G.horizon G.controlBound)
    instEM (⟨3 * βBar * M, by positivity⟩ : ℝ≥0)
    (aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp) hcomplete hc z0 hz0_edist
  have hzStar_fix :
      aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp zStar = zStar :=
    @ContractingWith.efixedPoint_isFixedPt (NonnegAggregateSpace G.horizon G.controlBound)
      instEM (⟨3 * βBar * M, by positivity⟩ : ℝ≥0)
      (aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp) hcomplete hc z0 hz0_edist
  refine ⟨zStar.toContinuousMap, ⟨zStar.mem_box, congrArg NonnegAggregateSpace.toContinuousMap
    hzStar_fix⟩, fun z' ⟨hz'_box, hz'_fix⟩ ↦ ?_⟩
  let z'' : NonnegAggregateSpace G.horizon G.controlBound := ⟨z', hz'_box⟩
  have hz''_fix :
      Function.IsFixedPt (aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp) z'' := by
    ext : 1; exact hz'_fix
  have hz''_edist : @edist (NonnegAggregateSpace G.horizon G.controlBound)
      instEM.toEDist zStar z'' ≠ ⊤ :=
    @edist_ne_top (NonnegAggregateSpace G.horizon G.controlBound) instM.toPseudoMetricSpace
      zStar z''
  have hzStar_fix_pt :
      Function.IsFixedPt (aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp) zStar :=
    hzStar_fix
  have huniq : zStar = z'' :=
    (@ContractingWith.eq_or_edist_eq_top_of_fixedPoints
      (NonnegAggregateSpace G.horizon G.controlBound) instEM
      (⟨3 * βBar * M, by positivity⟩ : ℝ≥0)
      (aggregateMapSpace G hG hu_cont hp_cont hu_meas hp_meas hp_simp)
      hc zStar z'' hzStar_fix_pt hz''_fix).resolve_right hz''_edist
  exact (congrArg NonnegAggregateSpace.toContinuousMap huniq).symm

/-- Continuous dependence (Eq. `(11)` in Appendix `\label{app:exproofdetail}`): if `z₁` and `z₂`
are fixed points of `aggregateMap` for `(u₁, p₁)` and `(u₂, p₂)` respectively (with `|u₁| ≤ M`
and contraction constant `K = 3 * βBar * M < 1`), then `aggregateDist G.horizon z₁ z₂` is
quantitatively controlled by the `sup_t ∫_I |u₁ - u₂|` and `sup_t ∫_I |p₁ - p₂|` norms. -/
theorem aggregateDist_fixedPoint_le (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {βBar M : ℝ} (hβBar : 0 ≤ βBar) (hM : 0 ≤ M)
    (hβK : ∀ y, G.βK y ≤ βBar) (hβI : ∀ y, G.βI y ≤ βBar)
    (hcontr : 3 * βBar * M < 1)
    {u₁ u₂ p₁ p₂ : I → ℝ → SKIRState → ℝ}
    (hu₁_cont : ∀ y e, ContinuousOn (fun t ↦ u₁ y t e) (Icc 0 G.horizon))
    (hp₁_cont : ∀ y e, ContinuousOn (fun t ↦ p₁ y t e) (Icc 0 G.horizon))
    (hu₁_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u₁ y t e))
    (hp₁_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p₁ y t e))
    (hp₁_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p₁ y t))
    (hu₁_bound : ∀ y, ∀ t ∈ Icc 0 G.horizon, ∀ e, |u₁ y t e| ≤ M)
    (hu₂_cont : ∀ y e, ContinuousOn (fun t ↦ u₂ y t e) (Icc 0 G.horizon))
    (hp₂_cont : ∀ y e, ContinuousOn (fun t ↦ p₂ y t e) (Icc 0 G.horizon))
    (hu₂_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u₂ y t e))
    (hp₂_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p₂ y t e))
    (hp₂_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p₂ y t))
    {z₁ z₂ : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))}
    (hz₁_fix : aggregateMap G hG hu₁_cont hp₁_cont hu₁_meas hp₁_meas hp₁_simp z₁ = z₁)
    (hz₂_box : z₂ ∈ nonnegAggregateBoxSet G.horizon G.controlBound)
    (hz₂_fix : aggregateMap G hG hu₂_cont hp₂_cont hu₂_meas hp₂_meas hp₂_simp z₂ = z₂)
    {DU DP : ℝ}
    (hDU : ∀ t ∈ Icc 0 G.horizon,
      ∫ y : I, (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|) ≤ DU)
    (hDP : ∀ t ∈ Icc 0 G.horizon,
      ∫ y : I, (|p₁ y t .K - p₂ y t .K| + |p₁ y t .I - p₂ y t .I|) ≤ DP)
    (hDU_int : ∀ t ∈ Icc 0 G.horizon,
      Integrable (fun y : I ↦ |u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|) volume)
    (hDP_int : ∀ t ∈ Icc 0 G.horizon,
      Integrable (fun y : I ↦ |p₁ y t .K - p₂ y t .K| + |p₁ y t .I - p₂ y t .I|) volume) :
    aggregateDist G.horizon z₁ z₂ ≤
      ((3 / 2 : ℝ) * βBar * G.controlBound * DU + G.controlBound * DP) / (1 - 3 * βBar * M) := by
  let Φ₁ := aggregateMap G hG hu₁_cont hp₁_cont hu₁_meas hp₁_meas hp₁_simp
  let Φ₂ := aggregateMap G hG hu₂_cont hp₂_cont hu₂_meas hp₂_meas hp₂_simp
  have h1m : 0 < 1 - 3 * βBar * M := sub_pos.mpr hcontr
  have htri : aggregateDist G.horizon z₁ z₂ ≤
      3 * βBar * M * aggregateDist G.horizon z₁ z₂ + aggregateDist G.horizon (Φ₁ z₂) (Φ₂ z₂) := by
    calc aggregateDist G.horizon z₁ z₂
        = aggregateDist G.horizon (Φ₁ z₁) (Φ₂ z₂) := by
            have h1 : Φ₁ z₁ = z₁ := hz₁_fix
            have h2 : Φ₂ z₂ = z₂ := hz₂_fix
            rw [h1, h2]
      _ ≤ aggregateDist G.horizon (Φ₁ z₁) (Φ₁ z₂) + aggregateDist G.horizon (Φ₁ z₂) (Φ₂ z₂) :=
          aggregateDist_triangle hG.1.le (Φ₁ z₁) (Φ₁ z₂) (Φ₂ z₂)
      _ ≤ 3 * βBar * M * aggregateDist G.horizon z₁ z₂ +
            aggregateDist G.horizon (Φ₁ z₂) (Φ₂ z₂) := by
          have hc := aggregateDist_aggregateMap_le G hG hβBar hM hβK hβI hu₁_cont hp₁_cont
            hu₁_meas hp₁_meas hp₁_simp hu₁_bound z₁ z₂
          exact add_le_add_left hc _
  have hcross : aggregateDist G.horizon (Φ₁ z₂) (Φ₂ z₂) ≤
      (3 / 2 : ℝ) * βBar * G.controlBound * DU + G.controlBound * DP := by
    rw [aggregateDist_def, aggregateNorm_le_iff hG.1.le]
    intro t
    have hae_sub : (fun x : I ↦ |((Φ₁ z₂ - Φ₂ z₂) t).1 x| + |((Φ₁ z₂ - Φ₂ z₂) t).2 x|) =ᵐ[volume]
        fun x : I ↦ |((Φ₁ z₂ t).1 - (Φ₂ z₂ t).1) x| + |((Φ₁ z₂ t).2 - (Φ₂ z₂ t).2) x| := by
      filter_upwards with x; rfl
    rw [integral_congr_ae hae_sub]
    have hint_K : Integrable (fun x : I ↦ |((Φ₁ z₂ t).1 - (Φ₂ z₂ t).1) x|) volume :=
      ((Lp.memLp ((Φ₁ z₂ t).1 - (Φ₂ z₂ t).1)).integrable one_le_two).abs
    have hint_I : Integrable (fun x : I ↦ |((Φ₁ z₂ t).2 - (Φ₂ z₂ t).2) x|) volume :=
      ((Lp.memLp ((Φ₁ z₂ t).2 - (Φ₂ z₂ t).2)).integrable one_le_two).abs
    rw [integral_add hint_K hint_I]
    have hL1_K : ∫ x : I, |((Φ₁ z₂ t).1 - (Φ₂ z₂ t).1) x| ≤
        ∫ y : I, |(aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .K z₂ t -
          aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .K z₂ t) y| := by
      have heq : (Φ₁ z₂ t).1 - (Φ₂ z₂ t).1 = graphonKernelCLM G.graphon
          (aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .K z₂ t -
            aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .K z₂ t) := by
        rw [map_sub]; rfl
      rw [heq]
      exact integral_abs_graphonKernelCLM_le G.graphon _
    have hL1_I : ∫ x : I, |((Φ₁ z₂ t).2 - (Φ₂ z₂ t).2) x| ≤
        ∫ y : I, |(aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .I z₂ t -
          aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .I z₂ t) y| := by
      have heq : (Φ₁ z₂ t).2 - (Φ₂ z₂ t).2 = graphonKernelCLM G.graphon
          (aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .I z₂ t -
            aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .I z₂ t) := by
        rw [map_sub]; rfl
      rw [heq]
      exact integral_abs_graphonKernelCLM_le G.graphon _
    have hae_diff_K : (fun y : I ↦ |(aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .K z₂ t -
        aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .K z₂ t) y|) =ᵐ[volume]
        fun y : I ↦ |aggregateFlowSlice G u₁ p₁ .K z₂ t y -
          aggregateFlowSlice G u₂ p₂ .K z₂ t y| := by
      filter_upwards [Lp.coeFn_sub (aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .K z₂ t)
          (aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .K z₂ t),
        coeFn_aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .K z₂ t,
        coeFn_aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .K z₂ t]
        with y hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hae_diff_I : (fun y : I ↦ |(aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .I z₂ t -
        aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .I z₂ t) y|) =ᵐ[volume]
        fun y : I ↦ |aggregateFlowSlice G u₁ p₁ .I z₂ t y -
          aggregateFlowSlice G u₂ p₂ .I z₂ t y| := by
      filter_upwards [Lp.coeFn_sub (aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .I z₂ t)
          (aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .I z₂ t),
        coeFn_aggregateFlowLp G hG hu₁_meas hp₁_meas hp₁_simp .I z₂ t,
        coeFn_aggregateFlowLp G hG hu₂_meas hp₂_meas hp₂_simp .I z₂ t]
        with y hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    have hint_sK : Integrable (fun y : I ↦
        |aggregateFlowSlice G u₁ p₁ .K z₂ t y - aggregateFlowSlice G u₂ p₂ .K z₂ t y|) volume :=
      ((memLp_aggregateFlowSlice G hG hu₁_meas hp₁_meas hp₁_simp .K z₂ t).integrable
        one_le_two |>.sub
        ((memLp_aggregateFlowSlice G hG hu₂_meas hp₂_meas hp₂_simp .K z₂ t).integrable
          one_le_two)).abs
    have hint_sI : Integrable (fun y : I ↦
        |aggregateFlowSlice G u₁ p₁ .I z₂ t y - aggregateFlowSlice G u₂ p₂ .I z₂ t y|) volume :=
      ((memLp_aggregateFlowSlice G hG hu₁_meas hp₁_meas hp₁_simp .I z₂ t).integrable
        one_le_two |>.sub
        ((memLp_aggregateFlowSlice G hG hu₂_meas hp₂_meas hp₂_simp .I z₂ t).integrable
          one_le_two)).abs
    have hpt_ae : (fun y : I ↦
        |aggregateFlowSlice G u₁ p₁ .K z₂ t y - aggregateFlowSlice G u₂ p₂ .K z₂ t y| +
          |aggregateFlowSlice G u₁ p₁ .I z₂ t y - aggregateFlowSlice G u₂ p₂ .I z₂ t y|) ≤ᵐ[volume]
        fun y : I ↦
          (3 / 2 : ℝ) * βBar * G.controlBound *
              (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|) +
            G.controlBound * (|p₁ y t .K - p₂ y t .K| + |p₁ y t .I - p₂ y t .I|) := by
      filter_upwards [(hz₂_box t).1, (hz₂_box t).2] with y hzK_mem hzI_mem
      have hzK_abs : |(z₂ t).1 y| ≤ G.controlBound := by
        rw [abs_of_nonneg hzK_mem.1]; exact hzK_mem.2
      have hzI_abs : |(z₂ t).2 y| ≤ G.controlBound := by
        rw [abs_of_nonneg hzI_mem.1]; exact hzI_mem.2
      have hp₁K := hp₁_simp y t t.2
      have hφK_mem := clampedOptRate_mem_Icc hG.2.1 (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
        ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)
      have hφI_mem := clampedOptRate_mem_Icc hG.2.1 (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
        ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)
      have hK_diff :
          |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
              ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
            clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
              ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)| ≤
            βBar * G.controlBound * (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|) := by
        have hK := abs_clampedOptRate_sub_K G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t
          ((z₂ t).1 y) ((z₂ t).2 y) ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) (u₂ y t)
        simp only [sub_self, abs_zero, mul_zero, zero_add] at hK
        have hβabsK : |G.βK y| ≤ βBar := by
          rw [abs_of_nonneg (hG.2.2.2.2.1 y).2.1]; exact hβK y
        exact hK.trans (by gcongr)
      have hI_diff :
          |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
              ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
            clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
              ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)| ≤
            (1 / 2 : ℝ) * βBar * G.controlBound *
              (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|) := by
        have hI := abs_clampedOptRate_sub_I G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t
          ((z₂ t).1 y) ((z₂ t).2 y) ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) (u₂ y t)
        simp only [sub_self, abs_zero, mul_zero, zero_add] at hI
        have hβabsI : |G.βI y| ≤ βBar := by
          rw [abs_of_nonneg (hG.2.2.2.2.1 y).2.2.1]; exact hβI y
        rw [add_comm |u₁ y t .I - u₂ y t .I|] at hI
        exact hI.trans (by gcongr)
      have hsK : |aggregateFlowSlice G u₁ p₁ .K z₂ t y - aggregateFlowSlice G u₂ p₂ .K z₂ t y| ≤
          βBar * G.controlBound * (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|) +
            G.controlBound * |p₁ y t .K - p₂ y t .K| := by
        have hid : aggregateFlowSlice G u₁ p₁ .K z₂ t y - aggregateFlowSlice G u₂ p₂ .K z₂ t y =
            (clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
              clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)) * p₁ y t .K +
            clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t) * (p₁ y t .K - p₂ y t .K) := by
          simp only [aggregateFlowSlice_def]; ring
        rw [hid]
        calc |((clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
                clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)) * p₁ y t .K) +
              clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t) * (p₁ y t .K - p₂ y t .K)|
            ≤ |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
                clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)| * |p₁ y t .K| +
              |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)| * |p₁ y t .K - p₂ y t .K| := by
              simpa [abs_mul] using abs_add_le
                ((clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                    ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
                  clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                    ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)) * p₁ y t .K)
                (clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                    ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t) * (p₁ y t .K - p₂ y t .K))
          _ ≤ |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
                clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .K
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)| * 1 +
                G.controlBound * |p₁ y t .K - p₂ y t .K| := by
              rw [abs_of_nonneg (hp₁K.nonneg .K), abs_of_nonneg hφK_mem.1]
              exact add_le_add (mul_le_mul_of_nonneg_left (hp₁K.le_one .K) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hφK_mem.2 (abs_nonneg _))
          _ ≤ _ := by linarith
      have hsI : |aggregateFlowSlice G u₁ p₁ .I z₂ t y - aggregateFlowSlice G u₂ p₂ .I z₂ t y| ≤
          (1 / 2 : ℝ) * βBar * G.controlBound *
            (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|) +
            G.controlBound * |p₁ y t .I - p₂ y t .I| := by
        have hid : aggregateFlowSlice G u₁ p₁ .I z₂ t y - aggregateFlowSlice G u₂ p₂ .I z₂ t y =
            (clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
              clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)) * p₁ y t .I +
            clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t) * (p₁ y t .I - p₂ y t .I) := by
          simp only [aggregateFlowSlice_def]; ring
        rw [hid]
        calc |((clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
                clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)) * p₁ y t .I) +
              clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t) * (p₁ y t .I - p₂ y t .I)|
            ≤ |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
                clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)| * |p₁ y t .I| +
              |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)| * |p₁ y t .I - p₂ y t .I| := by
              simpa [abs_mul] using abs_add_le
                ((clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                    ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
                  clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                    ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)) * p₁ y t .I)
                (clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                    ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t) * (p₁ y t .I - p₂ y t .I))
          _ ≤ |clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₁ y t) -
                clampedOptRate G.controlBound (G.βS y) (G.βK y) (G.βI y) G.lamI t .I
                  ((z₂ t).1 y) ((z₂ t).2 y) (u₂ y t)| * 1 +
                G.controlBound * |p₁ y t .I - p₂ y t .I| := by
              rw [abs_of_nonneg (hp₁K.nonneg .I), abs_of_nonneg hφI_mem.1]
              exact add_le_add (mul_le_mul_of_nonneg_left (hp₁K.le_one .I) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hφI_mem.2 (abs_nonneg _))
          _ ≤ _ := by linarith
      linarith
    have hint_rhs : Integrable (fun y : I ↦
        (3 / 2 : ℝ) * βBar * G.controlBound * (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|) +
          G.controlBound * (|p₁ y t .K - p₂ y t .K| + |p₁ y t .I - p₂ y t .I|)) volume :=
      ((hDU_int t t.2).const_mul _).add ((hDP_int t t.2).const_mul _)
    calc (∫ x : I, |((Φ₁ z₂ t).1 - (Φ₂ z₂ t).1) x|) +
          ∫ x : I, |((Φ₁ z₂ t).2 - (Φ₂ z₂ t).2) x|
        ≤ (∫ y : I, |aggregateFlowSlice G u₁ p₁ .K z₂ t y -
              aggregateFlowSlice G u₂ p₂ .K z₂ t y|) +
            ∫ y : I, |aggregateFlowSlice G u₁ p₁ .I z₂ t y -
              aggregateFlowSlice G u₂ p₂ .I z₂ t y| :=
          add_le_add (hL1_K.trans_eq (integral_congr_ae hae_diff_K))
            (hL1_I.trans_eq (integral_congr_ae hae_diff_I))
      _ = ∫ y : I, (|aggregateFlowSlice G u₁ p₁ .K z₂ t y -
              aggregateFlowSlice G u₂ p₂ .K z₂ t y| +
            |aggregateFlowSlice G u₁ p₁ .I z₂ t y -
              aggregateFlowSlice G u₂ p₂ .I z₂ t y|) :=
          (integral_add hint_sK hint_sI).symm
      _ ≤ ∫ y : I, ((3 / 2 : ℝ) * βBar * G.controlBound *
              (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|) +
            G.controlBound * (|p₁ y t .K - p₂ y t .K| + |p₁ y t .I - p₂ y t .I|)) :=
          integral_mono_ae (hint_sK.add hint_sI) hint_rhs hpt_ae
      _ = (3 / 2 : ℝ) * βBar * G.controlBound *
            (∫ y : I, (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|)) +
          G.controlBound *
            (∫ y : I, (|p₁ y t .K - p₂ y t .K| + |p₁ y t .I - p₂ y t .I|)) := by
          rw [integral_add ((hDU_int t t.2).const_mul _) ((hDP_int t t.2).const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ (3 / 2 : ℝ) * βBar * G.controlBound * DU + G.controlBound * DP := by
          have h1 : (3 / 2 : ℝ) * βBar * G.controlBound *
              (∫ y : I, (|u₁ y t .K - u₂ y t .K| + |u₁ y t .I - u₂ y t .I|)) ≤
              (3 / 2 : ℝ) * βBar * G.controlBound * DU :=
            mul_le_mul_of_nonneg_left (hDU t t.2)
              (mul_nonneg (mul_nonneg (by norm_num) hβBar) hG.2.1)
          have h2 : G.controlBound *
              (∫ y : I, (|p₁ y t .K - p₂ y t .K| + |p₁ y t .I - p₂ y t .I|)) ≤
              G.controlBound * DP :=
            mul_le_mul_of_nonneg_left (hDP t t.2) hG.2.1
          exact add_le_add h1 h2
  rw [le_div_iff₀ h1m]
  linarith

/-- Convenient corollary of `aggregateDist_aggregateMap_le` matching the paper's costate bound
`|u y t e| ≤ (G.horizon - t) * runningCostBound lamKBar lamIBar G.controlBound + cBar`
(Eq. `\label{ubound}`), yielding contraction when
`3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) < 1`. -/
theorem aggregateDist_aggregateMap_le_of_eq8 (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
    {LlamI lamKBar lamIBar cBar βBar μBar : ℝ}
    (hII : HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar)
    {u p : I → ℝ → SKIRState → ℝ}
    (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
    (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
    (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
    (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
    (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
    (hu_eq8 : ∀ y, ∀ t ∈ Icc 0 G.horizon, ∀ e,
      |u y t e| ≤ (G.horizon - t) * runningCostBound lamKBar lamIBar G.controlBound + cBar)
    (z₁ z₂ : C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))) :
    aggregateDist G.horizon
        (aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z₁)
        (aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z₂) ≤
      3 * βBar * (G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar) *
        aggregateDist G.horizon z₁ z₂ := by
  have hLf_nn : 0 ≤ runningCostBound lamKBar lamIBar G.controlBound := by
    rw [runningCostBound_def]
    have h1 : 0 ≤ max ((1 / 2 : ℝ) * (lamIBar + G.controlBound) ^ 2) lamKBar :=
      le_max_of_le_right hII.2.2.1.le
    positivity
  have hM_nn : 0 ≤ G.horizon * runningCostBound lamKBar lamIBar G.controlBound + cBar :=
    add_nonneg (mul_nonneg hG.1.le hLf_nn) hII.2.2.2.2.1.le
  refine aggregateDist_aggregateMap_le G hG hII.2.2.2.2.2.1.le hM_nn
    (fun y ↦ (hII.2.2.2.2.2.2.2.2.2.2.1 y).2.1) (fun y ↦ (hII.2.2.2.2.2.2.2.2.2.2.1 y).2.2)
    hu_cont hp_cont hu_meas hp_meas hp_simp ?_ z₁ z₂
  intro y t ht e
  have hle : G.horizon - t ≤ G.horizon := by linarith [ht.1]
  exact (hu_eq8 y t ht e).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hle hLf_nn) cBar |> fun h ↦ by linarith)

/-! ## Counterexample to the Omitted Terminal-Penalty Term in Eqs. `\label{lipsahat}`–`(10)` -/

private def errataGame : GraphonRumorGame :=
  GraphonRumorGame.ofConstRates (1 / 100) 2
    (TauCeti.DenseGraphLimits.Graphon.const (volume : Measure I) ⟨1, ⟨zero_le_one, le_rfl⟩⟩)
    1 1 1 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 100) (fun _ ↦ diracStateDist .K)

private lemma errataGame_standingBounds :
    HasStandingBoundsI errataGame ∧ HasStandingBoundsII errataGame 0 1 1 100 1 1 := by
  have hI : HasStandingBoundsI errataGame :=
    ⟨by norm_num [errataGame, GraphonRumorGame.ofConstRates_def],
      by norm_num [errataGame, GraphonRumorGame.ofConstRates_def],
      continuousOn_const, continuousOn_const,
      fun _ ↦ by norm_num [errataGame, GraphonRumorGame.ofConstRates_def],
      fun _ ↦ by
        dsimp [errataGame, GraphonRumorGame.ofConstRates_def]
        exact diracStateDist_isStateDist .K,
      measurable_const, measurable_const, measurable_const, measurable_const, measurable_const,
      measurable_const, fun _ ↦ by
        dsimp [errataGame, GraphonRumorGame.ofConstRates_def]; exact measurable_const⟩
  refine ⟨hI, hI, le_rfl, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one,
    fun _ _ _ _ ↦ by simp [errataGame, GraphonRumorGame.ofConstRates_def],
    fun _ _ ↦ by simp [errataGame, GraphonRumorGame.ofConstRates_def],
    fun _ ↦ by norm_num [errataGame, GraphonRumorGame.ofConstRates_def],
    fun _ ↦ by norm_num [errataGame, GraphonRumorGame.ofConstRates_def],
    fun _ ↦ by norm_num [errataGame, GraphonRumorGame.ofConstRates_def]⟩

/-- Counterexample showing that the omitted terminal-penalty term `cBar` in Appendix
`\label{app:exproofdetail}` (Eqs. `\label{lipsahat}` and `(10)` of `arXiv:2503.09107`) is genuinely
needed: there exists a game `G` satisfying `HasStandingBoundsI G`, `HasStandingBoundsII G`, and
`G.horizon * βBar * L_f(Abar) < 1`, together with costates bounded by `(G.horizon - t) * L_f + cBar`
and constant `p`, where both Eq. `\label{lipsahat}` and the `T * βBar * L_f(Abar)` contraction
bound on `aggregateMap` fail strictly. -/
theorem exists_standingBoundsII_aggregateMap_not_contraction :
    ∃ (G : GraphonRumorGame) (hG : HasStandingBoundsI G)
      (LlamI lamKBar lamIBar cBar βBar μBar : ℝ)
      (u p : I → ℝ → SKIRState → ℝ)
      (hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 G.horizon))
      (hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 G.horizon))
      (hu_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ u y t e))
      (hp_meas : ∀ t ∈ Icc 0 G.horizon, ∀ e, Measurable (fun y ↦ p y t e))
      (hp_simp : ∀ y, ∀ t ∈ Icc 0 G.horizon, IsStateDist (p y t))
      (z₁ z₂ :
        C(Icc (0 : ℝ) G.horizon, Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I))),
      HasStandingBoundsII G LlamI lamKBar lamIBar cBar βBar μBar ∧
      G.horizon * βBar * runningCostBound lamKBar lamIBar G.controlBound < 1 ∧
      (∀ y, ∀ t ∈ Icc 0 G.horizon, ∀ e,
        |u y t e| ≤ (G.horizon - t) * runningCostBound lamKBar lamIBar G.controlBound + cBar) ∧
      z₁ ∈ nonnegAggregateBoxSet G.horizon G.controlBound ∧
      z₂ ∈ nonnegAggregateBoxSet G.horizon G.controlBound ∧
      (∃ zK₁ zI₁ zK₂ zI₂ : ℝ, zK₁ ∈ Icc 0 G.controlBound ∧ zI₁ ∈ Icc 0 G.controlBound ∧
        zK₂ ∈ Icc 0 G.controlBound ∧ zI₂ ∈ Icc 0 G.controlBound ∧
        (G.horizon * βBar * runningCostBound lamKBar lamIBar G.controlBound) *
            (|zK₁ - zK₂| + |zI₁ - zI₂|) <
          |clampedOptRate G.controlBound (G.βS 0) (G.βK 0) (G.βI 0) G.lamI 0 .K
              zK₁ zI₁ (u 0 0) -
            clampedOptRate G.controlBound (G.βS 0) (G.βK 0) (G.βI 0) G.lamI 0 .K
              zK₂ zI₂ (u 0 0)|) ∧
      (G.horizon * βBar * runningCostBound lamKBar lamIBar G.controlBound) *
          aggregateDist G.horizon z₁ z₂ <
        aggregateDist G.horizon
          (aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z₁)
          (aggregateMap G hG hu_cont hp_cont hu_meas hp_meas hp_simp z₂) := by
  obtain ⟨hI, hII⟩ := errataGame_standingBounds
  let u : I → ℝ → SKIRState → ℝ := fun y _ e ↦ terminalCost (errataGame.terminalPenalty y) e
  let p : I → ℝ → SKIRState → ℝ := fun _ _ ↦ diracStateDist .K
  have hu_cont : ∀ y e, ContinuousOn (fun t ↦ u y t e) (Icc 0 errataGame.horizon) :=
    fun _ _ ↦ continuousOn_const
  have hp_cont : ∀ y e, ContinuousOn (fun t ↦ p y t e) (Icc 0 errataGame.horizon) :=
    fun _ _ ↦ continuousOn_const
  have hu_meas : ∀ t ∈ Icc 0 errataGame.horizon, ∀ e, Measurable (fun y ↦ u y t e) := fun _ _ e ↦ by
    dsimp [u, errataGame, GraphonRumorGame.ofConstRates_def]; exact measurable_const
  have hp_meas : ∀ t ∈ Icc 0 errataGame.horizon, ∀ e, Measurable (fun y ↦ p y t e) := fun _ _ e ↦ by
    dsimp [p]; exact measurable_const
  have hp_simp : ∀ y, ∀ t ∈ Icc 0 errataGame.horizon, IsStateDist (p y t) :=
    fun _ _ _ ↦ diracStateDist_isStateDist .K
  let c0 : Lp ℝ 2 (volume : Measure I) := Lp.const 2 (volume : Measure I) (0 : ℝ)
  let cδ : Lp ℝ 2 (volume : Measure I) := Lp.const 2 (volume : Measure I) (1 / 200 : ℝ)
  let z₁ : C(Icc (0 : ℝ) errataGame.horizon,
      Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
    ContinuousMap.const _ (c0, cδ)
  let z₂ : C(Icc (0 : ℝ) errataGame.horizon,
      Lp ℝ 2 (volume : Measure I) × Lp ℝ 2 (volume : Measure I)) :=
    ContinuousMap.const _ (c0, c0)
  have hz₁_box : z₁ ∈ nonnegAggregateBoxSet errataGame.horizon errataGame.controlBound := by
    intro t; refine ⟨?_, ?_⟩
    · filter_upwards [Lp.coeFn_const (p := 2) (μ := volume) (0 : ℝ)] with x hx
      change c0 x ∈ Icc (0 : ℝ) errataGame.controlBound
      rw [hx]; norm_num [errataGame, GraphonRumorGame.ofConstRates_def]
    · filter_upwards [Lp.coeFn_const (p := 2) (μ := volume) (1 / 200 : ℝ)] with x hx
      change cδ x ∈ Icc (0 : ℝ) errataGame.controlBound
      rw [hx]; norm_num [errataGame, GraphonRumorGame.ofConstRates_def]
  have hz₂_box : z₂ ∈ nonnegAggregateBoxSet errataGame.horizon errataGame.controlBound := by
    intro t; refine ⟨?_, ?_⟩
    all_goals
      filter_upwards [Lp.coeFn_const (p := 2) (μ := volume) (0 : ℝ)] with x hx
      change c0 x ∈ Icc (0 : ℝ) errataGame.controlBound
      rw [hx]; norm_num [errataGame, GraphonRumorGame.ofConstRates_def]
  have hLf : runningCostBound 1 1 errataGame.controlBound = 9 := by
    rw [runningCostBound_def]; norm_num [errataGame, GraphonRumorGame.ofConstRates_def]
  have hK_const : errataGame.horizon * (1 : ℝ) * runningCostBound 1 1 errataGame.controlBound =
      9 / 100 := by
    rw [hLf]; norm_num [errataGame, GraphonRumorGame.ofConstRates_def]
  have hu_bound : ∀ y, ∀ t ∈ Icc 0 errataGame.horizon, ∀ e,
      |u y t e| ≤
        (errataGame.horizon - t) * runningCostBound 1 1 errataGame.controlBound + 100 := by
    intro y t ht e
    have hhor : errataGame.horizon = 1 / 100 := by
      simp [errataGame, GraphonRumorGame.ofConstRates_def]
    have ht_nonneg : 0 ≤ (errataGame.horizon - t) * 9 :=
      mul_nonneg (sub_nonneg.mpr ht.2) (by norm_num)
    rw [hLf]
    cases e <;> simp only [u, terminalCost_S, terminalCost_K, terminalCost_I, terminalCost_R,
      errataGame, GraphonRumorGame.ofConstRates_def, abs_zero,
      abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    all_goals linarith [ht_nonneg, hhor]
  have hc0_ae : ∀ᵐ x : I, c0 x = 0 := Lp.coeFn_const (p := 2) (μ := volume) (0 : ℝ)
  have hcδ_ae : ∀ᵐ x : I, cδ x = (1 / 200 : ℝ) :=
    Lp.coeFn_const (p := 2) (μ := volume) (1 / 200 : ℝ)
  have hdist_z : aggregateDist errataGame.horizon z₁ z₂ = 1 / 200 := by
    have hslice : ∀ t : Icc (0 : ℝ) errataGame.horizon,
        ∫ x : I, (|((z₁ - z₂) t).1 x| + |((z₁ - z₂) t).2 x|) = 1 / 200 := fun t ↦ by
      have hae : (fun x : I ↦ |((z₁ - z₂) t).1 x| + |((z₁ - z₂) t).2 x|) =ᵐ[volume]
          fun _ : I ↦ (1 / 200 : ℝ) := by
        filter_upwards [Lp.coeFn_sub (z₁ t).1 (z₂ t).1,
          Lp.coeFn_sub (z₁ t).2 (z₂ t).2, hc0_ae, hcδ_ae] with x h1 h2 h0 hδ
        change |((z₁ t).1 - (z₂ t).1) x| + |((z₁ t).2 - (z₂ t).2) x| = 1 / 200
        rw [h1, h2, Pi.sub_apply, Pi.sub_apply]; change |c0 x - c0 x| + |cδ x - c0 x| = 1 / 200
        rw [h0, hδ]; norm_num
      rw [integral_congr_ae hae]; simp
    refine le_antisymm ((aggregateNorm_le_iff hI.1.le (z₁ - z₂)).2 fun t ↦ (hslice t).le) ?_
    let t₀ : Icc (0 : ℝ) errataGame.horizon := ⟨0, le_rfl, hI.1.le⟩
    exact (hslice t₀).symm.trans_le (integral_abs_add_le_aggregateNorm (z₁ - z₂) t₀)
  let Φ := aggregateMap errataGame hI hu_cont hp_cont hu_meas hp_meas hp_simp
  let t₀ : Icc (0 : ℝ) errataGame.horizon := ⟨0, le_rfl, hI.1.le⟩
  have hW1 : ∀ x y : I, errataGame.graphon x y = 1 := fun x y ↦ by
    simp [errataGame, GraphonRumorGame.ofConstRates_def]
  have hslice_Φ : ∫ x : I, (|((Φ z₁ - Φ z₂) t₀).1 x| + |((Φ z₁ - Φ z₂) t₀).2 x|) = 1 / 2 := by
    have hΦ1_ae : ((Φ z₁ t₀).1 : I → ℝ) =ᵐ[volume] fun _ : I ↦ (1 / 2 : ℝ) := by
      filter_upwards [(ae_coeFn_aggregateMap errataGame hI hu_cont hp_cont hu_meas hp_meas
        hp_simp z₁ t₀).1] with x hx
      rw [hx]
      have hint_ae : (fun y : I ↦ errataGame.graphon x y *
          clampedOptRate errataGame.controlBound (errataGame.βS y) (errataGame.βK y)
            (errataGame.βI y) errataGame.lamI t₀ .K ((z₁ t₀).1 y) ((z₁ t₀).2 y) (u y t₀) *
            p y t₀ .K) =ᵐ[volume] fun _ : I ↦ (1 / 2 : ℝ) := by
        filter_upwards [hc0_ae, hcδ_ae] with y hy0 hyδ
        change errataGame.graphon x y * clampedOptRate errataGame.controlBound
            (errataGame.βS y) (errataGame.βK y) (errataGame.βI y) errataGame.lamI t₀ .K
            (c0 y) (cδ y) (u y t₀) * p y t₀ .K = 1 / 2
        rw [hy0, hyδ, hW1 x y]
        have hcl : clampedOptRate errataGame.controlBound (errataGame.βS y) (errataGame.βK y)
            (errataGame.βI y) errataGame.lamI t₀ .K 0 (1 / 200) (u y t₀) = 1 / 2 := by
          simp [clampedOptRate_def, errataGame, GraphonRumorGame.ofConstRates_def, u]; norm_num
        have hpK : p y t₀ .K = 1 := by simp [p, diracStateDist_def]
        rw [hcl, hpK]; norm_num
      rw [integral_congr_ae hint_ae]; simp
    have hΦ2_ae : ((Φ z₂ t₀).1 : I → ℝ) =ᵐ[volume] fun _ : I ↦ (1 : ℝ) := by
      filter_upwards [(ae_coeFn_aggregateMap errataGame hI hu_cont hp_cont hu_meas hp_meas
        hp_simp z₂ t₀).1] with x hx
      rw [hx]
      have hint_ae : (fun y : I ↦ errataGame.graphon x y *
          clampedOptRate errataGame.controlBound (errataGame.βS y) (errataGame.βK y)
            (errataGame.βI y) errataGame.lamI t₀ .K ((z₂ t₀).1 y) ((z₂ t₀).2 y) (u y t₀) *
            p y t₀ .K) =ᵐ[volume] fun _ : I ↦ (1 : ℝ) := by
        filter_upwards [hc0_ae] with y hy0
        change errataGame.graphon x y * clampedOptRate errataGame.controlBound
            (errataGame.βS y) (errataGame.βK y) (errataGame.βI y) errataGame.lamI t₀ .K
            (c0 y) (c0 y) (u y t₀) * p y t₀ .K = 1
        rw [hy0, hW1 x y]
        have hcl : clampedOptRate errataGame.controlBound (errataGame.βS y) (errataGame.βK y)
            (errataGame.βI y) errataGame.lamI t₀ .K 0 0 (u y t₀) = 1 := by
          simp [clampedOptRate_def, errataGame, GraphonRumorGame.ofConstRates_def, u]
        have hpK : p y t₀ .K = 1 := by simp [p, diracStateDist_def]
        rw [hcl, hpK]; norm_num
      rw [integral_congr_ae hint_ae]; simp
    have hΦ1_I : ((Φ z₁ t₀).2 : I → ℝ) =ᵐ[volume] fun _ : I ↦ (0 : ℝ) := by
      filter_upwards [(ae_coeFn_aggregateMap errataGame hI hu_cont hp_cont hu_meas hp_meas
        hp_simp z₁ t₀).2] with x hx; rw [hx]; simp [p, diracStateDist_def]
    have hΦ2_I : ((Φ z₂ t₀).2 : I → ℝ) =ᵐ[volume] fun _ : I ↦ (0 : ℝ) := by
      filter_upwards [(ae_coeFn_aggregateMap errataGame hI hu_cont hp_cont hu_meas hp_meas
        hp_simp z₂ t₀).2] with x hx; rw [hx]; simp [p, diracStateDist_def]
    have hae : (fun x : I ↦ |((Φ z₁ - Φ z₂) t₀).1 x| + |((Φ z₁ - Φ z₂) t₀).2 x|) =ᵐ[volume]
        fun _ : I ↦ (1 / 2 : ℝ) := by
      filter_upwards [Lp.coeFn_sub (Φ z₁ t₀).1 (Φ z₂ t₀).1,
        Lp.coeFn_sub (Φ z₁ t₀).2 (Φ z₂ t₀).2, hΦ1_ae, hΦ2_ae, hΦ1_I, hΦ2_I]
        with x hsub1 hsub2 h11 h21 h12 h22
      change |((Φ z₁ t₀).1 - (Φ z₂ t₀).1) x| + |((Φ z₁ t₀).2 - (Φ z₂ t₀).2) x| = 1 / 2
      rw [hsub1, hsub2, Pi.sub_apply, Pi.sub_apply, h11, h21, h12, h22]; norm_num
    rw [integral_congr_ae hae]; simp
  have hdist_Φ : 1 / 2 ≤ aggregateDist errataGame.horizon (Φ z₁) (Φ z₂) := by
    rw [aggregateDist_def, ← hslice_Φ]
    exact integral_abs_add_le_aggregateNorm (Φ z₁ - Φ z₂) t₀
  refine ⟨errataGame, hI, 0, 1, 1, 100, 1, 1, u, p, hu_cont, hp_cont, hu_meas, hp_meas,
    hp_simp, z₁, z₂, hII, by rw [hK_const]; norm_num, hu_bound, hz₁_box, hz₂_box,
    ⟨0, 1 / 200, 0, 0, by norm_num [errataGame, GraphonRumorGame.ofConstRates_def],
      by norm_num [errataGame, GraphonRumorGame.ofConstRates_def],
      by norm_num [errataGame, GraphonRumorGame.ofConstRates_def],
      by norm_num [errataGame, GraphonRumorGame.ofConstRates_def], ?_⟩, ?_⟩
  · rw [hK_const]
    have hcl1 : clampedOptRate errataGame.controlBound (errataGame.βS 0) (errataGame.βK 0)
        (errataGame.βI 0) errataGame.lamI 0 .K 0 (1 / 200) (u 0 0) = 1 / 2 := by
      simp [clampedOptRate_def, errataGame, GraphonRumorGame.ofConstRates_def, u]; norm_num
    have hcl2 : clampedOptRate errataGame.controlBound (errataGame.βS 0) (errataGame.βK 0)
        (errataGame.βI 0) errataGame.lamI 0 .K 0 0 (u 0 0) = 1 := by
      simp [clampedOptRate_def, errataGame, GraphonRumorGame.ofConstRates_def, u]
    rw [hcl1, hcl2]; norm_num
  · rw [hK_const, hdist_z]; linarith

end Papers.arxiv_2503_09107
