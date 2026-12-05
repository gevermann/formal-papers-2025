module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Taylor
public import Papers.arxiv_2505_14713.MomentBounds

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Power Series Moment Expansion, Refutation of Eq. (31a), and Sharp Repairs

Formalization of Section 3.4 and Appendix C of `arXiv:2505.14713v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Algebraic polynomial-plus-radical construction (`momentSeriesPolyPair`, `momentSeriesG`)
   establishing `C^∞` smoothness, the ODE recurrence Eq. (31b), and Eqs. (32a–d).
2. Exact `n`-th derivative formula for `Q(y; κ, ℓ) = exp_{κ/ℓ}(ℓ y)` (Appendix C,
   `\label{eq:Qn-deriv}` / Eq. 84) and specialization at `μ = 0` via `Real.kappaExpPoly`.
3. Wick–Isserlis centered Gaussian moments (`centered_gaussian_moment_odd`,
   `centered_gaussian_moment_even`, `wick_isserlis_gaussianReal`; `\label{eq:moments-integral-3}` /
   Eq. 83) and the Taylor-moment bridge to `momentSeriesTerm` and `momentSeriesRHS`.
4. Classical lognormal limit `κ = 0` (Eqs. 33a–b), including convergent `HasSum` matching
`kappaLogNormalMoment`.
5. **Refutation of Theorem 4 (`\label{theorem:power-series-moments}`, Eq. 31a)**:
   at `(κ, ℓ, μ) = (1, 1, 0)` and for every `σ > 0`, `momentSeriesTerm 1 1 0 σ` fails to
   converge (`not_summable_momentSeriesTerm`, `not_hasSum_momentSeriesTerm_one_zero_one`); at
   `σ = 1`, `1 < kappaLogNormalMoment 1 1 0 1` (`one_lt_kappaLogNormalMoment_one_zero_one`).
6. **Sharp Repairs**: exact `σ = 0` evaluation, `κ = 0` power series, exact finite-polynomial
   case `(κ, ℓ, μ) = (1 / 2, 1, 0)` giving `1 + σ ^ 2 / 2`, and finite-order truncated Taylor
   expansion with exact remainder expectation and remainder bounds.

## Source correspondence

* `Main_and_Supplement_IEEE_arxiv.tex` (`arXiv:2505.14713v1`):
  Section 3.4 (L973–1055) and Appendix C (L2158–2212).

## Formalization notes

* Theorem 4 (`\label{theorem:power-series-moments}`, Eq. 31a, L977–996): the infinite power
  series diverges (`¬ Summable` and `¬ HasSum`) for `(κ, ℓ, μ) = (1, 1, 0)` and every `σ > 0`
  (`not_summable_momentSeriesTerm`, `not_hasSum_momentSeriesTerm_one_zero_one`), and at
  `(κ, ℓ, μ, σ) = (1, 1, 0, 1)` the moment strictly exceeds `1`
  (`one_lt_kappaLogNormalMoment_one_zero_one`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Nat NNReal Topology ContDiff

namespace Papers.arxiv_2505_14713

/-! ### 1. Algebraic Construction of `g_n`, Recurrence Eq. (31b), and Eqs. (32a–d) -/

/-- Polynomial pair `(A_n, B_n)` representing `g_n(μ; κ, ℓ)` algebraically as
`A_n(μ) + B_n(μ) √(1 + κ^2 μ^2)`. -/
def momentSeriesPolyPair (κ : ℝ) (ℓ : ℕ) : ℕ → Polynomial ℝ × Polynomial ℝ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | n + 2 =>
    let p := momentSeriesPolyPair κ ℓ (n + 1)
    let q : Polynomial ℝ := 1 + Polynomial.C (κ ^ 2) * Polynomial.X ^ 2
    let a' := q * p.1.derivative -
      Polynomial.C ((2 * ((n + 1 : ℕ) : ℝ) - 1) * κ ^ 2) * Polynomial.X * p.1 +
      Polynomial.C (ℓ : ℝ) * q * p.2
    let b' := q * p.2.derivative -
      Polynomial.C ((2 * ((n + 1 : ℕ) : ℝ) - 2) * κ ^ 2) * Polynomial.X * p.2 +
      Polynomial.C (ℓ : ℝ) * p.1
    (a', b')

/-- Auxiliary sequence `g_n(μ; κ, ℓ)` from Eq. (31b) for `n ≥ 1` (and `0` at `n = 0`), constructed
algebraically as `A_n(μ) + B_n(μ) * √(1 + κ ^ 2 * μ ^ 2)`. -/
def momentSeriesG (n : ℕ) (κ : ℝ) (ℓ : ℕ) (μ : ℝ) : ℝ :=
  let p := momentSeriesPolyPair κ ℓ n
  p.1.eval μ + p.2.eval μ * √(1 + κ ^ 2 * μ ^ 2)

/-- Definitional unfolding of `momentSeriesG`. -/
theorem momentSeriesG_def (n : ℕ) (κ : ℝ) (ℓ : ℕ) (μ : ℝ) :
    momentSeriesG n κ ℓ μ =
      (momentSeriesPolyPair κ ℓ n).1.eval μ +
        (momentSeriesPolyPair κ ℓ n).2.eval μ * √(1 + κ ^ 2 * μ ^ 2) := by
  rfl

/-- Base value `momentSeriesG 0 κ ℓ μ = 0`. -/
@[simp]
theorem momentSeriesG_zero (κ : ℝ) (ℓ : ℕ) (μ : ℝ) : momentSeriesG 0 κ ℓ μ = 0 := by
  simp [momentSeriesG_def, momentSeriesPolyPair]

/-- Initial condition `g_1(μ; κ, ℓ) = 1` (Eq. 32a). -/
@[simp]
theorem momentSeriesG_one (κ : ℝ) (ℓ : ℕ) (μ : ℝ) : momentSeriesG 1 κ ℓ μ = 1 := by
  simp [momentSeriesG_def, momentSeriesPolyPair]

/-- Smoothness `ContDiff ℝ ∞` of `μ ↦ momentSeriesG n κ ℓ μ`. -/
theorem contDiff_momentSeriesG (n : ℕ) (κ : ℝ) (ℓ : ℕ) :
    ContDiff ℝ ∞ (momentSeriesG n κ ℓ) := by
  have hfun : momentSeriesG n κ ℓ = fun μ : ℝ ↦
      (momentSeriesPolyPair κ ℓ n).1.aeval μ +
        (momentSeriesPolyPair κ ℓ n).2.aeval μ * √(1 + κ ^ 2 * μ ^ 2) := by
    ext μ; simp [momentSeriesG_def]
  rw [hfun]
  have hrad : ContDiff ℝ ∞ (fun μ : ℝ ↦ 1 + κ ^ 2 * μ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hsqrt : ContDiff ℝ ∞ (fun μ : ℝ ↦ √(1 + κ ^ 2 * μ ^ 2)) :=
    contDiff_iff_contDiffAt.mpr fun μ ↦
      (hrad.contDiffAt).sqrt (by positivity : 1 + κ ^ 2 * μ ^ 2 ≠ 0)
  exact (Polynomial.contDiff_aeval _ ∞).add ((Polynomial.contDiff_aeval _ ∞).mul hsqrt)

/-- Global differentiability of `μ ↦ momentSeriesG n κ ℓ μ`. -/
theorem differentiable_momentSeriesG (n : ℕ) (κ : ℝ) (ℓ : ℕ) :
    Differentiable ℝ (momentSeriesG n κ ℓ) :=
  (contDiff_momentSeriesG n κ ℓ).differentiable (by simp)

private lemma hasDerivAt_momentSeriesG (n : ℕ) (κ : ℝ) (ℓ : ℕ) (μ : ℝ) :
    HasDerivAt (momentSeriesG n κ ℓ)
      ((momentSeriesPolyPair κ ℓ n).1.derivative.eval μ +
        (momentSeriesPolyPair κ ℓ n).2.derivative.eval μ * √(1 + κ ^ 2 * μ ^ 2) +
        (momentSeriesPolyPair κ ℓ n).2.eval μ * (κ ^ 2 * μ / √(1 + κ ^ 2 * μ ^ 2))) μ := by
  have hfun : momentSeriesG n κ ℓ = fun t : ℝ ↦
      (momentSeriesPolyPair κ ℓ n).1.eval t +
        (momentSeriesPolyPair κ ℓ n).2.eval t * √(1 + κ ^ 2 * t ^ 2) :=
    funext (momentSeriesG_def n κ ℓ)
  have hrad : HasDerivAt (fun t : ℝ ↦ 1 + κ ^ 2 * t ^ 2) (2 * κ ^ 2 * μ) μ :=
    (((hasDerivAt_pow 2 μ).const_mul (κ ^ 2)).const_add 1).congr_deriv (by simp; ring)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 + κ ^ 2 * t ^ 2))
      (κ ^ 2 * μ / √(1 + κ ^ 2 * μ ^ 2)) μ :=
    (hrad.sqrt (by positivity : 1 + κ ^ 2 * μ ^ 2 ≠ 0)).congr_deriv (by ring)
  rw [hfun]
  exact ((momentSeriesPolyPair κ ℓ n).1.hasDerivAt μ |>.add
    ((momentSeriesPolyPair κ ℓ n).2.hasDerivAt μ |>.mul hsqrt)).congr_deriv (by ring)

/-- Recursive differential relation Eq. (31b): for `1 ≤ n`,
`g_{n+1}(μ; κ, ℓ) = (1 + κ^2 μ^2) g_n'(μ; κ, ℓ) - ((2n - 1) κ^2 μ - ℓ √(1 + κ^2 μ^2)) g_n(μ; κ, ℓ)`.
-/
theorem momentSeriesG_succ {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) (ℓ : ℕ) (μ : ℝ) :
    momentSeriesG (n + 1) κ ℓ μ =
      (1 + κ ^ 2 * μ ^ 2) * deriv (momentSeriesG n κ ℓ) μ -
        ((2 * (n : ℝ) - 1) * κ ^ 2 * μ - (ℓ : ℝ) * √(1 + κ ^ 2 * μ ^ 2)) *
          momentSeriesG n κ ℓ μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hs_pos : 0 < √(1 + κ ^ 2 * μ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : √(1 + κ ^ 2 * μ ^ 2) ^ 2 = 1 + κ ^ 2 * μ ^ 2 := Real.sq_sqrt (by positivity)
  rw [(hasDerivAt_momentSeriesG (m + 1) κ ℓ μ).deriv, momentSeriesG_def (m + 1),
    momentSeriesG_def (m + 2)]
  simp only [momentSeriesPolyPair, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  have hterm : (1 + κ ^ 2 * μ ^ 2) *
      ((momentSeriesPolyPair κ ℓ (m + 1)).2.eval μ * (κ ^ 2 * μ / √(1 + κ ^ 2 * μ ^ 2))) =
      (momentSeriesPolyPair κ ℓ (m + 1)).2.eval μ * κ ^ 2 * μ * √(1 + κ ^ 2 * μ ^ 2) :=
    calc (1 + κ ^ 2 * μ ^ 2) *
          ((momentSeriesPolyPair κ ℓ (m + 1)).2.eval μ * (κ ^ 2 * μ / √(1 + κ ^ 2 * μ ^ 2)))
        = √(1 + κ ^ 2 * μ ^ 2) ^ 2 *
            ((momentSeriesPolyPair κ ℓ (m + 1)).2.eval μ * (κ ^ 2 * μ / √(1 + κ ^ 2 * μ ^ 2))) := by
          rw [hs_sq]
      _ = (momentSeriesPolyPair κ ℓ (m + 1)).2.eval μ * κ ^ 2 * μ * √(1 + κ ^ 2 * μ ^ 2) := by
          field_simp [hs_pos.ne']
  conv_rhs => rw [mul_add, mul_add, hterm]
  ring_nf
  rw [hs_sq]
  ring

/-- Closed-form expression for `g_2(μ; κ, ℓ)` (Eq. 32b). -/
theorem momentSeriesG_two (κ : ℝ) (ℓ : ℕ) (μ : ℝ) :
    momentSeriesG 2 κ ℓ μ = (ℓ : ℝ) * √(1 + κ ^ 2 * μ ^ 2) - μ * κ ^ 2 := by
  simp [momentSeriesG_def, momentSeriesPolyPair]; ring

/-- Closed-form expression for `g_3(μ; κ, ℓ)` (Eq. 32c). -/
theorem momentSeriesG_three (κ : ℝ) (ℓ : ℕ) (μ : ℝ) :
    momentSeriesG 3 κ ℓ μ =
      -3 * κ ^ 2 * (ℓ : ℝ) * μ * √(1 + κ ^ 2 * μ ^ 2) - κ ^ 2 + 2 * κ ^ 4 * μ ^ 2 +
        (ℓ : ℝ) ^ 2 * (1 + κ ^ 2 * μ ^ 2) := by
  simp [momentSeriesG_def, momentSeriesPolyPair, -map_pow]; ring

/-- Closed-form expression for `g_4(μ; κ, ℓ)` (Eq. 32d). -/
theorem momentSeriesG_four (κ : ℝ) (ℓ : ℕ) (μ : ℝ) :
    momentSeriesG 4 κ ℓ μ =
      (ℓ : ℝ) * κ ^ 2 * √(1 + κ ^ 2 * μ ^ 2) * (11 * κ ^ 2 * μ ^ 2 - 4) +
        3 * κ ^ 2 * μ * (3 * κ ^ 2 - 2 * κ ^ 4 * μ ^ 2 - 2 * (ℓ : ℝ) ^ 2 -
          2 * κ ^ 2 * μ ^ 2 * (ℓ : ℝ) ^ 2) +
        (ℓ : ℝ) ^ 3 * √(1 + κ ^ 2 * μ ^ 2) * (1 + κ ^ 2 * μ ^ 2) := by
  simp [momentSeriesG_def, momentSeriesPolyPair, -map_pow]; ring

/-! ### 2. Higher Derivatives of `Q(y; κ, ℓ) = exp_{κ/ℓ}(ℓ y)` (Appendix C, Eq. 84) -/

private lemma hasDerivAt_kappaExp_div_mul (κ : ℝ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * t))
      ((ℓ : ℝ) * Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) / √(1 + κ ^ 2 * y ^ 2)) y := by
  have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have hlin : HasDerivAt (fun t : ℝ ↦ (ℓ : ℝ) * t) (ℓ : ℝ) y := by
    simpa using (hasDerivAt_id' y).const_mul (ℓ : ℝ)
  refine ((Real.hasDerivAt_kappaExp (κ / ℓ) ((ℓ : ℝ) * y)).comp y hlin).congr_deriv ?_
  rw [show (κ / (ℓ : ℝ)) ^ 2 * ((ℓ : ℝ) * y) ^ 2 = κ ^ 2 * y ^ 2 by field_simp [hℓne]]
  ring

/-- Higher derivative formula for `Q(y; κ, ℓ) = exp_{κ/ℓ}(ℓ y)` (Appendix C, `\label{eq:Qn-deriv}` /
Eq. 84): for every `n ≥ 1`,
`iteratedDeriv n (fun y ↦ Real.kappaExp (κ / ℓ) (ℓ * y)) μ =
  ℓ * momentSeriesG n κ ℓ μ / (1 + κ^2 μ^2) ^ (n - 1 / 2) * Real.kappaExp (κ / ℓ) (ℓ * μ)`. -/
theorem iteratedDeriv_kappaExp_div_mul {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) (ℓ : ℕ) (μ : ℝ) :
    iteratedDeriv n (fun y ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y)) μ =
      (ℓ : ℝ) * momentSeriesG n κ ℓ μ / (1 + κ ^ 2 * μ ^ 2) ^ ((n : ℝ) - 1 / 2) *
        Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    have hconst : (fun y : ℝ ↦ Real.kappaExp (κ / (0 : ℕ)) (((0 : ℕ) : ℝ) * y)) =
        fun _ ↦ (1 : ℝ) := funext fun y ↦ by simp
    rw [hconst, iteratedDeriv_const]; simp [show n ≠ 0 by omega]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    induction m generalizing μ with
    | zero =>
      simp only [zero_add, iteratedDeriv_one, momentSeriesG_one, mul_one, Nat.cast_one]
      rw [(hasDerivAt_kappaExp_div_mul κ hℓ μ).deriv,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      ring
    | succ m ih =>
      have hfun : iteratedDeriv (m + 1) (fun y ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y)) =
          fun y ↦ (ℓ : ℝ) * momentSeriesG (m + 1) κ ℓ y *
            (1 + κ ^ 2 * y ^ 2) ^ (-(((m + 1 : ℕ) : ℝ) - 1 / 2)) *
              Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) :=
        funext fun y ↦ by rw [ih y, Real.rpow_neg (by positivity), div_eq_mul_inv]
      rw [iteratedDeriv_succ, hfun]
      set r : ℝ := ((m + 1 : ℕ) : ℝ) - 1 / 2
      have hpos : 0 < 1 + κ ^ 2 * μ ^ 2 := by positivity
      have hspos : 0 < √(1 + κ ^ 2 * μ ^ 2) := Real.sqrt_pos.mpr hpos
      have hg := (differentiable_momentSeriesG (m + 1) κ ℓ μ).hasDerivAt
      have hrad : HasDerivAt (fun t : ℝ ↦ 1 + κ ^ 2 * t ^ 2) (2 * κ ^ 2 * μ) μ :=
        (((hasDerivAt_pow 2 μ).const_mul (κ ^ 2)).const_add 1).congr_deriv (by simp; ring)
      have hpow : HasDerivAt (fun t : ℝ ↦ (1 + κ ^ 2 * t ^ 2) ^ (-r))
          ((-r) * (1 + κ ^ 2 * μ ^ 2) ^ (-r - 1) * (2 * κ ^ 2 * μ)) μ :=
        (hrad.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)
      have hprod : HasDerivAt
          (fun y : ℝ ↦ (ℓ : ℝ) * momentSeriesG (m + 1) κ ℓ y *
            (1 + κ ^ 2 * y ^ 2) ^ (-r) * Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y))
          (((ℓ : ℝ) * deriv (momentSeriesG (m + 1) κ ℓ) μ * (1 + κ ^ 2 * μ ^ 2) ^ (-r) +
            (ℓ : ℝ) * momentSeriesG (m + 1) κ ℓ μ *
              ((-r) * (1 + κ ^ 2 * μ ^ 2) ^ (-r - 1) * (2 * κ ^ 2 * μ))) *
            Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) +
          (ℓ : ℝ) * momentSeriesG (m + 1) κ ℓ μ * (1 + κ ^ 2 * μ ^ 2) ^ (-r) *
            ((ℓ : ℝ) * Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) / √(1 + κ ^ 2 * μ ^ 2))) μ :=
        (((hg.const_mul (ℓ : ℝ)).mul hpow).mul (hasDerivAt_kappaExp_div_mul κ hℓ μ)).congr_deriv
          (by dsimp only [Pi.mul_apply])
      rw [hprod.deriv]
      have hr1 : -r = -((m + 2 : ℝ) - 1 / 2) + 1 := by simp only [r]; push_cast; ring
      have hr2 : -r - 1 = -((m + 2 : ℝ) - 1 / 2) := by simp only [r]; push_cast; ring
      have hp1 : (1 + κ ^ 2 * μ ^ 2) ^ (-r) =
          (1 + κ ^ 2 * μ ^ 2) * (1 + κ ^ 2 * μ ^ 2) ^ (-((m + 2 : ℝ) - 1 / 2)) := by
        rw [hr1, Real.rpow_add hpos, Real.rpow_one]; ring
      have hp3 : (1 + κ ^ 2 * μ ^ 2) ^ (-r) / √(1 + κ ^ 2 * μ ^ 2) =
          √(1 + κ ^ 2 * μ ^ 2) * (1 + κ ^ 2 * μ ^ 2) ^ (-((m + 2 : ℝ) - 1 / 2)) := by
        rw [hp1, mul_div_right_comm, show (1 + κ ^ 2 * μ ^ 2) / √(1 + κ ^ 2 * μ ^ 2) =
          √(1 + κ ^ 2 * μ ^ 2) from by rw [div_eq_iff hspos.ne', Real.mul_self_sqrt hpos.le]]
      have hg_rec := momentSeriesG_succ (by omega : 1 ≤ m + 1) κ ℓ μ
      rw [show (m + 1) + 1 = m + 2 by omega] at hg_rec
      rw [hr2]
      conv_rhs =>
        arg 1
        rw [show m + 1 + 1 = m + 2 by omega,
          show ((m + 2 : ℕ) : ℝ) - 1 / 2 = (m + 2 : ℝ) - 1 / 2 by push_cast; ring,
          div_eq_mul_inv]
      have hrp : (1 + κ ^ 2 * μ ^ 2) ^ (-((m + 2 : ℝ) - 1 / 2)) =
          ((1 + κ ^ 2 * μ ^ 2) ^ ((m + 2 : ℝ) - 1 / 2))⁻¹ := Real.rpow_neg hpos.le _
      calc
        ((ℓ : ℝ) * deriv (momentSeriesG (m + 1) κ ℓ) μ * (1 + κ ^ 2 * μ ^ 2) ^ (-r) +
            (ℓ : ℝ) * momentSeriesG (m + 1) κ ℓ μ *
              ((-r) * (1 + κ ^ 2 * μ ^ 2) ^ (-((m + 2 : ℝ) - 1 / 2)) * (2 * κ ^ 2 * μ))) *
            Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) +
          (ℓ : ℝ) * momentSeriesG (m + 1) κ ℓ μ * (1 + κ ^ 2 * μ ^ 2) ^ (-r) *
            ((ℓ : ℝ) * Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) / √(1 + κ ^ 2 * μ ^ 2))
          = (ℓ : ℝ) * Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) *
              (((1 + κ ^ 2 * μ ^ 2) * deriv (momentSeriesG (m + 1) κ ℓ) μ -
                ((2 * ((m + 1 : ℕ) : ℝ) - 1) * κ ^ 2 * μ -
                  (ℓ : ℝ) * √(1 + κ ^ 2 * μ ^ 2)) * momentSeriesG (m + 1) κ ℓ μ) *
                ((1 + κ ^ 2 * μ ^ 2) ^ ((m + 2 : ℝ) - 1 / 2))⁻¹) := by
            rw [show (ℓ : ℝ) * momentSeriesG (m + 1) κ ℓ μ * (1 + κ ^ 2 * μ ^ 2) ^ (-r) *
                ((ℓ : ℝ) * Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) / √(1 + κ ^ 2 * μ ^ 2)) =
                (ℓ : ℝ) * momentSeriesG (m + 1) κ ℓ μ *
                  ((ℓ : ℝ) * Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ)) *
                  ((1 + κ ^ 2 * μ ^ 2) ^ (-r) / √(1 + κ ^ 2 * μ ^ 2)) by ring,
              hp3, hp1, hrp]
            dsimp only [r]
            ring
        _ = (ℓ : ℝ) * momentSeriesG (m + 2) κ ℓ μ *
              ((1 + κ ^ 2 * μ ^ 2) ^ ((m + 2 : ℝ) - 1 / 2))⁻¹ *
              Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) := by rw [← hg_rec]; ring

/-- Evaluation of `momentSeriesG n κ ℓ 0` via `Real.kappaExpPoly` for `n ≥ 1` and `ℓ ≠ 0`. -/
theorem momentSeriesG_zero_mean {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    momentSeriesG n κ ℓ 0 = (ℓ : ℝ) ^ (n - 1) * Real.kappaExpPoly n (κ / ℓ) := by
  have hderiv := iteratedDeriv_kappaExp_div_mul hn κ ℓ 0
  have hcomp : iteratedDeriv n (fun y ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y)) 0 =
      (ℓ : ℝ) ^ n * Real.kappaExpPoly n (κ / ℓ) := by
    rw [iteratedDeriv_comp_const_mul
      ((Real.contDiff_kappaExp (κ / ℓ)).of_le (by simp : ((n : ℕ) : WithTop ℕ∞) ≤ ∞)) (ℓ : ℝ)]
    simp [Real.iteratedDeriv_kappaExp_zero]
  rw [hcomp] at hderiv
  simp only [sq, mul_zero, add_zero, Real.one_rpow, div_one, Real.kappaExp_zero_right, mul_one]
    at hderiv
  rw [show (ℓ : ℝ) ^ n = (ℓ : ℝ) * (ℓ : ℝ) ^ (n - 1) by
    rw [← pow_succ', Nat.sub_add_cancel hn], mul_assoc] at hderiv
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hℓ) hderiv).symm

/-! ### 3. Wick–Isserlis Centered Moments (Eq. 83) and Moment Series Terms (Eq. 31a) -/

private lemma doubleFactorial_two_mul_sub_one_eq_div (q : ℕ) :
    ((2 * q - 1 : ℕ)‼ : ℝ) = ((2 * q)! : ℝ) / ((q ! : ℝ) * 2 ^ q) := by
  induction q with
  | zero => simp
  | succ m ih =>
    have hstep : ((2 * (m + 1) - 1 : ℕ)‼ : ℝ) =
        ((2 * m + 1 : ℕ) : ℝ) * ((2 * m - 1 : ℕ)‼ : ℝ) := by
      rcases m with _ | k
      · simp
      · rw [show 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 by omega,
          Nat.doubleFactorial_add_two, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        push_cast
        ring
    rw [hstep, ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m),
      Nat.factorial_succ m, pow_succ]
    have hm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp [hm]
    ring

/-- Vanishing of odd centered Gaussian moments (Wick–Isserlis, `\label{eq:moments-integral-3}` /
Eq. 83). -/
theorem centered_gaussian_moment_odd (μ σ : ℝ) (k : ℕ) :
    ∫ y, (y - μ) ^ (2 * k + 1) ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ = 0 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal μ
    ⟨σ ^ 2, sq_nonneg σ⟩ k
  have hid : ∫ x : ℝ, x ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ = μ :=
    ProbabilityTheory.integral_id_gaussianReal
  rw [centralMoment] at h
  simpa [hid] using h

/-- Closed form for even centered Gaussian moments (Wick–Isserlis, `\label{eq:moments-integral-3}` /
Eq. 83): `E[(Y - μ)^{2q}] = σ^{2q} (2q)! / (q! 2^q)`. -/
theorem centered_gaussian_moment_even (μ σ : ℝ) (q : ℕ) :
    ∫ y, (y - μ) ^ (2 * q) ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      σ ^ (2 * q) * ((2 * q)! : ℝ) / ((q ! : ℝ) * 2 ^ q) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : (v : ℝ) = σ ^ 2 := rfl
  change ∫ y, (y - μ) ^ (2 * q) ∂gaussianReal μ v = _
  rw [TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal μ v q, hv, ← pow_mul,
    doubleFactorial_two_mul_sub_one_eq_div, mul_div_assoc']

/-- Combined Wick–Isserlis formula for all centered Gaussian moments `E[(Y - μ)^n]` (Eq. 83). -/
theorem wick_isserlis_gaussianReal (μ σ : ℝ) (n : ℕ) :
    ∫ y, (y - μ) ^ n ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      if Even n then σ ^ n * (n ! : ℝ) / (((n / 2)! : ℝ) * 2 ^ (n / 2)) else 0 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · simp [centered_gaussian_moment_even μ σ k]
  · simp [centered_gaussian_moment_odd μ σ k]

/-- The `q`-th summand inside the power series of Eq. (31a),
vanishing at `q = 0` since `momentSeriesG 0 κ ℓ μ = 0`. -/
def momentSeriesTerm (κ : ℝ) (ℓ : ℕ) (μ σ : ℝ) (q : ℕ) : ℝ :=
  (σ ^ (2 * q) / ((q ! : ℝ) * 2 ^ q)) *
    (momentSeriesG (2 * q) κ ℓ μ / (1 + κ ^ 2 * μ ^ 2) ^ (2 * (q : ℝ) - 1 / 2))

/-- Definitional unfolding of `momentSeriesTerm`. -/
theorem momentSeriesTerm_def (κ : ℝ) (ℓ : ℕ) (μ σ : ℝ) (q : ℕ) :
    momentSeriesTerm κ ℓ μ σ q =
      (σ ^ (2 * q) / ((q ! : ℝ) * 2 ^ q)) *
        (momentSeriesG (2 * q) κ ℓ μ / (1 + κ ^ 2 * μ ^ 2) ^ (2 * (q : ℝ) - 1 / 2)) := by
  rfl

/-- At `q = 0`, `momentSeriesTerm` vanishes. -/
@[simp]
theorem momentSeriesTerm_zero (κ : ℝ) (ℓ : ℕ) (μ σ : ℝ) :
    momentSeriesTerm κ ℓ μ σ 0 = 0 := by
  simp [momentSeriesTerm_def]

/-- Right-hand side of Theorem 4 Eq. (31a):
`exp_{κ/ℓ}(ℓ μ) * (1 + ℓ * ∑' q, momentSeriesTerm κ ℓ μ σ q)`. -/
def momentSeriesRHS (κ : ℝ) (ℓ : ℕ) (μ σ : ℝ) : ℝ :=
  Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) * (1 + (ℓ : ℝ) * ∑' q : ℕ, momentSeriesTerm κ ℓ μ σ q)

/-- Definitional unfolding of `momentSeriesRHS`. -/
theorem momentSeriesRHS_def (κ : ℝ) (ℓ : ℕ) (μ σ : ℝ) :
    momentSeriesRHS κ ℓ μ σ =
      Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) *
        (1 + (ℓ : ℝ) * ∑' q : ℕ, momentSeriesTerm κ ℓ μ σ q) := by
  rfl

/-- Odd Taylor-moment terms `(Q^{(2k+1)}(μ) / (2k+1)!) E[(Y - μ)^{2k+1}]` vanish. -/
theorem taylor_moment_term_odd (κ : ℝ) (ℓ : ℕ) (μ σ : ℝ) (k : ℕ) :
    iteratedDeriv (2 * k + 1) (fun y ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y)) μ /
        (((2 * k + 1)! : ℝ)) *
        ∫ y, (y - μ) ^ (2 * k + 1) ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ = 0 := by
  rw [centered_gaussian_moment_odd, mul_zero]

/-- Even Taylor-moment terms `(Q^{(2q)}(μ) / (2q)!) E[(Y - μ)^{2q}]` for `1 ≤ q` equal
`exp_{κ/ℓ}(ℓ μ) * (ℓ * momentSeriesTerm κ ℓ μ σ q)` (Eqs. 82–84 to Eq. 31a). -/
theorem taylor_moment_term_even (κ : ℝ) (ℓ : ℕ) (μ σ : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    iteratedDeriv (2 * q) (fun y ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y)) μ / (((2 * q)! : ℝ)) *
        ∫ y, (y - μ) ^ (2 * q) ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) * ((ℓ : ℝ) * momentSeriesTerm κ ℓ μ σ q) := by
  rw [iteratedDeriv_kappaExp_div_mul (by omega : 1 ≤ 2 * q), centered_gaussian_moment_even,
    momentSeriesTerm_def]
  have hfac : (((2 * q)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * q))
  rw [show ((2 * q : ℕ) : ℝ) - 1 / 2 = 2 * (q : ℝ) - 1 / 2 by push_cast; ring]
  field_simp [hfac]

/-! ### 4. Classical Lognormal Limit `κ = 0` (Eqs. 33a–b) -/

private lemma momentSeriesPolyPair_zero_param (n ℓ : ℕ) :
    momentSeriesPolyPair 0 ℓ (n + 1) =
      if Even n then (Polynomial.C ((ℓ : ℝ) ^ n), 0) else (0, Polynomial.C ((ℓ : ℝ) ^ n)) := by
  induction n with
  | zero => simp [momentSeriesPolyPair]
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 by ring]
    dsimp only [momentSeriesPolyPair]
    rw [ih]
    by_cases hm : Even m
    · have hodd : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hodd, pow_succ']
    · have heven : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, heven, pow_succ']

/-- Explicit solution `g_{n+1}(μ; 0, ℓ) = ℓ^n` at `κ = 0` (Section 3.4, L1051). -/
theorem momentSeriesG_zero_param (n ℓ : ℕ) (μ : ℝ) :
    momentSeriesG (n + 1) 0 ℓ μ = (ℓ : ℝ) ^ n := by
  rw [momentSeriesG_def, momentSeriesPolyPair_zero_param]
  by_cases hn : Even n <;> simp [hn]

/-- Reduced ODE recurrence at `κ = 0` (Eq. 33b):
`g_{n+1}(μ; 0, ℓ) = g_n'(μ; 0, ℓ) + ℓ g_n(μ; 0, ℓ)` for `1 ≤ n`. -/
theorem momentSeriesG_zero_param_succ {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) (μ : ℝ) :
    momentSeriesG (n + 1) 0 ℓ μ =
      deriv (momentSeriesG n 0 ℓ) μ + (ℓ : ℝ) * momentSeriesG n 0 ℓ μ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hfun : momentSeriesG (m + 1) 0 ℓ = fun _ ↦ (ℓ : ℝ) ^ m :=
    funext (momentSeriesG_zero_param m ℓ)
  rw [momentSeriesG_zero_param (m + 1) ℓ μ, hfun, deriv_const', zero_add, pow_succ']

/-- Convergence (`HasSum`) of `ℓ * momentSeriesTerm 0 ℓ μ σ` to `exp (ℓ^2 σ^2 / 2) - 1`. -/
theorem hasSum_mul_momentSeriesTerm_zero_param (ℓ : ℕ) (μ σ : ℝ) :
    HasSum (fun q : ℕ ↦ (ℓ : ℝ) * momentSeriesTerm 0 ℓ μ σ q)
      (Real.exp ((ℓ : ℝ) ^ 2 * σ ^ 2 / 2) - 1) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · have hexp : HasSum (fun q : ℕ ↦ ((ℓ : ℝ) ^ 2 * σ ^ 2 / 2) ^ q / (q ! : ℝ))
        (Real.exp ((ℓ : ℝ) ^ 2 * σ ^ 2 / 2)) := by
      simpa [Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp ((ℓ : ℝ) ^ 2 * σ ^ 2 / 2)
    refine (hexp.sub (hasSum_ite_eq 0 (1 : ℝ))).congr_fun fun q ↦ ?_
    rcases q with _ | m
    · simp
    · rw [momentSeriesTerm_def, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        momentSeriesG_zero_param]
      simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero, zero_pow two_ne_zero, zero_mul, add_zero,
        Real.one_rpow, div_one, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
      have hpow : (ℓ : ℝ) * (ℓ : ℝ) ^ (2 * m + 1) = (ℓ : ℝ) ^ (2 * (m + 1)) := by
        rw [← pow_succ']; ring_nf
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
      calc (ℓ : ℝ) * (σ ^ (2 * (m + 1)) / (((m + 1)! : ℝ) * 2 ^ (m + 1)) * (ℓ : ℝ) ^ (2 * m + 1))
          = ((ℓ : ℝ) * (ℓ : ℝ) ^ (2 * m + 1)) * σ ^ (2 * (m + 1)) /
              2 ^ (m + 1) / ((m + 1)! : ℝ) := by ring
        _ = (ℓ : ℝ) ^ (2 * (m + 1)) * σ ^ (2 * (m + 1)) /
              2 ^ (m + 1) / ((m + 1)! : ℝ) := by rw [hpow]

/-- Convergence (`HasSum`) of `momentSeriesTerm 0 ℓ μ σ` for `ℓ ≠ 0` (Eq. 33a). -/
theorem hasSum_momentSeriesTerm_zero_param {ℓ : ℕ} (hℓ : ℓ ≠ 0) (μ σ : ℝ) :
    HasSum (momentSeriesTerm 0 ℓ μ σ) ((Real.exp ((ℓ : ℝ) ^ 2 * σ ^ 2 / 2) - 1) / (ℓ : ℝ)) := by
  have hℓne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  refine ((hasSum_mul_momentSeriesTerm_zero_param ℓ μ σ).div_const (ℓ : ℝ)).congr_fun fun q ↦ ?_
  field_simp [hℓne]

/-- Summability of `momentSeriesTerm 0 ℓ μ σ` for all `ℓ : ℕ`, `μ σ : ℝ`. -/
theorem summable_momentSeriesTerm_zero_param (ℓ : ℕ) (μ σ : ℝ) :
    Summable (momentSeriesTerm 0 ℓ μ σ) := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    refine summable_of_ne_finset_zero (s := ∅) fun q _ ↦ ?_
    rcases q with _ | m
    · simp
    · rw [momentSeriesTerm_def, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        momentSeriesG_zero_param]
      simp
  · exact (hasSum_momentSeriesTerm_zero_param hℓ μ σ).summable

/-- Exact agreement of `kappaLogNormalMoment` and `momentSeriesRHS` at `κ = 0` (Eq. 33a). -/
theorem kappaLogNormalMoment_zero_param_eq_momentSeriesRHS (ℓ : ℕ) (μ σ : ℝ) :
    kappaLogNormalMoment ℓ 0 μ σ = momentSeriesRHS 0 ℓ μ σ := by
  rw [kappaLogNormalMoment_zero_param, momentSeriesRHS_def, zero_div, Real.kappaExp_zero_left]
  by_cases hℓ : ℓ = 0
  · subst hℓ; simp
  · rw [(hasSum_momentSeriesTerm_zero_param hℓ μ σ).tsum_eq,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hℓ), add_sub_cancel, ← Real.exp_add]

/-! ### 5. Refutation of Theorem 4 / Eq. (31a) -/

private lemma momentSeriesTerm_one_zero_one_eval (σ : ℝ) (q : ℕ) :
    momentSeriesTerm 1 1 0 σ q =
      if q = 0 then 0 else (σ ^ (2 * q) / ((q ! : ℝ) * 2 ^ q)) * Real.kappaExpPoly (2 * q) 1 := by
  rcases q with _ | m
  · simp
  · rw [momentSeriesTerm_def,
      momentSeriesG_zero_mean (by omega : 1 ≤ 2 * (m + 1)) 1 Nat.one_ne_zero]
    simp

private lemma abs_kappaExpPoly_two_mul_pos (q : ℕ) : 0 < |Real.kappaExpPoly (2 * q) 1| := by
  induction q with
  | zero => simp [Real.kappaExpPoly_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, Real.kappaExpPoly_add_two, abs_mul]
    rcases m with _ | k
    · simp [Real.kappaExpPoly_zero]
    · have hlt : (1 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * 1 ^ 2 := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hlt.ne)) ih

private lemma abs_momentSeriesTerm_one_zero_one_step {σ : ℝ} (hσ : 0 < σ) {q : ℕ} (hq : 1 ≤ q) :
    ((q : ℝ) * σ ^ 2 / 2) * |momentSeriesTerm 1 1 0 σ q| ≤
      |momentSeriesTerm 1 1 0 σ (q + 1)| := by
  rw [momentSeriesTerm_one_zero_one_eval, momentSeriesTerm_one_zero_one_eval]
  simp only [show q ≠ 0 by omega, Nat.succ_ne_zero, ↓reduceIte]
  rw [show 2 * (q + 1) = 2 * q + 2 by omega, Real.kappaExpPoly_add_two]
  simp only [abs_mul, abs_div]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hfac_abs : |1 - ((2 * q : ℕ) : ℝ) ^ 2 * 1 ^ 2| = 4 * (q : ℝ) ^ 2 - 1 := by
    have hgt : 1 ≤ ((2 * q : ℕ) : ℝ) ^ 2 * 1 ^ 2 := by push_cast; nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr hgt)]; push_cast; ring
  have hquad : (q : ℝ) * ((q : ℝ) + 1) ≤ 4 * (q : ℝ) ^ 2 - 1 := by nlinarith
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqfac : ((q + 1)! : ℝ) = ((q : ℝ) + 1) * (q ! : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac_abs, show σ ^ (2 * q + 2) = σ ^ (2 * q) * σ ^ 2 by ring, pow_succ 2 q, hqfac]
  simp only [abs_mul, abs_of_pos (sq_pos_of_pos hσ), abs_of_pos hqpos,
    abs_of_pos (by positivity : (0 : ℝ) < (q ! : ℝ)),
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ q),
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)),
    abs_of_pos (pow_pos hσ (2 * q))]
  calc
    (q : ℝ) * σ ^ 2 / 2 *
        (σ ^ (2 * q) / ((q ! : ℝ) * 2 ^ q) * |Real.kappaExpPoly (2 * q) 1|)
      = (σ ^ 2 / (2 * ((q : ℝ) + 1))) * ((q : ℝ) * ((q : ℝ) + 1)) *
          (σ ^ (2 * q) / ((q ! : ℝ) * 2 ^ q) * |Real.kappaExpPoly (2 * q) 1|) := by
          field_simp [hqpos.ne']
    _ ≤ (σ ^ 2 / (2 * ((q : ℝ) + 1))) * (4 * (q : ℝ) ^ 2 - 1) *
          (σ ^ (2 * q) / ((q ! : ℝ) * 2 ^ q) * |Real.kappaExpPoly (2 * q) 1|) := by gcongr
    _ = _ := by
          field_simp [hqpos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q),
            pow_ne_zero q (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- **Refutation of Theorem 4 Eq. (31a) (summability)**: at `(κ, ℓ, μ) = (1, 1, 0)` and for
every `σ > 0`, the series `momentSeriesTerm 1 1 0 σ` fails to converge (`¬ Summable`). -/
theorem not_summable_momentSeriesTerm {σ : ℝ} (hσ : 0 < σ) :
    ¬ Summable (momentSeriesTerm 1 1 0 σ) := by
  intro hsum
  let N : ℕ := Nat.ceil (2 / σ ^ 2) + 1
  have hN_bound : 1 ≤ (N : ℝ) * σ ^ 2 / 2 := by
    have hceil : 2 / σ ^ 2 ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hmul := mul_le_mul_of_nonneg_right hceil (sq_nonneg σ)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hσ).ne'] at hmul
    linarith
  have hposN : 0 < |momentSeriesTerm 1 1 0 σ N| := by
    rw [momentSeriesTerm_one_zero_one_eval]
    simp only [show N ≠ 0 by omega, ↓reduceIte]
    exact abs_pos.mpr (mul_ne_zero
      (div_ne_zero (pow_ne_zero (2 * N) hσ.ne')
        (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
          (pow_ne_zero N (two_ne_zero : (2 : ℝ) ≠ 0))))
      (abs_pos.mp (abs_kappaExpPoly_two_mul_pos N)))
  have hgeN : ∀ k : ℕ, |momentSeriesTerm 1 1 0 σ N| ≤ |momentSeriesTerm 1 1 0 σ (N + k)| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := abs_momentSeriesTerm_one_zero_one_step hσ (by omega : 1 ≤ N + k)
      have hfactor : 1 ≤ ((N + k : ℕ) : ℝ) * σ ^ 2 / 2 := by
        have hle : (N : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N k
        nlinarith [sq_nonneg σ]
      have hmul : |momentSeriesTerm 1 1 0 σ (N + k)| ≤
          (((N + k : ℕ) : ℝ) * σ ^ 2 / 2) * |momentSeriesTerm 1 1 0 σ (N + k)| := by
        nlinarith [abs_nonneg (momentSeriesTerm 1 1 0 σ (N + k))]
      exact ih.trans (hmul.trans (by simpa only [Nat.add_assoc] using hstep))
  have htend : Tendsto (fun n ↦ |momentSeriesTerm 1 1 0 σ n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hsum.tendsto_atTop_zero.abs
  have hev := (tendsto_order.mp htend).2 |momentSeriesTerm 1 1 0 σ N| hposN
  rw [eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  linarith [hgeN M, hM (N + M) (Nat.le_add_left M N)]

/-- Strict lower bound `1 < kappaLogNormalMoment 1 1 0 1` at `(ℓ, κ, μ, σ) = (1, 1, 0, 1)`. -/
theorem one_lt_kappaLogNormalMoment_one_zero_one : 1 < kappaLogNormalMoment 1 1 0 1 := by
  let v1 : ℝ≥0 := ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩
  have hv1 : v1 = 1 := NNReal.eq (by change (1 : ℝ) ^ 2 = 1; norm_num)
  have hm : kappaLogNormalMoment 1 1 0 1 = ∫ y, Real.kappaExp 1 y ∂gaussianReal 0 1 := by
    have h := kappaLogNormalMoment_eq_integral_gaussianReal 1 0 1 Nat.one_ne_zero
    change _ = ∫ y, Real.kappaExp (1 / ↑(1 : ℕ)) (↑(1 : ℕ) * y) ∂gaussianReal 0 v1 at h
    rw [hv1] at h; simpa using h
  have hint_k : Integrable (fun y : ℝ ↦ Real.kappaExp 1 y) (gaussianReal 0 1) := by
    have hi := integrable_kappaExp_pow_gaussianReal 1 0 1 1
    change Integrable (fun y : ℝ ↦ Real.kappaExp 1 y ^ 1) (gaussianReal 0 v1) at hi
    rw [hv1] at hi; simpa using hi
  have hint_id : Integrable (fun y : ℝ ↦ y) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable (by norm_num)
  have hk_eq : ∀ y : ℝ, Real.kappaExp 1 y - y - 1 = √(1 + y ^ 2) - 1 := fun y ↦ by
    rw [Real.kappaExp_of_ne_zero one_ne_zero, div_one, Real.rpow_one, one_pow, one_mul, one_mul]
    ring
  have hint_sub : Integrable (fun y : ℝ ↦ Real.kappaExp 1 y - y) (gaussianReal 0 1) :=
    hint_k.sub hint_id
  have hint_g : Integrable (fun y : ℝ ↦ √(1 + y ^ 2) - 1) (gaussianReal 0 1) :=
    (hint_sub.sub (integrable_const 1)).congr (ae_of_all _ hk_eq)
  have hid0 : ∫ y : ℝ, y ∂gaussianReal 0 1 = 0 := by simp
  have h1 : ∫ y : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by simp
  have hdiff : kappaLogNormalMoment 1 1 0 1 - 1 =
      ∫ y : ℝ, (√(1 + y ^ 2) - 1) ∂gaussianReal 0 1 := by
    calc kappaLogNormalMoment 1 1 0 1 - 1
        = (∫ y, Real.kappaExp 1 y ∂gaussianReal 0 1 - ∫ y, y ∂gaussianReal 0 1) -
            ∫ y, (1 : ℝ) ∂gaussianReal 0 1 := by rw [hm, hid0, h1]; ring
      _ = ∫ y, (Real.kappaExp 1 y - y - 1) ∂gaussianReal 0 1 := by
            rw [← integral_sub hint_k hint_id, ← integral_sub hint_sub (integrable_const 1)]
      _ = _ := integral_congr_ae (ae_of_all _ hk_eq)
  have hpdf : ∫ y : ℝ, (√(1 + y ^ 2) - 1) ∂gaussianReal 0 1 =
      ∫ y : ℝ, (√(1 + y ^ 2) - 1) * gaussianPDFReal 0 1 y := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  have hint_pdf : Integrable (fun y : ℝ ↦ (√(1 + y ^ 2) - 1) * gaussianPDFReal 0 1 y) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hint_g
    exact hint_g.congr (ae_of_all _ fun y ↦ by simp [toReal_gaussianPDF])
  have hpos_int : 0 < ∫ y : ℝ, (√(1 + y ^ 2) - 1) * gaussianPDFReal 0 1 y := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦
      mul_nonneg (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith [sq_nonneg y])))
        (gaussianPDFReal_nonneg 0 1 y)) hint_pdf]
    refine (isOpen_Ioi.measure_pos volume ⟨1, zero_lt_one⟩).trans_le (measure_mono fun y hy ↦ ?_)
    have hy0 : (0 : ℝ) < y := hy
    exact (mul_pos (sub_pos.mpr (Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hy0])))
      (gaussianPDFReal_pos 0 1 y one_ne_zero)).ne'
  linarith

/-- For every `σ > 0` and every candidate limit `s : ℝ`, `momentSeriesTerm 1 1 0 σ` does not
converge (`¬ HasSum`). -/
theorem not_hasSum_momentSeriesTerm_one_zero_one {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    ¬ HasSum (momentSeriesTerm 1 1 0 σ) s :=
  fun hs ↦ not_summable_momentSeriesTerm hσ hs.summable

/-- Combined refutation of Theorem 4 (`\label{theorem:power-series-moments}`, Eq. 31a) under all
standing parameter hypotheses `μ ≥ 0, σ ≥ 0, κ ≥ 0, 0 < ℓ` (per Section 2.1, L279). -/
theorem not_theorem_power_series_moments :
    ¬ (∀ μ σ κ : ℝ, 0 ≤ μ → 0 ≤ σ → 0 ≤ κ → ∀ ℓ : ℕ, 0 < ℓ →
        Summable (momentSeriesTerm κ ℓ μ σ) ∧
          kappaLogNormalMoment ℓ κ μ σ = momentSeriesRHS κ ℓ μ σ) := fun h ↦
  not_summable_momentSeriesTerm one_pos
    (h 0 1 1 le_rfl zero_le_one zero_le_one 1 Nat.one_pos).1

/-- Non-vacuity witness showing all hypotheses of Theorem 4 are jointly inhabited by a genuine
`IsKappaLogNormalRV` at `(κ, ℓ, μ, σ) = (1, 1, 0, 1)` where `1 < kappaLogNormalMoment 1 1 0 1`
while the moment series fails `Summable` and `HasSum`. -/
theorem momentSeries_counterexample_witness :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℕ) < 1 ∧
      IsKappaLogNormalRV (Real.kappaExp 1) (gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩)
        0 ⟨1 ^ 2, sq_nonneg 1⟩ 1 ∧
      ∫ y, (Real.kappaExp 1 y) ^ 1 ∂gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩ =
        kappaLogNormalMoment 1 1 0 1 ∧
      1 < kappaLogNormalMoment 1 1 0 1 ∧
      ¬ Summable (momentSeriesTerm 1 1 0 1) ∧
      (∀ s : ℝ, ¬ HasSum (momentSeriesTerm 1 1 0 1) s) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩)
      (gaussianReal 0 ⟨1 ^ 2, sq_nonneg 1⟩) := ⟨aemeasurable_id, Measure.map_id⟩
  exact ⟨le_rfl, zero_le_one, zero_le_one, Nat.one_pos, isKappaLogNormalRV_comp_kappaExp hlaw 1,
    integral_pow_of_isKappaLogNormalRV (isKappaLogNormalRV_comp_kappaExp hlaw 1) 1,
    one_lt_kappaLogNormalMoment_one_zero_one, not_summable_momentSeriesTerm one_pos,
    not_hasSum_momentSeriesTerm_one_zero_one one_pos⟩

/-! ### 6. Sharp Repairs: `σ = 0`, Polynomial Case `κ = 1/2`, and Finite Taylor Remainder -/

private lemma kappaLogNormalMoment_eq_integral_Q (ℓ : ℕ) (κ μ σ : ℝ) :
    kappaLogNormalMoment ℓ κ μ σ =
      ∫ y, Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · change kappaLogNormalMoment 0 κ μ σ = ∫ y, Real.kappaExp (κ / (0 : ℕ)) ((0 : ℕ) * y)
      ∂gaussianReal μ v
    simp
  · exact kappaLogNormalMoment_eq_integral_gaussianReal κ μ σ hℓ

private lemma integrable_Q_gaussianReal (ℓ : ℕ) (κ μ σ : ℝ) :
    Integrable (fun y : ℝ ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y))
      (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change Integrable (fun y : ℝ ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y)) (gaussianReal μ v)
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp
  · have hi := integrable_kappaExp_pow_gaussianReal κ μ σ ℓ
    change Integrable (fun y : ℝ ↦ Real.kappaExp κ y ^ ℓ) (gaussianReal μ v) at hi
    exact hi.congr (ae_of_all _ fun y ↦ Real.kappaExp_pow κ hℓ y)

/-- **Sharp Repair 1 (`σ = 0`)**: at zero standard deviation, `kappaLogNormalMoment ℓ κ μ 0 =
Real.kappaExp (κ / ℓ) (ℓ * μ)`. -/
theorem kappaLogNormalMoment_zero_sd (ℓ : ℕ) (κ μ : ℝ) :
    kappaLogNormalMoment ℓ κ μ 0 = Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) := by
  let v0 : ℝ≥0 := ⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩
  have hv0 : v0 = 0 := NNReal.eq (by change (0 : ℝ) ^ 2 = 0; norm_num)
  have hm := kappaLogNormalMoment_eq_integral_Q ℓ κ μ 0
  change _ = ∫ y, Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) ∂gaussianReal μ v0 at hm
  rw [hm, hv0, gaussianReal_zero_var, integral_dirac]

/-- At `σ = 0`, `momentSeriesTerm κ ℓ μ 0` is summable and `momentSeriesRHS κ ℓ μ 0` equals
`kappaLogNormalMoment ℓ κ μ 0`. -/
theorem kappaLogNormalMoment_zero_sd_eq_momentSeriesRHS (ℓ : ℕ) (κ μ : ℝ) :
    Summable (momentSeriesTerm κ ℓ μ 0) ∧
      kappaLogNormalMoment ℓ κ μ 0 = momentSeriesRHS κ ℓ μ 0 := by
  have hzero : ∀ q : ℕ, momentSeriesTerm κ ℓ μ 0 q = 0 := fun q ↦ by
    rcases q with _ | m <;> simp [momentSeriesTerm_def]
  refine ⟨summable_of_ne_finset_zero (s := ∅) fun q _ ↦ hzero q, ?_⟩
  rw [kappaLogNormalMoment_zero_sd, momentSeriesRHS_def,
    show (∑' q : ℕ, momentSeriesTerm κ ℓ μ 0 q) = 0 from by simp [hzero]]
  ring

/-- **Sharp Repair 2 (`κ = 1/2, ℓ = 1, μ = 0`)**: all higher even Taylor coefficients `g_{2q}`
for `q ≥ 2` vanish at `(1 / 2, 1, 0)`. -/
theorem momentSeriesG_half_one_zero_even {q : ℕ} (hq : 2 ≤ q) :
    momentSeriesG (2 * q) (1 / 2) 1 0 = 0 := by
  rw [momentSeriesG_zero_mean (by omega : 1 ≤ 2 * q) (1 / 2) Nat.one_ne_zero]
  simp only [Nat.cast_one, one_pow, one_mul, div_one]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  clear hq
  induction m with
  | zero =>
    rw [show 0 + 2 = 2 by omega, show 2 * 2 = 2 + 2 by omega, Real.kappaExpPoly_add_two]
    norm_num
  | succ m ih =>
    rw [show 2 * (m + 1 + 2) = 2 * (m + 2) + 2 by omega, Real.kappaExpPoly_add_two, ih, mul_zero]

/-- At `(κ, ℓ, μ) = (1 / 2, 1, 0)`, every `q ≥ 2` term of `momentSeriesTerm` vanishes. -/
theorem momentSeriesTerm_half_one_zero {q : ℕ} (hq : 2 ≤ q) (σ : ℝ) :
    momentSeriesTerm (1 / 2) 1 0 σ q = 0 := by
  rw [momentSeriesTerm_def, momentSeriesG_half_one_zero_even hq]
  simp

/-- At `(κ, ℓ, μ) = (1 / 2, 1, 0)`, the series has a single nonzero term at `q = 1` and sums to
`σ ^ 2 / 2`. -/
theorem hasSum_momentSeriesTerm_half_one_zero (σ : ℝ) :
    HasSum (momentSeriesTerm (1 / 2) 1 0 σ) (σ ^ 2 / 2) := by
  have hfin : HasSum (momentSeriesTerm (1 / 2) 1 0 σ)
      (∑ q ∈ Finset.range 2, momentSeriesTerm (1 / 2) 1 0 σ q) := by
    refine hasSum_sum_of_ne_finset_zero fun q hq ↦ ?_
    rw [Finset.mem_range, not_lt] at hq
    exact momentSeriesTerm_half_one_zero hq σ
  rw [Finset.sum_range_succ, Finset.sum_range_one, momentSeriesTerm_zero, zero_add,
    momentSeriesTerm_def, momentSeriesG_two] at hfin
  norm_num at hfin
  exact hfin

/-- Exact polynomial moment at `(κ, ℓ, μ) = (1 / 2, 1, 0)`: `m_{X;1}(1/2; 0, σ) = 1 + σ^2 / 2`,
matching `momentSeriesRHS (1 / 2) 1 0 σ`. -/
theorem kappaLogNormalMoment_half_one_zero (σ : ℝ) :
    kappaLogNormalMoment 1 (1 / 2) 0 σ = 1 + σ ^ 2 / 2 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hm := kappaLogNormalMoment_eq_integral_Q 1 (1 / 2) 0 σ
  change _ = ∫ y, Real.kappaExp ((1 / 2) / ↑(1 : ℕ)) (↑(1 : ℕ) * y) ∂gaussianReal 0 v at hm
  simp only [Nat.cast_one, div_one, one_mul] at hm
  have hquad : ∀ y : ℝ, Real.kappaExp (1 / 2) y = (1 + y ^ 2 / 2) + y * √(1 + y ^ 2 / 4) :=
    fun y ↦ by
      rw [Real.kappaExp_of_ne_zero (by norm_num), show (1 : ℝ) / (1 / 2) = (2 : ℕ) by norm_num,
        Real.rpow_natCast, show (1 / 2 : ℝ) ^ 2 * y ^ 2 = y ^ 2 / 4 by ring,
        add_sq, Real.sq_sqrt (by positivity)]
      ring
  have hint_sq : Integrable (fun y : ℝ ↦ y ^ 2 / 2) (gaussianReal 0 v) :=
    ((memLp_id_gaussianReal 2 (μ := 0) (v := v)).integrable_sq.congr
      (ae_of_all _ fun _ ↦ by simp)).div_const 2
  have hint_even : Integrable (fun y : ℝ ↦ 1 + y ^ 2 / 2) (gaussianReal 0 v) :=
    (integrable_const (1 : ℝ)).add hint_sq
  have hint_k : Integrable (fun y : ℝ ↦ Real.kappaExp (1 / 2) y) (gaussianReal 0 v) := by
    have hi := integrable_kappaExp_pow_gaussianReal (1 / 2) 0 σ 1
    change Integrable (fun y : ℝ ↦ Real.kappaExp (1 / 2) y ^ 1) (gaussianReal 0 v) at hi
    simpa using hi
  have hint_odd : Integrable (fun y : ℝ ↦ y * √(1 + y ^ 2 / 4)) (gaussianReal 0 v) :=
    (hint_k.sub hint_even).congr (ae_of_all _ fun y ↦ by dsimp; rw [hquad y]; ring)
  have hodd_zero : ∫ y, y * √(1 + y ^ 2 / 4) ∂gaussianReal 0 v = 0 := by
    have hmap : (gaussianReal (0 : ℝ) v).map (fun y ↦ -y) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    have hneg : ∫ y, y * √(1 + y ^ 2 / 4) ∂gaussianReal 0 v =
        ∫ y, -(y * √(1 + y ^ 2 / 4)) ∂gaussianReal 0 v := by
      conv_lhs => rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by simp)
    rw [integral_neg] at hneg; linarith
  have heven_val : ∫ y, (1 + y ^ 2 / 2) ∂gaussianReal 0 v = 1 + σ ^ 2 / 2 := by
    rw [integral_add (integrable_const (1 : ℝ)) hint_sq, integral_const, probReal_univ,
      smul_eq_mul, mul_one, integral_div]
    have hsq : ∫ y, y ^ 2 ∂gaussianReal 0 v = (v : ℝ) := by
      simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v 1
    rw [hsq]; change 1 + σ ^ 2 / 2 = 1 + σ ^ 2 / 2; rfl
  rw [hm, integral_congr_ae (ae_of_all _ hquad), integral_add hint_even hint_odd, heven_val,
    hodd_zero, add_zero]

/-- Exact equality `kappaLogNormalMoment 1 (1 / 2) 0 σ = momentSeriesRHS (1 / 2) 1 0 σ`. -/
theorem kappaLogNormalMoment_half_one_zero_eq_momentSeriesRHS (σ : ℝ) :
    kappaLogNormalMoment 1 (1 / 2) 0 σ = momentSeriesRHS (1 / 2) 1 0 σ := by
  rw [kappaLogNormalMoment_half_one_zero, momentSeriesRHS_def,
    (hasSum_momentSeriesTerm_half_one_zero σ).tsum_eq]
  simp

/-- **Sharp Repair 3 (Truncated Taylor expansion)**: order-`N` Taylor polynomial of
`y ↦ Real.kappaExp (κ / ℓ) (ℓ * y)` around `μ`. -/
def momentSeriesTaylorPoly (κ : ℝ) (ℓ : ℕ) (μ : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  taylorWithinEval (fun t ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * t)) N Set.univ μ y

/-- Definitional unfolding of `momentSeriesTaylorPoly`. -/
theorem momentSeriesTaylorPoly_def (κ : ℝ) (ℓ : ℕ) (μ : ℝ) (N : ℕ) (y : ℝ) :
    momentSeriesTaylorPoly κ ℓ μ N y =
      taylorWithinEval (fun t ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * t)) N Set.univ μ y := by
  rfl

/-- Explicit polynomial expansion of `momentSeriesTaylorPoly` via `iteratedDeriv`. -/
theorem momentSeriesTaylorPoly_eq_sum (κ : ℝ) (ℓ : ℕ) (μ : ℝ) (N : ℕ) (y : ℝ) :
    momentSeriesTaylorPoly κ ℓ μ N y =
      ∑ k ∈ Finset.range (N + 1),
        iteratedDeriv k (fun t ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * t)) μ / (k ! : ℝ) *
          (y - μ) ^ k := by
  rw [momentSeriesTaylorPoly_def, taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul]; ring

private lemma integrable_sub_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun y : ℝ ↦ (y - μ) ^ k) (gaussianReal μ v) := by
  have hdom : Integrable (fun y : ℝ ↦
      (k ! : ℝ) * (Real.exp (y - μ) + Real.exp (-(y - μ)))) (gaussianReal μ v) := by
    have he1 : Integrable (fun y : ℝ ↦ Real.exp (y - μ)) (gaussianReal μ v) := by
      have h := (integrable_exp_mul_gaussianReal (μ := μ) (v := v) 1).const_mul (Real.exp (-μ))
      refine h.congr (ae_of_all _ fun y ↦ ?_)
      dsimp; rw [one_mul, ← Real.exp_add]; ring_nf
    have he2 : Integrable (fun y : ℝ ↦ Real.exp (-(y - μ))) (gaussianReal μ v) := by
      have h := (integrable_exp_mul_gaussianReal (μ := μ) (v := v) (-1)).const_mul (Real.exp μ)
      refine h.congr (ae_of_all _ fun y ↦ ?_)
      dsimp; rw [← Real.exp_add]; ring_nf
    exact (he1.add he2).const_mul (k ! : ℝ)
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have habs_le : Real.exp |y - μ| ≤ Real.exp (y - μ) + Real.exp (-(y - μ)) := by
    rcases le_or_gt 0 (y - μ) with hy | hy
    · rw [abs_of_nonneg hy]; linarith [Real.exp_pos (-(y - μ))]
    · rw [abs_of_neg hy]; linarith [Real.exp_pos (y - μ)]
  have hmul := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
    (Real.pow_div_factorial_le_exp |y - μ| (abs_nonneg _) k)
  exact (hmul.trans (mul_le_mul_of_nonneg_right habs_le (Nat.cast_nonneg _))).trans_eq
    (mul_comm _ _)

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {ν : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {ν : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ y, (∑ i ∈ s, f i y) ∂ν = ∑ i ∈ s, ∫ y, f i y ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_range_two_mul_succ (M : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * M), f (k + 1) =
      ∑ k ∈ Finset.range M, (f (2 * k + 1) + f (2 * (k + 1))) := by
  induction M with
  | zero => simp
  | succ m ih =>
    conv_lhs =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, show 2 * m + 1 + 1 = 2 * (m + 1) by omega]
    rw [ih, Finset.sum_range_succ]; ring

/-- Expectation of the truncated Taylor polynomial `momentSeriesTaylorPoly κ ℓ μ (2 * M)` under
`gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩`. -/
theorem integral_momentSeriesTaylorPoly (κ : ℝ) (ℓ : ℕ) (μ σ : ℝ) (M : ℕ) :
    ∫ y, momentSeriesTaylorPoly κ ℓ μ (2 * M) y ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) *
        (1 + (ℓ : ℝ) * ∑ q ∈ Finset.range (M + 1), momentSeriesTerm κ ℓ μ σ q) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let Q : ℝ → ℝ := fun t ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * t)
  change ∫ y, momentSeriesTaylorPoly κ ℓ μ (2 * M) y ∂gaussianReal μ v = _
  rw [show momentSeriesTaylorPoly κ ℓ μ (2 * M) = fun y ↦
      ∑ k ∈ Finset.range (2 * M + 1), iteratedDeriv k Q μ / (k ! : ℝ) * (y - μ) ^ k from
      funext (momentSeriesTaylorPoly_eq_sum κ ℓ μ (2 * M)),
    integral_finset_sum' _ fun k _ ↦ (integrable_sub_pow_gaussianReal μ v k).const_mul _]
  have hmul : ∀ k ∈ Finset.range (2 * M + 1),
      ∫ y, iteratedDeriv k Q μ / (k ! : ℝ) * (y - μ) ^ k ∂gaussianReal μ v =
        iteratedDeriv k Q μ / (k ! : ℝ) * ∫ y, (y - μ) ^ k ∂gaussianReal μ v := fun k _ ↦
    integral_const_mul _ _
  rw [Finset.sum_congr rfl hmul, Finset.sum_range_succ',
    sum_range_two_mul_succ M (fun k ↦ iteratedDeriv k Q μ / (k ! : ℝ) * ∫ y, (y - μ) ^ k
      ∂gaussianReal μ v)]
  simp_rw [show ∀ k : ℕ, ∫ y, (y - μ) ^ (2 * k + 1) ∂gaussianReal μ v = 0 from
      fun k ↦ centered_gaussian_moment_odd μ σ k,
    mul_zero, zero_add]
  have heven : ∑ k ∈ Finset.range M,
      iteratedDeriv (2 * (k + 1)) Q μ / ((2 * (k + 1))! : ℝ) *
        ∫ y, (y - μ) ^ (2 * (k + 1)) ∂gaussianReal μ v =
      Q μ * ((ℓ : ℝ) * ∑ q ∈ Finset.range (M + 1), momentSeriesTerm κ ℓ μ σ q) := by
    rw [Finset.sum_range_succ', momentSeriesTerm_zero, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (taylor_moment_term_even κ ℓ μ σ (by omega : 1 ≤ k + 1)).trans (by ring)
  rw [heven]; simp [Q]; ring

/-- **Exact finite-order truncated Taylor remainder identity** for `kappaLogNormalMoment ℓ κ μ σ`:
for every `M : ℕ`, `kappaLogNormalMoment ℓ κ μ σ` equals the truncated order-`2M` series plus
the exact Gaussian expectation of the Taylor remainder `Q(y) - P_{2M}(y)`. -/
theorem kappaLogNormalMoment_eq_taylor_add_remainder (κ : ℝ) (ℓ : ℕ) (μ σ : ℝ) (M : ℕ) :
    kappaLogNormalMoment ℓ κ μ σ =
      Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * μ) *
          (1 + (ℓ : ℝ) * ∑ q ∈ Finset.range (M + 1), momentSeriesTerm κ ℓ μ σ q) +
        ∫ y, (Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) - momentSeriesTaylorPoly κ ℓ μ (2 * M) y)
          ∂gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let Q : ℝ → ℝ := fun t ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * t)
  have hint_Q : Integrable Q (gaussianReal μ v) := integrable_Q_gaussianReal ℓ κ μ σ
  have hint_P : Integrable (momentSeriesTaylorPoly κ ℓ μ (2 * M)) (gaussianReal μ v) := by
    rw [show momentSeriesTaylorPoly κ ℓ μ (2 * M) = fun y ↦
      ∑ k ∈ Finset.range (2 * M + 1), iteratedDeriv k Q μ / (k ! : ℝ) * (y - μ) ^ k from
      funext (momentSeriesTaylorPoly_eq_sum κ ℓ μ (2 * M))]
    exact integrable_finset_sum' _ fun k _ ↦ (integrable_sub_pow_gaussianReal μ v k).const_mul _
  have hint_rem : Integrable (fun y ↦ Q y - momentSeriesTaylorPoly κ ℓ μ (2 * M) y)
      (gaussianReal μ v) := hint_Q.sub hint_P
  have hm := kappaLogNormalMoment_eq_integral_Q ℓ κ μ σ
  have hi := integral_momentSeriesTaylorPoly κ ℓ μ σ M
  change _ = ∫ y, Q y ∂gaussianReal μ v at hm
  change ∫ y, momentSeriesTaylorPoly κ ℓ μ (2 * M) y ∂gaussianReal μ v = _ at hi
  change _ = _ + ∫ y, (Q y - momentSeriesTaylorPoly κ ℓ μ (2 * M) y) ∂gaussianReal μ v
  rw [hm, ← hi, ← integral_add hint_P hint_rem]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

private lemma contDiff_Q (κ : ℝ) (ℓ : ℕ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * t)) :=
  (Real.contDiff_kappaExp (κ / ℓ)).comp (contDiff_const.mul contDiff_id)

/-- Pointwise Taylor remainder bound on `[a, b]` around `a` via `taylor_mean_remainder_bound`. -/
theorem kappaExp_div_mul_taylor_remainder_bound_Icc (κ : ℝ) (ℓ : ℕ) {a b C y : ℝ} (hab : a ≤ b)
    (hy : y ∈ Set.Icc a b) (N : ℕ)
    (hC : ∀ t ∈ Set.Icc a b,
      |iteratedDeriv (N + 1) (fun s ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * s)) t| ≤ C) :
    |Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) - momentSeriesTaylorPoly κ ℓ a N y| ≤
      C * (y - a) ^ (N + 1) / (N ! : ℝ) := by
  let Q : ℝ → ℝ := fun t ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * t)
  have hQ_cd : ContDiff ℝ ∞ Q := contDiff_Q κ ℓ
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [Set.Icc_self, Set.mem_singleton_iff] at hy
    subst hy
    rw [momentSeriesTaylorPoly_def, taylorWithinEval_self, sub_self, abs_zero]
    simp
  · have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
    have hpoly : momentSeriesTaylorPoly κ ℓ a N y = taylorWithinEval Q N (Set.Icc a b) a y := by
      rw [momentSeriesTaylorPoly_def, taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_univ, iteratedDerivWithin_eq_iteratedDeriv hu
        (hQ_cd.contDiffAt.of_le (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞))
        (Set.left_mem_Icc.mpr hab)]
    rw [hpoly]
    refine taylor_mean_remainder_bound
      (hQ_cd.contDiffOn.of_le (by simp : (((N + 1 : ℕ) : WithTop ℕ∞)) ≤ ∞)) hy fun t ht ↦ ?_
    rw [Real.norm_eq_abs, iteratedDerivWithin_eq_iteratedDeriv hu
      (hQ_cd.contDiffAt.of_le (by simp : (((N + 1 : ℕ) : WithTop ℕ∞)) ≤ ∞)) ht]
    exact hC t ht

/-- Symmetric Lagrange Taylor remainder bound on `[μ - R, μ + R]` around `μ`. -/
theorem kappaExp_div_mul_taylor_remainder_bound_ball (κ : ℝ) (ℓ : ℕ) (μ : ℝ) {R C y : ℝ}
    (hy : |y - μ| ≤ R) (N : ℕ)
    (hC : ∀ t ∈ Set.Icc (μ - R) (μ + R),
      |iteratedDeriv (N + 1) (fun s ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * s)) t| ≤ C) :
    |Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * y) - momentSeriesTaylorPoly κ ℓ μ N y| ≤
      C * |y - μ| ^ (N + 1) / ((N + 1)! : ℝ) := by
  let Q : ℝ → ℝ := fun t ↦ Real.kappaExp (κ / ℓ) ((ℓ : ℝ) * t)
  have hQ_cd : ContDiff ℝ ∞ Q := contDiff_Q κ ℓ
  rcases eq_or_ne μ y with rfl | hne
  · simp [momentSeriesTaylorPoly_def]
  · have hu : UniqueDiffOn ℝ (Set.uIcc μ y) := uniqueDiffOn_uIcc hne
    have hpoly : momentSeriesTaylorPoly κ ℓ μ N y = taylorWithinEval Q N (Set.uIcc μ y) μ y := by
      rw [momentSeriesTaylorPoly_def, taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_univ, iteratedDerivWithin_eq_iteratedDeriv hu
        (hQ_cd.contDiffAt.of_le (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)) Set.left_mem_uIcc]
    obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne
      (hQ_cd.contDiffOn.of_le (by simp : (((N + 1 : ℕ) : WithTop ℕ∞)) ≤ ∞))
    have hx'_ball : x' ∈ Set.Icc (μ - R) (μ + R) := by
      have hy_ball : y ∈ Set.Icc (μ - R) (μ + R) := by
        have h := abs_le.mp hy; exact ⟨by linarith, by linarith⟩
      have hμ_ball : μ ∈ Set.Icc (μ - R) (μ + R) := by
        have hR : 0 ≤ R := (abs_nonneg _).trans hy
        exact ⟨by linarith, by linarith⟩
      exact Set.uIcc_subset_Icc hμ_ball hy_ball (Set.Ioo_subset_Icc_self hx')
    rw [hpoly, hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC x' hx'_ball) (pow_nonneg (abs_nonneg _) _))
      (Nat.cast_nonneg _)

end Papers.arxiv_2505_14713
