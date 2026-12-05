module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Steven D Miller,
"The Kelly Criterion And Utility Function Optimisation For Stochastic Binary Games:
Submartingale And Supermartingale Regimes", arXiv:2502.16859 (v1),
https://arxiv.org/abs/2502.16859. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2502_16859.MartingaleRegimes

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Wealth Volatility, Small-Fraction Taylor Estimates, and Fractional Kelly Strategies

This module formalizes Sections 5 and 6 (along with the exact second-moment and variance formulas
referenced at the start of Appendix A, lines 940–1060) of Steven D Miller, *The Kelly Criterion
And Utility Function Optimisation For Stochastic Binary Games: Submartingale And Supermartingale
Regimes* (`arXiv:2502.16859v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Exact moments, variance, and volatility**: `integral_sq_kellyWealth`, `variance_kellyWealth`,
  `sqrt_variance_kellyWealth`, `variance_kellyWealth_kellyFraction`,
  `sqrt_variance_kellyWealth_kellyFraction`.
- **Small-fraction expansions of wealth**: `linearKellyWealth`, `quadraticKellyWealth`,
  `quadraticKellyWealth_eq_winCount_lossCount`, `isBigO_kellyWealth_sub_quadraticKellyWealth`,
  `isBigO_kellyWealth_sub_linearKellyWealth`, `integral_linearKellyWealth`,
  `errata_lem_5_1_quadratic_coeff_error`, `errata_lem_5_1_measureReal_pos`.
- **Linear-estimate variance, volatility, and small-`F` asymptotics**:
  `variance_linearKellyWealth`, `sqrt_variance_linearKellyWealth`,
  `variance_linearApprox_of_indepFun_binomial`, `sqrt_variance_linearApprox_of_indepFun_binomial`,
  `isBigO_variance_kellyWealth_sub_linear`, `tendsto_variance_kellyWealth_div_sq`,
  `errata_prop_5_2_missing_F_sq_and_factor_two`, `variance_linearKellyWealth_kellyFraction`,
  `variance_linearKellyWealth_kellyFraction_eq_quartic`,
  `sqrt_variance_linearKellyWealth_kellyFraction`,
  `variance_linearApprox_kellyFraction_of_indepFun_binomial`,
  `variance_linearKellyWealth_kellyFraction_lt`, `errata_cor_5_3_ratio_tendsto_zero`.
- **Fractional Kelly strategies and growth–volatility trade-off**:
  `fractionalKellyFraction`, `fractionalKellyFraction_eq_mul_edge`,
  `kellyBet_fractionalKellyFraction`, `fractionalKellyFraction_two_thirds_515_div_1000`,
  `fractionalKellyFraction_two_thirds_thirteen_twentyfifths`,
  `fractionalKellyFraction_mem_Ioo_kellyFraction`,
  `fractionalKellyFraction_mem_Ioo_of_mem_Ico_half`,
  `fractionalKellyFraction_mem_Ioo_criticalFraction`, `kellyUtility_fractionalKellyFraction_pos`,
  `kellyUtility_fractionalKellyFraction_lt`, `mul_kellyUtility_lt_fractionalKellyFraction`,
  `strictMonoOn_kellyUtility_fractionalKellyFraction`,
  `submartingale_kellyWealth_fractionalKellyFraction`,
  `submartingale_logKellyWealth_fractionalKellyFraction`, `strictMonoOn_integral_kellyWealth`,
  `integral_kellyWealth_fractionalKellyFraction_lt`, `strictMonoOn_variance_kellyWealth`,
  `strictMonoOn_sqrt_variance_kellyWealth`, `variance_kellyWealth_fractionalKellyFraction_lt`,
  `sqrt_variance_kellyWealth_fractionalKellyFraction_lt`,
  `fractionalKelly_growth_volatility_tradeoff`.

## Source correspondence

- **Appendix A intro (`KELLYBINARYFINAL.tex:1059-1060`)**: `integral_sq_kellyWealth`,
  `variance_kellyWealth`, `sqrt_variance_kellyWealth`, `variance_kellyWealth_kellyFraction`,
  `sqrt_variance_kellyWealth_kellyFraction`.
- **Lemma 5.1 (`KELLYBINARYFINAL.tex:943-984`)**: `linearKellyWealth`, `quadraticKellyWealth`,
  `quadraticKellyWealth_eq_winCount_lossCount`, `isBigO_kellyWealth_sub_quadraticKellyWealth`,
  `isBigO_kellyWealth_sub_linearKellyWealth`, `integral_linearKellyWealth`,
  `errata_lem_5_1_quadratic_coeff_error`, `errata_lem_5_1_measureReal_pos`.
- **Proposition 5.2 (`KELLYBINARYFINAL.tex:985-1005`)**: `variance_linearKellyWealth`,
  `sqrt_variance_linearKellyWealth`, `variance_linearApprox_of_indepFun_binomial`,
  `isBigO_variance_kellyWealth_sub_linear`, `tendsto_variance_kellyWealth_div_sq`,
  `errata_prop_5_2_missing_F_sq_and_factor_two`.
- **Corollary 5.3 (`KELLYBINARYFINAL.tex:1006-1024`)**: `variance_linearKellyWealth_kellyFraction`,
  `variance_linearKellyWealth_kellyFraction_eq_quartic`,
  `sqrt_variance_linearKellyWealth_kellyFraction`,
  `variance_linearApprox_kellyFraction_of_indepFun_binomial`,
  `variance_linearKellyWealth_kellyFraction_lt`, `errata_cor_5_3_ratio_tendsto_zero`.
- **Section 6, Proposition 6.1 & Figures 5–6 (`KELLYBINARYFINAL.tex:1025-1055`)**:
  `fractionalKellyFraction`, `kellyBet_fractionalKellyFraction`,
  `fractionalKellyFraction_two_thirds_515_div_1000`,
  `fractionalKellyFraction_two_thirds_thirteen_twentyfifths`,
  `kellyUtility_fractionalKellyFraction_pos`, `kellyUtility_fractionalKellyFraction_lt`,
  `mul_kellyUtility_lt_fractionalKellyFraction`,
  `submartingale_kellyWealth_fractionalKellyFraction`,
  `integral_kellyWealth_fractionalKellyFraction_lt`, `strictMonoOn_variance_kellyWealth`,
  `sqrt_variance_kellyWealth_fractionalKellyFraction_lt`,
  `fractionalKelly_growth_volatility_tradeoff`.
-/

public section

namespace Papers.arxiv_2502_16859

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Exact second moment, variance, and volatility of proportional-betting wealth -/

section ExactMomentsAndVolatility

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

private lemma integral_kellyWealth_eq (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    P[kellyWealth W₀ F Z N] = W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N := by
  let _ : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
  induction N with
  | zero =>
    rw [funext (kellyWealth_zero W₀ F Z), integral_const, probReal_univ, one_smul, pow_zero,
      mul_one]
  | succ n ih =>
    have hind : IndepFun (kellyWealth W₀ F Z n) (fun ω ↦ 1 + F * Z n ω) P :=
      (indepFun_kellyWealth_step hindep hZ W₀ F n).comp measurable_id
        (by fun_prop : Measurable fun x : ℝ ↦ 1 + F * x)
    have hmW := (aemeasurable_kellyWealth (fun i ↦ (hZ i).aemeasurable) W₀ F n).aestronglyMeasurable
    have hmZ : AEStronglyMeasurable (fun ω ↦ 1 + F * Z n ω) P :=
      (aemeasurable_const.add (aemeasurable_const.mul (hZ n).aemeasurable)).aestronglyMeasurable
    have hstep : P[fun ω ↦ 1 + F * Z n ω] = 1 + F * (2 * (p : ℝ) - 1) := by
      rw [integral_add (integrable_const 1)
          ((integrable_of_hasLaw_bernoulli_pm_one (hZ n)).const_mul F),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_of_hasLaw_bernoulli_pm_one (hZ n)]
    rw [funext (kellyWealth_succ_mul W₀ F Z n),
      show (fun ω ↦ kellyWealth W₀ F Z n ω * (1 + F * Z n ω)) =
        kellyWealth W₀ F Z n * fun ω ↦ 1 + F * Z n ω from rfl,
      hind.integral_mul_eq_mul_integral hmW hmZ, ih, hstep, pow_succ, mul_assoc]

/-- Exact second moment `W₀ ^ 2 * (1 + 2 * F * (2 * p - 1) + F ^ 2) ^ N` of proportional-betting
wealth after `N` independent `{1, -1}` binary trials with win probability `p`. -/
theorem integral_sq_kellyWealth (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    P[fun ω ↦ (kellyWealth W₀ F Z N ω) ^ 2] =
      W₀ ^ 2 * (1 + 2 * F * (2 * (p : ℝ) - 1) + F ^ 2) ^ N := by
  let _ : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
  induction N with
  | zero => simp [integral_const]
  | succ n ih =>
    have hmul : (fun ω ↦ (kellyWealth W₀ F Z (n + 1) ω) ^ 2) =
        (fun ω ↦ (kellyWealth W₀ F Z n ω) ^ 2) * (fun ω ↦ (1 + F * Z n ω) ^ 2) := by
      funext ω; rw [Pi.mul_apply, kellyWealth_succ_mul, mul_pow]
    have hind : IndepFun (fun ω ↦ (kellyWealth W₀ F Z n ω) ^ 2)
        (fun ω ↦ (1 + F * Z n ω) ^ 2) P :=
      (indepFun_kellyWealth_step hindep hZ W₀ F n).comp
        (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)
        (by fun_prop : Measurable fun x : ℝ ↦ (1 + F * x) ^ 2)
    have hmW := ((aemeasurable_kellyWealth (fun i ↦ (hZ i).aemeasurable) W₀ F n).pow_const
      2).aestronglyMeasurable
    have hmZ : AEStronglyMeasurable (fun ω ↦ (1 + F * Z n ω) ^ 2) P :=
      ((aemeasurable_const.add
        (aemeasurable_const.mul (hZ n).aemeasurable)).pow_const 2).aestronglyMeasurable
    have hstep : P[fun ω ↦ (1 + F * Z n ω) ^ 2] = 1 + 2 * F * (2 * (p : ℝ) - 1) + F ^ 2 := by
      change P[(fun x : ℝ ↦ (1 + F * x) ^ 2) ∘ Z n] = _
      rw [(hZ n).integral_comp (f := fun x : ℝ ↦ (1 + F * x) ^ 2) (by fun_prop),
        integral_bernoulliMeasure]
      simp only [smul_eq_mul]; ring
    rw [hmul, hind.integral_mul_eq_mul_integral hmW hmZ, ih, hstep, pow_succ]
    ring

/-- Exact variance of proportional-betting wealth `kellyWealth W₀ F Z N` after `N` independent
`{1, -1}` binary trials with win probability `p`. -/
theorem variance_kellyWealth (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    Var[kellyWealth W₀ F Z N; P] =
      W₀ ^ 2 * ((1 + 2 * F * (2 * (p : ℝ) - 1) + F ^ 2) ^ N -
        (1 + F * (2 * (p : ℝ) - 1)) ^ (2 * N)) := by
  let _ : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
  rw [variance_eq_sub (memLp_kellyWealth hZ W₀ F N), Pi.pow_def,
    integral_sq_kellyWealth hindep hZ W₀ F N, integral_kellyWealth_eq hindep hZ W₀ F N,
    mul_pow, ← pow_mul, Nat.mul_comm N 2]
  ring

/-- Exact volatility (standard deviation) of proportional-betting wealth `kellyWealth W₀ F Z N`. -/
theorem sqrt_variance_kellyWealth (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    Real.sqrt (Var[kellyWealth W₀ F Z N; P]) =
      |W₀| * Real.sqrt ((1 + 2 * F * (2 * (p : ℝ) - 1) + F ^ 2) ^ N -
        (1 + F * (2 * (p : ℝ) - 1)) ^ (2 * N)) := by
  rw [variance_kellyWealth hindep hZ W₀ F N, Real.sqrt_mul (sq_nonneg W₀), Real.sqrt_sq_eq_abs]

/-- Exact variance of wealth at the full Kelly betting fraction `kellyFraction p`. -/
theorem variance_kellyWealth_kellyFraction (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    Var[kellyWealth W₀ (kellyFraction p) Z N; P] =
      W₀ ^ 2 * ((1 + 3 * (2 * (p : ℝ) - 1) ^ 2) ^ N -
        (1 + (2 * (p : ℝ) - 1) ^ 2) ^ (2 * N)) := by
  rw [variance_kellyWealth hindep hZ W₀ (kellyFraction p) N, kellyFraction_eq_two_mul_sub_one]
  ring

/-- Exact volatility of wealth at the full Kelly betting fraction `kellyFraction p`. -/
theorem sqrt_variance_kellyWealth_kellyFraction (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    Real.sqrt (Var[kellyWealth W₀ (kellyFraction p) Z N; P]) =
      |W₀| * Real.sqrt ((1 + 3 * (2 * (p : ℝ) - 1) ^ 2) ^ N -
        (1 + (2 * (p : ℝ) - 1) ^ 2) ^ (2 * N)) := by
  rw [variance_kellyWealth_kellyFraction hindep hZ W₀ N, Real.sqrt_mul (sq_nonneg W₀),
    Real.sqrt_sq_eq_abs]

end ExactMomentsAndVolatility

/-! ### First- and second-order small-fraction Taylor expansions of wealth -/

section SmallFractionTaylor

variable {Ω : Type*}

/-- First-order small-fraction approximation `W₀ * (1 + F * netWins Z N ω)` to
`kellyWealth W₀ F Z N ω`. -/
noncomputable def linearKellyWealth (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  W₀ * (1 + F * netWins Z N ω)

/-- Unfolded formula for `linearKellyWealth`. -/
theorem linearKellyWealth_def (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    linearKellyWealth W₀ F Z N ω = W₀ * (1 + F * netWins Z N ω) := by
  rfl

/-- At trial `0`, `linearKellyWealth` equals initial wealth `W₀`. -/
@[simp, grind =]
theorem linearKellyWealth_zero (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    linearKellyWealth W₀ F Z 0 ω = W₀ := by
  simp [linearKellyWealth_def]

/-- At zero betting fraction `F = 0`, `linearKellyWealth` equals initial wealth `W₀`. -/
@[simp, grind =]
theorem linearKellyWealth_zero_fraction (W₀ : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    linearKellyWealth W₀ 0 Z N ω = W₀ := by
  simp [linearKellyWealth_def]

/-- Second-order small-fraction approximation
`W₀ * (1 + F * netWins Z N ω + 1 / 2 * ((netWins Z N ω) ^ 2 - N) * F ^ 2)` to
`kellyWealth W₀ F Z N ω`. -/
noncomputable def quadraticKellyWealth (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  W₀ * (1 + F * netWins Z N ω + 1 / 2 * ((netWins Z N ω) ^ 2 - (N : ℝ)) * F ^ 2)

/-- Unfolded formula for `quadraticKellyWealth`. -/
theorem quadraticKellyWealth_def (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    quadraticKellyWealth W₀ F Z N ω =
      W₀ * (1 + F * netWins Z N ω + 1 / 2 * ((netWins Z N ω) ^ 2 - (N : ℝ)) * F ^ 2) := by
  rfl

/-- At trial `0`, `quadraticKellyWealth` equals initial wealth `W₀`. -/
@[simp, grind =]
theorem quadraticKellyWealth_zero (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    quadraticKellyWealth W₀ F Z 0 ω = W₀ := by
  simp [quadraticKellyWealth_def]

/-- At zero betting fraction `F = 0`, `quadraticKellyWealth` equals initial wealth `W₀`. -/
@[simp, grind =]
theorem quadraticKellyWealth_zero_fraction (W₀ : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    quadraticKellyWealth W₀ 0 Z N ω = W₀ := by
  simp [quadraticKellyWealth_def]

/-- Binomial-expansion representation of `quadraticKellyWealth` in terms of `winCount` and
`lossCount` whenever the first `N` outcomes lie in `{1, -1}`. -/
theorem quadraticKellyWealth_eq_winCount_lossCount (W₀ F : ℝ) {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    quadraticKellyWealth W₀ F Z N ω =
      W₀ * (1 + F * ((winCount Z N ω : ℝ) - (lossCount Z N ω : ℝ)) +
        (1 / 2 * (winCount Z N ω : ℝ) * ((winCount Z N ω : ℝ) - 1) +
          1 / 2 * (lossCount Z N ω : ℝ) * ((lossCount Z N ω : ℝ) - 1) -
          (winCount Z N ω : ℝ) * (lossCount Z N ω : ℝ)) * F ^ 2) := by
  have hsum : (winCount Z N ω : ℝ) + (lossCount Z N ω : ℝ) = N := by
    exact_mod_cast winCount_add_lossCount_eq hZ
  rw [quadraticKellyWealth_def, netWins_def, ← hsum]
  ring

private lemma netWins_succ_of_eq_one_or_neg_one {Z : ℕ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (h : Z n ω = 1 ∨ Z n ω = -1) :
    netWins Z (n + 1) ω = netWins Z n ω + Z n ω := by
  rcases h with h1 | hneg1
  · simp [netWins_succ, h1, (by norm_num : (1 : ℝ) ≠ -1)]
  · simp [netWins_succ, hneg1, (by norm_num : (-1 : ℝ) ≠ 1), sub_eq_add_neg]

private lemma isBigO_of_continuous_mul_pow {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun F ↦ g F * F ^ k) (fun F ↦ F ^ k) := by
  have hev : ∀ᶠ F in 𝓝 (0 : ℝ), ‖g F‖ ≤ ‖g 0‖ + 1 := by
    filter_upwards [hg.continuousAt.eventually (Metric.ball_mem_nhds (g 0) zero_lt_one)] with F hF
    rw [dist_eq_norm] at hF
    linarith [norm_sub_norm_le (g F) (g 0)]
  refine Asymptotics.IsBigO.of_bound (‖g 0‖ + 1) ?_
  filter_upwards [hev] with F hF
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hF (norm_nonneg _)

/-- Second-order Taylor remainder bound: on any path whose first `N` outcomes lie in `{1, -1}`,
`kellyWealth W₀ F Z N ω - quadraticKellyWealth W₀ F Z N ω = O(F ^ 3)` as `F → 0`. -/
theorem isBigO_kellyWealth_sub_quadraticKellyWealth (W₀ : ℝ) {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun F ↦ kellyWealth W₀ F Z N ω - quadraticKellyWealth W₀ F Z N ω)
      (fun F ↦ F ^ 3) := by
  suffices ∃ g : ℝ → ℝ, Continuous g ∧ ∀ F,
      kellyWealth W₀ F Z N ω - quadraticKellyWealth W₀ F Z N ω = g F * F ^ 3 by
    obtain ⟨g, hg, heq⟩ := this
    exact (isBigO_of_continuous_mul_pow hg 3).congr_left fun F ↦ (heq F).symm
  induction N with
  | zero => exact ⟨fun _ ↦ 0, continuous_const, fun F ↦ by simp⟩
  | succ n ih =>
    obtain ⟨g, hg, ihg⟩ := ih fun i hi ↦ hZ i (Nat.lt_succ_of_lt hi)
    have hzn := hZ n (Nat.lt_succ_self n)
    have hzn_sq : (Z n ω) ^ 2 = 1 := by rcases hzn with h | h <;> simp [h]
    have hnw := netWins_succ_of_eq_one_or_neg_one hzn
    refine ⟨fun F ↦ g F * (1 + F * Z n ω) + 1 / 2 * W₀ * Z n ω * ((netWins Z n ω) ^ 2 - n),
      by fun_prop, fun F ↦ ?_⟩
    have hstep := ihg F
    rw [kellyWealth_succ_mul, quadraticKellyWealth_def, hnw, Nat.cast_add, Nat.cast_one]
    rw [quadraticKellyWealth_def] at hstep
    linear_combination (1 + F * Z n ω) * hstep - (1 / 2 * W₀ * F ^ 2) * hzn_sq

/-- First-order Taylor remainder bound: on any path whose first `N` outcomes lie in `{1, -1}`,
`kellyWealth W₀ F Z N ω - linearKellyWealth W₀ F Z N ω = O(F ^ 2)` as `F → 0`. -/
theorem isBigO_kellyWealth_sub_linearKellyWealth (W₀ : ℝ) {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun F ↦ kellyWealth W₀ F Z N ω - linearKellyWealth W₀ F Z N ω)
      (fun F ↦ F ^ 2) := by
  have hcube : Asymptotics.IsBigO (𝓝 (0 : ℝ)) (fun F : ℝ ↦ F ^ 3) (fun F : ℝ ↦ F ^ 2) :=
    (isBigO_of_continuous_mul_pow continuous_id 2).congr_left fun F ↦ by simp; ring
  have h1 := (isBigO_kellyWealth_sub_quadraticKellyWealth W₀ hZ).trans hcube
  have h2 := (Asymptotics.isBigO_refl (fun F : ℝ ↦ F ^ 2) (𝓝 0)).const_mul_left
    (1 / 2 * W₀ * ((netWins Z N ω) ^ 2 - (N : ℝ)))
  refine (h1.add h2).congr_left fun F ↦ ?_
  rw [quadraticKellyWealth_def, linearKellyWealth_def]; ring

/-- Expected value `W₀ * (1 + N * F * (2 * p - 1))` of the first-order wealth approximation
`linearKellyWealth W₀ F Z N` after `N` independent binary trials. -/
theorem integral_linearKellyWealth [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ}
    {p : unitInterval} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    P[linearKellyWealth W₀ F Z N] = W₀ * (1 + (N : ℝ) * F * (2 * (p : ℝ) - 1)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hint : Integrable (netWins Z N) P :=
    ((memLp_cast_winCount hindep hZ N).integrable one_le_two).sub
      ((memLp_cast_lossCount hindep hZ N).integrable one_le_two)
  rw [funext (linearKellyWealth_def W₀ F Z N), integral_const_mul,
    integral_add (integrable_const 1) (hint.const_mul F), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_netWins hindep hZ N]
  ring

/-- On a two-trial alternating path (`Z 0 ω = 1`, `Z 1 ω = -1`) with `W₀ ≠ 0`, replacing the
quadratic coefficient by `1 / 2 * U * (U - 1) - 1 / 2 * V * (V - 1)` leaves a nonzero `-W₀ * F ^ 2`
residual that is not `O(F ^ 3)` as `F → 0`. -/
theorem errata_lem_5_1_quadratic_coeff_error {W₀ : ℝ} {Z : ℕ → Ω → ℝ} {ω : Ω}
    (hW₀ : W₀ ≠ 0) (h0 : Z 0 ω = 1) (h1 : Z 1 ω = -1) :
    ¬ Asymptotics.IsBigO (𝓝 (0 : ℝ))
        (fun F ↦ kellyWealth W₀ F Z 2 ω -
          W₀ * (1 + F * ((winCount Z 2 ω : ℝ) - (lossCount Z 2 ω : ℝ)) +
            F ^ 2 * (1 / 2 * (winCount Z 2 ω : ℝ) * ((winCount Z 2 ω : ℝ) - 1) -
              1 / 2 * (lossCount Z 2 ω : ℝ) * ((lossCount Z 2 ω : ℝ) - 1))))
        (fun F ↦ F ^ 3) := by
  have hU : winCount Z 2 ω = 1 := by
    simp [winCount_succ, winCount_zero, h0, h1, (by norm_num : (-1 : ℝ) ≠ 1)]
  have hV : lossCount Z 2 ω = 1 := by
    simp [lossCount_succ, lossCount_zero, h0, h1, (by norm_num : (1 : ℝ) ≠ -1)]
  have hres : (fun F ↦ kellyWealth W₀ F Z 2 ω -
      W₀ * (1 + F * ((winCount Z 2 ω : ℝ) - (lossCount Z 2 ω : ℝ)) +
        F ^ 2 * (1 / 2 * (winCount Z 2 ω : ℝ) * ((winCount Z 2 ω : ℝ) - 1) -
          1 / 2 * (lossCount Z 2 ω : ℝ) * ((lossCount Z 2 ω : ℝ) - 1)))) =
      fun F ↦ -W₀ * F ^ 2 := by
    funext F
    rw [kellyWealth_succ_mul, kellyWealth_succ_mul, kellyWealth_zero, h0, h1, hU, hV]
    norm_num; ring
  rw [hres]
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hC
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let F₀ : ℝ := min (ε / 2) (|W₀| / (2 * M))
  have hF₀_pos : 0 < F₀ := lt_min (half_pos hε) (div_pos (abs_pos.mpr hW₀) (by positivity))
  have hbound := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hF₀_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hε))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hF₀_pos),
    abs_of_pos (pow_pos hF₀_pos 3), show F₀ ^ 3 = F₀ * F₀ ^ 2 by ring, ← mul_assoc] at hbound
  have hle1 : |W₀| ≤ C * F₀ := le_of_mul_le_mul_right hbound (sq_pos_of_pos hF₀_pos)
  have hle2 : C * F₀ ≤ |W₀| / 2 := by
    calc C * F₀ ≤ M * (|W₀| / (2 * M)) :=
          (mul_le_mul_of_nonneg_right (le_max_left C 1) hF₀_pos.le).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le)
      _ = |W₀| / 2 := by field_simp [hM_pos.ne']
  linarith [abs_pos.mpr hW₀]

/-- On the canonical binary game space `(ℕ → ℝ, bernoulliGameMeasure p)` with `0 < p < 1`, the
two-trial alternating event `{Z 0 = 1 ∧ Z 1 = -1}` occurs with positive probability
`p * (1 - p)`. -/
theorem errata_lem_5_1_measureReal_pos {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    (bernoulliGameMeasure p).real
        {ω | bernoulliOutcome 0 ω = 1 ∧ bernoulliOutcome 1 ω = -1} =
      (p : ℝ) * (1 - (p : ℝ)) ∧
    0 < (bernoulliGameMeasure p).real
        {ω | bernoulliOutcome 0 ω = 1 ∧ bernoulliOutcome 1 ω = -1} := by
  have hind := (iIndepFun_bernoulliOutcome p).indepFun (by decide : (0 : ℕ) ≠ 1)
  have heq : (bernoulliGameMeasure p).real
      {ω | bernoulliOutcome 0 ω = 1 ∧ bernoulliOutcome 1 ω = -1} = (p : ℝ) * (1 - (p : ℝ)) := by
    change (bernoulliGameMeasure p).real
      (bernoulliOutcome 0 ⁻¹' {(1 : ℝ)} ∩ bernoulliOutcome 1 ⁻¹' {(-1 : ℝ)}) = _
    rw [measureReal_def, hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton 1)
      (measurableSet_singleton (-1)), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    change (bernoulliGameMeasure p).real {ω | bernoulliOutcome 0 ω = 1} *
      (bernoulliGameMeasure p).real {ω | bernoulliOutcome 1 ω = -1} = _
    rw [measureReal_eq_one_of_hasLaw_bernoulli_pm_one (hasLaw_bernoulliOutcome p 0),
      measureReal_eq_neg_one_of_hasLaw_bernoulli_pm_one (hasLaw_bernoulliOutcome p 1)]
  exact ⟨heq, heq ▸ mul_pos hp0 (sub_pos.mpr hp1)⟩

end SmallFractionTaylor

/-! ### Linear-approximation variance, volatility, and small-fraction asymptotics -/

section LinearApproxVarianceAndAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section SingleGameLinear

variable {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- Exact single-game variance `4 * W₀ ^ 2 * N * p * (1 - p) * F ^ 2` of `linearKellyWealth`. -/
theorem variance_linearKellyWealth (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    Var[linearKellyWealth W₀ F Z N; P] =
      4 * W₀ ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * F ^ 2 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun ω ↦ (W₀ * F) * netWins Z N ω) P :=
    (((memLp_cast_winCount hindep hZ N).sub (memLp_cast_lossCount hindep hZ N)).const_mul
      (W₀ * F)).aestronglyMeasurable
  have heq : linearKellyWealth W₀ F Z N = fun ω ↦ W₀ + (W₀ * F) * netWins Z N ω := by
    funext ω; rw [linearKellyWealth_def]; ring
  rw [heq, variance_const_add hm W₀, variance_const_mul, variance_netWins hindep hZ N]
  ring

/-- Exact single-game volatility `2 * |W₀| * |F| * √(N * p * (1 - p))` of `linearKellyWealth`. -/
theorem sqrt_variance_linearKellyWealth (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    Real.sqrt (Var[linearKellyWealth W₀ F Z N; P]) =
      2 * |W₀| * |F| * Real.sqrt ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rw [variance_linearKellyWealth hindep hZ W₀ F N,
    show 4 * W₀ ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * F ^ 2 =
      (2 * |W₀| * |F|) ^ 2 * ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) by
      rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma exists_continuous_variance_rem (μ : ℝ) (N : ℕ) :
    ∃ r : ℝ → ℝ, Continuous r ∧ ∀ F,
      (1 + 2 * F * μ + F ^ 2) ^ N - (1 + F * μ) ^ (2 * N) -
        (N : ℝ) * (1 - μ ^ 2) * F ^ 2 = r F * F ^ 3 := by
  have hpow : ∀ m : ℕ, ∃ q : ℝ → ℝ, Continuous q ∧ ∀ F, (1 + F * μ) ^ m - 1 = q F * F := by
    intro m
    induction m with
    | zero => exact ⟨fun _ ↦ 0, continuous_const, fun _ ↦ by simp⟩
    | succ k ih =>
      obtain ⟨q, hq, ihq⟩ := ih
      exact ⟨fun F ↦ q F * (1 + F * μ) + μ, by fun_prop, fun F ↦ by
        rw [pow_succ]; linear_combination (1 + F * μ) * ihq F⟩
  induction N with
  | zero => exact ⟨fun _ ↦ 0, continuous_const, fun _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, ihr⟩ := ih
    obtain ⟨q, hq, hq_eq⟩ := hpow (2 * n)
    refine ⟨fun F ↦ r F * (1 + 2 * F * μ + F ^ 2) +
        (n : ℝ) * (1 - μ ^ 2) * (2 * μ + F) + (1 - μ ^ 2) * q F, by fun_prop, fun F ↦ ?_⟩
    rw [Nat.cast_add, Nat.cast_one, Nat.mul_succ, pow_add, pow_succ]
    linear_combination (1 + 2 * F * μ + F ^ 2) * ihr F + (1 - μ ^ 2) * F ^ 2 * hq_eq F

/-- Small-fraction asymptotic agreement between exact wealth variance and single-game
linear-approximation variance: their difference is `O(F ^ 3)` as `F → 0`. -/
theorem isBigO_variance_kellyWealth_sub_linear (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    Asymptotics.IsBigO (𝓝 (0 : ℝ))
      (fun F ↦ Var[kellyWealth W₀ F Z N; P] -
        4 * W₀ ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * F ^ 2)
      (fun F ↦ F ^ 3) := by
  obtain ⟨r, hr, hr_eq⟩ := exists_continuous_variance_rem (2 * (p : ℝ) - 1) N
  refine (isBigO_of_continuous_mul_pow
    (by fun_prop : Continuous fun F : ℝ ↦ W₀ ^ 2 * r F) 3).congr_left fun F ↦ ?_
  rw [variance_kellyWealth hindep hZ W₀ F N]
  linear_combination -(W₀ ^ 2) * hr_eq F

/-- Exact quadratic scaling limit of wealth variance as `F → 0` (`F ≠ 0`):
`Var[kellyWealth W₀ F Z N; P] / F ^ 2 → 4 * W₀ ^ 2 * N * p * (1 - p)`. -/
theorem tendsto_variance_kellyWealth_div_sq (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    Tendsto (fun F ↦ Var[kellyWealth W₀ F Z N; P] / F ^ 2) (𝓝[≠] (0 : ℝ))
      (𝓝 (4 * W₀ ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
  obtain ⟨r, hr, hr_eq⟩ := exists_continuous_variance_rem (2 * (p : ℝ) - 1) N
  let g : ℝ → ℝ := fun F ↦
    4 * W₀ ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) + W₀ ^ 2 * r F * F
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hlim : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 (4 * W₀ ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)))) := by
    simpa [g] using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with F hF
  have hF2 : F ^ 2 ≠ 0 := pow_ne_zero 2 hF
  rw [variance_kellyWealth hindep hZ W₀ F N, eq_div_iff hF2]
  dsimp [g]
  linear_combination -(W₀ ^ 2) * hr_eq F

end SingleGameLinear

section TwoSampleLinear

variable {U V : Ω → ℝ} {N : ℕ} {p : unitInterval}

/-- When `U ~ Bin(ℝ, N, p)` and `V ~ Bin(ℝ, N, unitInterval.symm p)` are independent, the variance
of `W₀ * (1 + F * (U - V))` equals `2 * |W₀| ^ 2 * N * p * (1 - p) * F ^ 2`. -/
theorem variance_linearApprox_of_indepFun_binomial
    (hU : HasLaw U Bin(ℝ, N, p) P) (hV : HasLaw V Bin(ℝ, N, unitInterval.symm p) P)
    (hUV : IndepFun U V P) (W₀ F : ℝ) :
    Var[fun ω ↦ W₀ * (1 + F * (U ω - V ω)); P] =
      2 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * F ^ 2 := by
  have hCast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, N, p) Bin(N, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  let _ : IsProbabilityMeasure Bin(ℝ, N, p) := hCast.isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure P := hU.isProbabilityMeasure
  have hm : AEStronglyMeasurable (fun ω ↦ (W₀ * F) * (U - V) ω) P :=
    ((hU.aemeasurable.sub hV.aemeasurable).const_mul (W₀ * F)).aestronglyMeasurable
  have heq : (fun ω ↦ W₀ * (1 + F * (U ω - V ω))) = fun ω ↦ W₀ + (W₀ * F) * (U - V) ω := by
    funext ω; simp only [Pi.sub_apply]; ring
  rw [heq, variance_const_add hm W₀, variance_const_mul,
    variance_sub_of_indepFun_binomial hU hV hUV, sq_abs]
  ring

/-- Volatility of `W₀ * (1 + F * (U - V))` for independent binomial variables `U` and `V`. -/
theorem sqrt_variance_linearApprox_of_indepFun_binomial
    (hU : HasLaw U Bin(ℝ, N, p) P) (hV : HasLaw V Bin(ℝ, N, unitInterval.symm p) P)
    (hUV : IndepFun U V P) (W₀ F : ℝ) :
    Real.sqrt (Var[fun ω ↦ W₀ * (1 + F * (U ω - V ω)); P]) =
      Real.sqrt (2 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * F ^ 2) := by
  rw [variance_linearApprox_of_indepFun_binomial hU hV hUV W₀ F]

end TwoSampleLinear

section KellyFractionLinearAndErrata

variable {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- On the canonical binary game with `W₀ ≠ 0`, `1 ≤ N`, and `1 / 2 < p < 1`, as `F → 0` (`F ≠ 0`),
exact wealth variance tends to `0 ≠ 2 * |W₀| ^ 2 * N * p * (1 - p)`, while its ratio to
`2 * |W₀| ^ 2 * N * p * (1 - p) * F ^ 2` tends to `2`. -/
theorem errata_prop_5_2_missing_F_sq_and_factor_two {W₀ : ℝ} {N : ℕ} {p : unitInterval}
    (hW₀ : W₀ ≠ 0) (hN : 1 ≤ N) (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1) :
    Tendsto (fun F ↦ Var[kellyWealth W₀ F bernoulliOutcome N; bernoulliGameMeasure p])
        (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
      (0 : ℝ) ≠ 2 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ∧
      Tendsto (fun F ↦ Var[kellyWealth W₀ F bernoulliOutcome N; bernoulliGameMeasure p] /
          (2 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * F ^ 2))
        (𝓝[≠] (0 : ℝ)) (𝓝 2) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hc_pos : 0 < 2 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hW2 : 0 < |W₀| ^ 2 := sq_pos_of_pos (abs_pos.mpr hW₀)
    have hp0 : 0 < (p : ℝ) := by linarith
    have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_one
    positivity
  have hcont : Continuous fun F : ℝ ↦
      Var[kellyWealth W₀ F bernoulliOutcome N; bernoulliGameMeasure p] := by
    rw [funext fun F ↦
      variance_kellyWealth (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p) W₀ F N]
    fun_prop
  have h0 : Var[kellyWealth W₀ 0 bernoulliOutcome N; bernoulliGameMeasure p] = 0 := by
    rw [variance_kellyWealth (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p) W₀ 0 N]
    simp
  have hdiv := (tendsto_variance_kellyWealth_div_sq (iIndepFun_bernoulliOutcome p)
    (hasLaw_bernoulliOutcome p) W₀ N).div_const (2 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  have htwo : 4 * W₀ ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) /
      (2 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) = 2 := by
    have hden_ne : 2 * W₀ ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ≠ 0 := by
      rw [← sq_abs]; exact hc_pos.ne'
    rw [sq_abs]; field_simp [hden_ne]; ring
  rw [htwo] at hdiv
  refine ⟨by simpa only [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds,
    hc_pos.ne, hdiv.congr fun F ↦ ?_⟩
  rw [div_div, mul_comm (F ^ 2)]

/-- Single-game linear-approximation variance at the Kelly fraction `F = kellyFraction p`. -/
theorem variance_linearKellyWealth_kellyFraction (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    Var[linearKellyWealth W₀ (kellyFraction p) Z N; P] =
      4 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (2 * (p : ℝ) - 1) ^ 2 := by
  rw [variance_linearKellyWealth hindep hZ W₀ (kellyFraction p) N,
    kellyFraction_eq_two_mul_sub_one, sq_abs]

/-- Expanded polynomial form of `variance_linearKellyWealth_kellyFraction` with factor
`4 * p ^ 2 - 4 * p + 1`. -/
theorem variance_linearKellyWealth_kellyFraction_eq_quartic (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    Var[linearKellyWealth W₀ (kellyFraction p) Z N; P] =
      4 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
        (4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 1) := by
  rw [variance_linearKellyWealth_kellyFraction hindep hZ W₀ N]; ring

/-- Single-game linear-approximation volatility at the Kelly fraction `F = kellyFraction p`. -/
theorem sqrt_variance_linearKellyWealth_kellyFraction (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    Real.sqrt (Var[linearKellyWealth W₀ (kellyFraction p) Z N; P]) =
      2 * |W₀| * |2 * (p : ℝ) - 1| * Real.sqrt ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
  rw [sqrt_variance_linearKellyWealth hindep hZ W₀ (kellyFraction p) N,
    kellyFraction_eq_two_mul_sub_one]

/-- Independent two-sample binomial counterpart of linear-approximation variance at
`F = kellyFraction p`. -/
theorem variance_linearApprox_kellyFraction_of_indepFun_binomial {U V : Ω → ℝ} {N : ℕ}
    (hU : HasLaw U Bin(ℝ, N, p) P) (hV : HasLaw V Bin(ℝ, N, unitInterval.symm p) P)
    (hUV : IndepFun U V P) (W₀ : ℝ) :
    Var[fun ω ↦ W₀ * (1 + kellyFraction p * (U ω - V ω)); P] =
      2 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) * (2 * (p : ℝ) - 1) ^ 2 := by
  rw [variance_linearApprox_of_indepFun_binomial hU hV hUV W₀ (kellyFraction p),
    kellyFraction_eq_two_mul_sub_one]

/-- Whenever `W₀ ≠ 0`, `1 ≤ N`, and `0 < p < 1`, the Kelly-fraction linear-approximation variance
is strictly smaller than `4 * |W₀| ^ 2 * N * p * (1 - p)` since `(2 * p - 1) ^ 2 < 1`. -/
theorem variance_linearKellyWealth_kellyFraction_lt {W₀ : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : W₀ ≠ 0) (hN : 1 ≤ N) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Var[linearKellyWealth W₀ (kellyFraction p) Z N; P] <
      4 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  rw [variance_linearKellyWealth_kellyFraction hindep hZ W₀ N]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hc_pos : 0 < 4 * |W₀| ^ 2 * (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hW2 : 0 < |W₀| ^ 2 := sq_pos_of_pos (abs_pos.mpr hW₀)
    have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
    positivity
  have hsq_lt : (2 * (p : ℝ) - 1) ^ 2 < 1 := by
    nlinarith [mul_pos hp0 (sub_pos.mpr hp1)]
  exact mul_lt_of_lt_one_right hc_pos hsq_lt

/-- As `x → (1 / 2)^+` with `W₀ ≠ 0` and `1 ≤ N`, the ratio of
`4 * |W₀| ^ 2 * N * x * (1 - x) * (4 * x ^ 2 - 4 * x + 1)` (or its factor-`2` counterpart) to
`2 * |W₀| ^ 2 * N * x * (1 - x)` tends to `0` rather than `1`. -/
theorem errata_cor_5_3_ratio_tendsto_zero {W₀ : ℝ} {N : ℕ} (hW₀ : W₀ ≠ 0) (hN : 1 ≤ N) :
    Tendsto (fun x : ℝ ↦ (4 * |W₀| ^ 2 * (N : ℝ) * x * (1 - x) * (4 * x ^ 2 - 4 * x + 1)) /
          (2 * |W₀| ^ 2 * (N : ℝ) * x * (1 - x))) (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ (2 * |W₀| ^ 2 * (N : ℝ) * x * (1 - x) * (4 * x ^ 2 - 4 * x + 1)) /
          (2 * |W₀| ^ 2 * (N : ℝ) * x * (1 - x))) (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN).ne'
  have hW_ne : |W₀| ^ 2 ≠ 0 := (sq_pos_of_pos (abs_pos.mpr hW₀)).ne'
  have hquad : Tendsto (fun x : ℝ ↦ (2 * x - 1) ^ 2) (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun x : ℝ ↦ (2 * x - 1) ^ 2).tendsto
      (1 / 2 : ℝ)).mono_left nhdsWithin_le_nhds
  have hden_ev : ∀ᶠ x in 𝓝[>] (1 / 2 : ℝ), 2 * |W₀| ^ 2 * (N : ℝ) * x * (1 - x) ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hW_ne) hN_ne)
      (by linarith [hx.1])) (sub_pos.mpr hx.2).ne'
  have hquad2 : Tendsto (fun x : ℝ ↦ 2 * (2 * x - 1) ^ 2) (𝓝[>] (1 / 2 : ℝ)) (𝓝 0) := by
    simpa using hquad.const_mul 2
  refine ⟨hquad2.congr' ?_, hquad.congr' ?_⟩
  · filter_upwards [hden_ev] with x hden; rw [eq_div_iff hden]; ring
  · filter_upwards [hden_ev] with x hden; rw [eq_div_iff hden]; ring

end KellyFractionLinearAndErrata

end LinearApproxVarianceAndAsymptotics

/-! ### Fractional Kelly strategies and the growth–volatility trade-off -/

section FractionalKelly

/-- Fractional Kelly betting fraction `f * kellyFraction p` scaling the full Kelly fraction by a
multiplier `f`. -/
def fractionalKellyFraction (f p : ℝ) : ℝ := f * kellyFraction p

/-- Unfolded formula for `fractionalKellyFraction`. -/
theorem fractionalKellyFraction_def (f p : ℝ) :
    fractionalKellyFraction f p = f * kellyFraction p := by
  rfl

/-- Scaling by `f = 0` yields zero betting fraction. -/
@[simp, grind =]
theorem fractionalKellyFraction_zero_left (p : ℝ) : fractionalKellyFraction 0 p = 0 := by
  simp [fractionalKellyFraction_def]

/-- Scaling by `f = 1` recovers `kellyFraction p`. -/
@[simp, grind =]
theorem fractionalKellyFraction_one_left (p : ℝ) :
    fractionalKellyFraction 1 p = kellyFraction p := by
  simp [fractionalKellyFraction_def]

/-- At a fair coin (`p = 2⁻¹`), every fractional Kelly fraction vanishes. -/
@[simp, grind =]
theorem fractionalKellyFraction_two_inv (f : ℝ) : fractionalKellyFraction f 2⁻¹ = 0 := by
  simp [fractionalKellyFraction_def]

/-- Agreement of `fractionalKellyFraction f p` with `f * kellyEdge p`. -/
theorem fractionalKellyFraction_eq_mul_edge (f p : ℝ) :
    fractionalKellyFraction f p = f * kellyEdge p := by
  rw [fractionalKellyFraction_def, kellyFraction_def, kellyEdge_def]

/-- Explicit linear formula `f * (2 * p - 1)` for `fractionalKellyFraction f p`. -/
theorem fractionalKellyFraction_eq_mul_two_mul_sub_one (f p : ℝ) :
    fractionalKellyFraction f p = f * (2 * p - 1) := by
  rw [fractionalKellyFraction_def, kellyFraction_eq_two_mul_sub_one]

/-- Pre-trial wager size `f * kellyFraction p * kellyWealth W₀ (fractionalKellyFraction f p) Z n ω`
under a fractional Kelly strategy. -/
theorem kellyBet_fractionalKellyFraction {Ω : Type*} (W₀ f p : ℝ) (Z : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) :
    kellyBet W₀ (fractionalKellyFraction f p) Z n ω =
      f * kellyFraction p * kellyWealth W₀ (fractionalKellyFraction f p) Z n ω := by
  rw [kellyBet_def, fractionalKellyFraction_def]

/-- Worked numerical example at `p = 515 / 1000` (`0.515`) and `f = 2 / 3`: the Kelly fraction is
`3 / 100` (`0.03`) and the two-thirds Kelly fraction is `1 / 50`. -/
theorem fractionalKellyFraction_two_thirds_515_div_1000 :
    kellyFraction (515 / 1000) = 3 / 100 ∧
      fractionalKellyFraction (2 / 3) (515 / 1000) = 1 / 50 := by
  rw [fractionalKellyFraction_def, kellyFraction_eq_two_mul_sub_one]; norm_num

/-- Worked numerical example at `p = 13 / 25` (`0.52`) and `f = 2 / 3`: the Kelly fraction is
`1 / 25` (`0.04`) and the two-thirds Kelly fraction is `2 / 75`. -/
theorem fractionalKellyFraction_two_thirds_thirteen_twentyfifths :
    kellyFraction (13 / 25) = 1 / 25 ∧
      fractionalKellyFraction (2 / 3) (13 / 25) = 2 / 75 := by
  rw [fractionalKellyFraction_def, kellyFraction_eq_two_mul_sub_one]; norm_num

/-- For `1 / 2 < p` and `f ∈ (0, 1)`, `fractionalKellyFraction f p` lies strictly between `0` and
`kellyFraction p`. -/
theorem fractionalKellyFraction_mem_Ioo_kellyFraction {f p : ℝ}
    (hp : 1 / 2 < p) (hf : f ∈ Set.Ioo (0 : ℝ) 1) :
    fractionalKellyFraction f p ∈ Set.Ioo 0 (kellyFraction p) := by
  have hk : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  rw [fractionalKellyFraction_def]
  exact ⟨mul_pos hf.1 hk, by simpa only [one_mul] using mul_lt_mul_of_pos_right hf.2 hk⟩

/-- Specialization of `fractionalKellyFraction_mem_Ioo_kellyFraction` to `f ∈ [1 / 2, 1)`. -/
theorem fractionalKellyFraction_mem_Ioo_of_mem_Ico_half {f p : ℝ}
    (hp : 1 / 2 < p) (hf : f ∈ Set.Ico (1 / 2 : ℝ) 1) :
    fractionalKellyFraction f p ∈ Set.Ioo 0 (kellyFraction p) :=
  fractionalKellyFraction_mem_Ioo_kellyFraction hp ⟨by linarith [hf.1], hf.2⟩

/-- For `1 / 2 < p < 1` and `f ∈ (0, 1)`, `fractionalKellyFraction f p` lies strictly inside the
positive-growth interval `(0, criticalFraction p)`. -/
theorem fractionalKellyFraction_mem_Ioo_criticalFraction {f p : ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1) (hf : f ∈ Set.Ioo (0 : ℝ) 1) :
    fractionalKellyFraction f p ∈ Set.Ioo 0 (criticalFraction p) := by
  obtain ⟨h0, hk⟩ := fractionalKellyFraction_mem_Ioo_kellyFraction hp hf
  exact ⟨h0, hk.trans (kellyFraction_lt_criticalFraction hp hp1)⟩

/-- Strict positivity of logarithmic growth rate `kellyUtility (fractionalKellyFraction f p) p`
for every `1 / 2 < p < 1` and `f ∈ (0, 1)`. -/
theorem kellyUtility_fractionalKellyFraction_pos {f p : ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1) (hf : f ∈ Set.Ioo (0 : ℝ) 1) :
    0 < kellyUtility (fractionalKellyFraction f p) p := by
  have hmem := fractionalKellyFraction_mem_Ioo_criticalFraction hp hp1 hf
  exact (kellyUtility_pos_iff hp hp1
    ⟨hmem.1.le, hmem.2.trans (criticalFraction_lt_one hp hp1)⟩).mpr hmem

/-- Every proper fractional Kelly multiplier `f ∈ [0, 1)` in a favorable game `1 / 2 < p < 1` has
strictly smaller logarithmic growth rate than full Kelly `kellyFraction p`. -/
theorem kellyUtility_fractionalKellyFraction_lt {f p : ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1) (hf : f ∈ Set.Ico (0 : ℝ) 1) :
    kellyUtility (fractionalKellyFraction f p) p < kellyUtility (kellyFraction p) p := by
  have hk : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  have hlt : fractionalKellyFraction f p < kellyFraction p := by
    rw [fractionalKellyFraction_def]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hf.2 hk
  have h0 : 0 ≤ fractionalKellyFraction f p := by
    rw [fractionalKellyFraction_def]; exact mul_nonneg hf.1 hk.le
  exact strictMonoOn_kellyUtility hp1 ⟨h0, hlt.le⟩ ⟨hk.le, le_rfl⟩ hlt

/-- Strict concavity growth bonus: for `1 / 2 < p < 1` and `f ∈ (0, 1)`, a fractional Kelly
strategy retains strictly more than a fraction `f` of the full Kelly logarithmic growth rate. -/
theorem mul_kellyUtility_lt_fractionalKellyFraction {f p : ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1) (hf : f ∈ Set.Ioo (0 : ℝ) 1) :
    f * kellyUtility (kellyFraction p) p < kellyUtility (fractionalKellyFraction f p) p := by
  have hk_pos : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  have hk_mem := kellyFraction_mem_Ioo_iff.mpr ⟨by linarith, hp1⟩
  have hconc := (strictConcaveOn_kellyUtility (by linarith : 0 < p) hp1).2
    (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1) hk_mem hk_pos.ne
    (sub_pos.mpr hf.2) hf.1 (sub_add_cancel 1 f)
  simpa [fractionalKellyFraction_def, smul_eq_mul] using hconc

/-- Strict monotonicity of the fractional Kelly logarithmic growth rate in `f ∈ [0, 1]` when
`1 / 2 < p < 1`. -/
theorem strictMonoOn_kellyUtility_fractionalKellyFraction {p : ℝ}
    (hp : 1 / 2 < p) (hp1 : p < 1) :
    StrictMonoOn (fun f ↦ kellyUtility (fractionalKellyFraction f p) p) (Set.Icc 0 1) := by
  have hk : 0 < kellyFraction p := kellyFraction_pos_iff.mpr hp
  intro f₁ hf₁ f₂ hf₂ hlt
  refine strictMonoOn_kellyUtility hp1 ?_ ?_ ?_
  · rw [fractionalKellyFraction_def]
    exact ⟨mul_nonneg hf₁.1 hk.le, mul_le_of_le_one_left hk.le hf₁.2⟩
  · rw [fractionalKellyFraction_def]
    exact ⟨mul_nonneg hf₂.1 hk.le, mul_le_of_le_one_left hk.le hf₂.2⟩
  · rw [fractionalKellyFraction_def, fractionalKellyFraction_def]
    exact mul_lt_mul_of_pos_right hlt hk

section StochasticTradeoff

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- Arithmetic wealth under a fractional Kelly strategy `f ∈ [0, 1]` is a submartingale whenever
`0 ≤ W₀` and `1 / 2 ≤ p`. -/
theorem submartingale_kellyWealth_fractionalKellyFraction {W₀ f : ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hf : f ∈ Set.Icc 0 1) (hp : 1 / 2 ≤ (p : ℝ)) :
    Submartingale (kellyWealth W₀ (fractionalKellyFraction f p) Z) (kellyFiltration Z hZm) P := by
  have hk0 : 0 ≤ kellyFraction (p : ℝ) := kellyFraction_nonneg_iff.mpr hp
  have hk1 : kellyFraction (p : ℝ) ≤ 1 := by
    rw [kellyFraction_eq_two_mul_sub_one]; linarith [p.2.2]
  refine submartingale_kellyWealth hZm hindep hZ hW₀ ?_ hp
  rw [fractionalKellyFraction_def]
  exact ⟨mul_nonneg hf.1 hk0, (mul_le_of_le_one_left hk0 hf.2).trans hk1⟩

/-- Logarithmic wealth under a fractional Kelly strategy `f ∈ [0, 1]` is a submartingale whenever
`0 < W₀` and `1 / 2 < p < 1`. -/
theorem submartingale_logKellyWealth_fractionalKellyFraction {W₀ f : ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hf : f ∈ Set.Icc 0 1) :
    Submartingale (logKellyWealth W₀ (fractionalKellyFraction f p) Z)
      (kellyFiltration Z hZm) P := by
  have hk0 : 0 < kellyFraction (p : ℝ) := kellyFraction_pos_iff.mpr hp
  have hkc := kellyFraction_lt_criticalFraction hp hp1
  refine submartingale_logKellyWealth_of_mem_Icc_criticalFraction hZm hindep hZ hW₀ hp hp1 ?_
  rw [fractionalKellyFraction_def]
  exact ⟨mul_nonneg hf.1 hk0.le, (mul_le_of_le_one_left hk0.le hf.2).trans hkc.le⟩

/-- Expected wealth `P[kellyWealth W₀ F Z N]` is strictly increasing in `F ∈ [0, ∞)` whenever
`0 < W₀`, `1 ≤ N`, and `1 / 2 < p`. -/
theorem strictMonoOn_integral_kellyWealth {W₀ : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hN : 1 ≤ N) (hp : 1 / 2 < (p : ℝ)) :
    StrictMonoOn (fun F ↦ P[kellyWealth W₀ F Z N]) (Set.Ici 0) := by
  intro F₁ hF₁ F₂ _ hlt
  dsimp only
  rw [integral_kellyWealth_eq hindep hZ W₀ F₁ N, integral_kellyWealth_eq hindep hZ W₀ F₂ N]
  have hμ : 0 < 2 * (p : ℝ) - 1 := by linarith
  have hb1 : 0 ≤ 1 + F₁ * (2 * (p : ℝ) - 1) := by
    linarith [mul_nonneg (Set.mem_Ici.mp hF₁) hμ.le]
  have hblt : 1 + F₁ * (2 * (p : ℝ) - 1) < 1 + F₂ * (2 * (p : ℝ) - 1) := by
    linarith [mul_lt_mul_of_pos_right hlt hμ]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hblt hb1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hN).ne') hW₀

/-- For `0 < W₀`, `1 ≤ N`, `1 / 2 < p`, and `f ∈ [0, 1)`, expected wealth after `N` trials is
strictly smaller under `fractionalKellyFraction f p` than under `kellyFraction p`. -/
theorem integral_kellyWealth_fractionalKellyFraction_lt {W₀ f : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hN : 1 ≤ N) (hp : 1 / 2 < (p : ℝ)) (hf : f ∈ Set.Ico (0 : ℝ) 1) :
    P[kellyWealth W₀ (fractionalKellyFraction f p) Z N] <
      P[kellyWealth W₀ (kellyFraction p) Z N] := by
  have hk : 0 < kellyFraction (p : ℝ) := kellyFraction_pos_iff.mpr hp
  refine strictMonoOn_integral_kellyWealth hindep hZ hW₀ hN hp ?_ hk.le ?_
  · rw [fractionalKellyFraction_def]; exact mul_nonneg hf.1 hk.le
  · rw [fractionalKellyFraction_def]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hf.2 hk

/-- Exact wealth variance `Var[kellyWealth W₀ F Z N; P]` is strictly increasing in `F ∈ [0, ∞)`
whenever `W₀ ≠ 0`, `1 ≤ N`, and `1 / 2 ≤ p < 1`. -/
theorem strictMonoOn_variance_kellyWealth {W₀ : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : W₀ ≠ 0) (hN : 1 ≤ N) (hp_half : 1 / 2 ≤ (p : ℝ)) (hp_one : (p : ℝ) < 1) :
    StrictMonoOn (fun F ↦ Var[kellyWealth W₀ F Z N; P]) (Set.Ici 0) := by
  let μ : ℝ := 2 * (p : ℝ) - 1
  have hμ0 : 0 ≤ μ := by dsimp [μ]; linarith
  have hμ1 : μ < 1 := by dsimp [μ]; linarith
  have h1μ2 : 0 < 1 - μ ^ 2 := by nlinarith
  let g : ℝ → ℝ := fun F ↦ (1 + 2 * F * μ + F ^ 2) ^ N - (1 + F * μ) ^ (2 * N)
  have hg_deriv : ∀ F : ℝ, HasDerivAt g (2 * (N : ℝ) *
      ((μ + F) * (1 + 2 * F * μ + F ^ 2) ^ (N - 1) - μ * (1 + F * μ) ^ (2 * N - 1))) F := by
    intro F
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x * μ + x ^ 2) (2 * μ + 2 * F) F := by
      convert (((hasDerivAt_const F (1 : ℝ)).add
        (((hasDerivAt_id F).const_mul 2).mul_const μ)).add ((hasDerivAt_id F).pow 2)) using 1
      · ext x; simp
      · simp only [id_eq]; ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 + x * μ) μ F := by
      convert (hasDerivAt_const F (1 : ℝ)).add ((hasDerivAt_id F).mul_const μ) using 1
      · ext x; simp
      · ring
    convert (hd1.pow N).sub (hd2.pow (2 * N)) using 1
    push_cast; ring
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by dsimp [g]; fun_prop) fun F hF ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hF
    rw [(hg_deriv F).deriv]
    have h1Fμ : 0 < 1 + F * μ := by linarith [mul_nonneg hF.le hμ0]
    have hquad_ge : (1 + F * μ) ^ 2 ≤ 1 + 2 * F * μ + F ^ 2 := by
      nlinarith [mul_nonneg h1μ2.le (sq_nonneg F)]
    have hpow_le : (1 + F * μ) ^ (2 * (N - 1)) ≤ (1 + 2 * F * μ + F ^ 2) ^ (N - 1) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hquad_ge (N - 1)
    have hcoef_lt : μ * (1 + F * μ) < μ + F := by nlinarith [mul_pos h1μ2 hF]
    have hexp : 2 * (N - 1) + 1 = 2 * N - 1 := by omega
    have hterm_lt :
        μ * (1 + F * μ) ^ (2 * N - 1) < (μ + F) * (1 + 2 * F * μ + F ^ 2) ^ (N - 1) := by
      calc μ * (1 + F * μ) ^ (2 * N - 1)
          = (μ * (1 + F * μ)) * (1 + F * μ) ^ (2 * (N - 1)) := by
              rw [← hexp, pow_succ', ← mul_assoc]
        _ < (μ + F) * (1 + F * μ) ^ (2 * (N - 1)) :=
              mul_lt_mul_of_pos_right hcoef_lt (pow_pos h1Fμ _)
        _ ≤ (μ + F) * (1 + 2 * F * μ + F ^ 2) ^ (N - 1) :=
              mul_le_mul_of_nonneg_left hpow_le (by linarith)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
    exact mul_pos (by positivity) (sub_pos.mpr hterm_lt)
  intro F₁ hF₁ F₂ hF₂ hlt
  dsimp only
  rw [variance_kellyWealth hindep hZ W₀ F₁ N, variance_kellyWealth hindep hZ W₀ F₂ N]
  exact mul_lt_mul_of_pos_left (hg_mono hF₁ hF₂ hlt) (sq_pos_of_ne_zero hW₀)

/-- Exact wealth volatility `√(Var[kellyWealth W₀ F Z N; P])` is strictly increasing in
`F ∈ [0, ∞)` whenever `W₀ ≠ 0`, `1 ≤ N`, and `1 / 2 ≤ p < 1`. -/
theorem strictMonoOn_sqrt_variance_kellyWealth {W₀ : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : W₀ ≠ 0) (hN : 1 ≤ N) (hp_half : 1 / 2 ≤ (p : ℝ)) (hp_one : (p : ℝ) < 1) :
    StrictMonoOn (fun F ↦ Real.sqrt (Var[kellyWealth W₀ F Z N; P])) (Set.Ici 0) :=
  fun _ hF₁ _ hF₂ hlt ↦
    Real.sqrt_lt_sqrt (variance_nonneg _ _)
      (strictMonoOn_variance_kellyWealth hindep hZ hW₀ hN hp_half hp_one hF₁ hF₂ hlt)

/-- Strict variance reduction under any proper fractional Kelly multiplier `f ∈ [0, 1)` when
`W₀ ≠ 0`, `1 ≤ N`, and `1 / 2 < p < 1`. -/
theorem variance_kellyWealth_fractionalKellyFraction_lt {W₀ f : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : W₀ ≠ 0) (hN : 1 ≤ N) (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1)
    (hf : f ∈ Set.Ico (0 : ℝ) 1) :
    Var[kellyWealth W₀ (fractionalKellyFraction f p) Z N; P] <
      Var[kellyWealth W₀ (kellyFraction p) Z N; P] := by
  have hk : 0 < kellyFraction (p : ℝ) := kellyFraction_pos_iff.mpr hp_half
  refine strictMonoOn_variance_kellyWealth hindep hZ hW₀ hN hp_half.le hp_one ?_ hk.le ?_
  · rw [fractionalKellyFraction_def]; exact mul_nonneg hf.1 hk.le
  · rw [fractionalKellyFraction_def]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hf.2 hk

/-- Both exact wealth volatility and linear-approximation volatility strictly decrease under any
proper fractional Kelly multiplier `f ∈ [0, 1)` when `W₀ ≠ 0`, `1 ≤ N`, and `1 / 2 < p < 1`. -/
theorem sqrt_variance_kellyWealth_fractionalKellyFraction_lt {W₀ f : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : W₀ ≠ 0) (hN : 1 ≤ N) (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1)
    (hf : f ∈ Set.Ico (0 : ℝ) 1) :
    Real.sqrt (Var[kellyWealth W₀ (fractionalKellyFraction f p) Z N; P]) <
        Real.sqrt (Var[kellyWealth W₀ (kellyFraction p) Z N; P]) ∧
      Real.sqrt (Var[linearKellyWealth W₀ (fractionalKellyFraction f p) Z N; P]) <
        Real.sqrt (Var[linearKellyWealth W₀ (kellyFraction p) Z N; P]) := by
  refine ⟨Real.sqrt_lt_sqrt (variance_nonneg _ _)
    (variance_kellyWealth_fractionalKellyFraction_lt hindep hZ hW₀ hN hp_half hp_one hf), ?_⟩
  rw [sqrt_variance_linearKellyWealth hindep hZ W₀ (fractionalKellyFraction f p) N,
    sqrt_variance_linearKellyWealth hindep hZ W₀ (kellyFraction p) N]
  have hk : 0 < kellyFraction (p : ℝ) := kellyFraction_pos_iff.mpr hp_half
  have hfk_nonneg : 0 ≤ fractionalKellyFraction f p := by
    rw [fractionalKellyFraction_def]; exact mul_nonneg hf.1 hk.le
  have habs_lt : |fractionalKellyFraction f p| < |kellyFraction (p : ℝ)| := by
    rw [abs_of_nonneg hfk_nonneg, abs_of_pos hk, fractionalKellyFraction_def]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hf.2 hk
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) * (p : ℝ) * (1 - (p : ℝ))) := by
    refine Real.sqrt_pos.mpr ?_
    have hp0 : 0 < (p : ℝ) := by linarith
    have hq0 : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_one
    positivity
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left habs_lt (mul_pos two_pos (abs_pos.mpr hW₀))) hsqrt_pos

/-- Complete growth–volatility trade-off for fractional Kelly multipliers `f ∈ [1 / 2, 1)` in a
favorable binary game (`0 < W₀`, `1 ≤ N`, `1 / 2 < p < 1`): positive logarithmic growth rate,
slower logarithmic growth and smaller expected wealth than full Kelly, and strictly reduced exact
volatility. -/
theorem fractionalKelly_growth_volatility_tradeoff {W₀ f : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hN : 1 ≤ N) (hp_half : 1 / 2 < (p : ℝ)) (hp_one : (p : ℝ) < 1)
    (hf : f ∈ Set.Ico (1 / 2 : ℝ) 1) :
    0 < kellyUtility (fractionalKellyFraction f p) p ∧
      kellyUtility (fractionalKellyFraction f p) p < kellyUtility (kellyFraction p) p ∧
      P[kellyWealth W₀ (fractionalKellyFraction f p) Z N] <
        P[kellyWealth W₀ (kellyFraction p) Z N] ∧
      Real.sqrt (Var[kellyWealth W₀ (fractionalKellyFraction f p) Z N; P]) <
        Real.sqrt (Var[kellyWealth W₀ (kellyFraction p) Z N; P]) := by
  have hf_Ioo : f ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hf.1], hf.2⟩
  have hf_Ico : f ∈ Set.Ico (0 : ℝ) 1 := ⟨hf_Ioo.1.le, hf_Ioo.2⟩
  exact ⟨kellyUtility_fractionalKellyFraction_pos hp_half hp_one hf_Ioo,
    kellyUtility_fractionalKellyFraction_lt hp_half hp_one hf_Ico,
    integral_kellyWealth_fractionalKellyFraction_lt hindep hZ hW₀ hN hp_half hf_Ico,
    (sqrt_variance_kellyWealth_fractionalKellyFraction_lt hindep hZ hW₀.ne' hN hp_half hp_one
      hf_Ico).1⟩

end StochasticTradeoff

end FractionalKelly

end Papers.arxiv_2502_16859
