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

public import Mathlib.Probability.Martingale.Centering
public import Mathlib.Probability.Martingale.OptionalStopping
public import Papers.arxiv_2502_16859.MartingaleRegimes

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Expected Wealth, Exponential Asymptotics, Doob Maximal Bounds, and Doob Decomposition

This module formalizes the second half of Section 4 (Lemmas 4.2–4.3, Corollaries 4.4–4.5,
Subsection 4.1, Lemmas 4.6–4.7, Corollaries 4.8–4.9, Lemma 4.10, and Proposition 4.11, lines
725–939) of Steven D Miller, *The Kelly Criterion And Utility Function Optimisation For
Stochastic Binary Games: Submartingale And Supermartingale Regimes* (`arXiv:2502.16859v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Exact expected wealth vs. factored binomial surrogate**:
  `integral_kellyWealth`, `factoredExpectedWealth`, `factoredExpectedWealth_def`,
  `factoredExpectedWealth_zero`, `factoredExpectedWealth_eq_pow`,
  `factoredExpectedWealth_eq_quadratic_pow`, `integral_pow_mul_pow_of_indepFun_binomial`,
  `factoredExpectedWealth_lt_integral_kellyWealth`, `errata_lem_4_3_factoredExpectedWealth_ne`,
  `errata_lem_4_3_ne_three_fifths`, `isBigO_factoredExpectedWealth_sub`,
  `tendsto_factoredExpectedWealth_div_integral_kellyWealth`,
  `integral_kellyWealth_kellyFraction`, `integral_kellyWealth_kellyFraction_eq_poly`,
  `factoredExpectedWealth_kellyFraction`, `factoredExpectedWealth_kellyFraction_eq_quartic`,
  `integral_kellyWealth_kellyFraction_of_fair`, `factoredExpectedWealth_kellyFraction_one_half`.
- **Monotonicity of expected wealth vs. quadratic surrogate**:
  `strictMono_integral_kellyWealth`, `factoredExpectedWealth_base_lt_one_iff`,
  `strictAnti_factoredExpectedWealth`, `tendsto_factoredExpectedWealth_atTop_zero`,
  `strictMono_factoredExpectedWealth`, `tendsto_factoredExpectedWealth_atTop_atTop`,
  `errata_sec_4_1_factoredExpectedWealth_grows_at_53_100`.
- **Exponential upper bounds and small-fraction asymptotics**:
  `integral_kellyWealth_le_exp`, `factoredExpectedWealth_le_exp`,
  `isBigO_log_factoredExpectedWealth_sub`, `isBigO_integral_kellyWealth_sub_exp`,
  `isBigO_factoredExpectedWealth_sub_exp`, `tendsto_integral_kellyWealth_div_exp`,
  `tendsto_factoredExpectedWealth_div_exp`.
- **Doob submartingale maximal inequality and finite-horizon non-explosion**:
  `measureReal_sup'_ge_le_div`, `measureReal_exists_le_ge_le_div`,
  `measureReal_sup_kellyWealth_ge_le`, `measureReal_sup'_kellyWealth_ge_le`,
  `expectedKellyWealth_div_le_one_iff`, `factoredExpectedWealth_div_le_one_iff`,
  `measureReal_sup_kellyWealth_kellyFraction_ge_le`,
  `measureReal_sup'_kellyWealth_kellyFraction_ge_le`, `errata_lem_4_7_factored_bound_false`,
  `errata_cor_4_8_factored_bound_false`, `tendsto_measureReal_sup_kellyWealth_atTop`,
  `measure_sup_kellyWealth_eq_top`.
- **Doob submartingale decomposition and discounted martingale**:
  `integral_martingalePart_eq_zero_step`, `integral_martingalePart_eq_initial`,
  `integrable_predictablePart`, `integral_eq_integral_martingalePart_add_predictablePart`,
  `integral_predictablePart_eq_sub`, `integral_predictablePart_eq_sub_initial`,
  `discountedKellyWealth`, `discountedKellyWealth_def`, `discountedKellyWealth_zero`,
  `discountedKellyWealth_eq_div`, `deterministicKellyDrift`, `deterministicKellyDrift_def`,
  `deterministicKellyDrift_zero`, `stronglyAdapted_discountedKellyWealth`,
  `condExp_discountedKellyWealth_succ`, `martingale_discountedKellyWealth`,
  `martingale_discountedKellyWealth_of_abs_lt_one`,
  `martingale_discountedKellyWealth_of_nonneg`, `integral_discountedKellyWealth`,
  `integral_kellyWealth_eq_discounted_add_drift`, `kellyWealth_eq_discountedKellyWealth_mul`,
  `ae_predictablePart_kellyWealth`, `ae_martingalePart_kellyWealth`,
  `integral_predictablePart_kellyWealth`, `errata_prop_4_11_not_ae_eq_discounted_add_drift`,
  `errata_prop_4_11_three_fifths`, `errata_prop_4_11_predictablePart_not_ae_const`.

## Source correspondence

- **Lemma 4.2 (`(4.18)`–`(4.21)`, `KELLYBINARYFINAL.tex:726-745`)**: `integral_kellyWealth`.
- **Lemma 4.3 (`(4.22)`–`(4.28)`, `KELLYBINARYFINAL.tex:746-767`)**: `factoredExpectedWealth`,
  `integral_pow_mul_pow_of_indepFun_binomial`, `factoredExpectedWealth_lt_integral_kellyWealth`,
  `errata_lem_4_3_factoredExpectedWealth_ne`, `errata_lem_4_3_ne_three_fifths`.
- **Corollary 4.4 (`(4.29)`, `KELLYBINARYFINAL.tex:768-784`)**:
  `factoredExpectedWealth_eq_quadratic_pow`, `isBigO_factoredExpectedWealth_sub`,
  `tendsto_factoredExpectedWealth_div_integral_kellyWealth`.
- **Corollary 4.5 (`(4.30)`, `KELLYBINARYFINAL.tex:785-797`)**:
  `integral_kellyWealth_kellyFraction`, `integral_kellyWealth_kellyFraction_eq_poly`,
  `factoredExpectedWealth_kellyFraction`, `factoredExpectedWealth_kellyFraction_eq_quartic`,
  `integral_kellyWealth_kellyFraction_of_fair`, `factoredExpectedWealth_kellyFraction_one_half`.
- **Subsection 4.1 (`KELLYBINARYFINAL.tex:798-807`)**: `strictMono_integral_kellyWealth`,
  `factoredExpectedWealth_base_lt_one_iff`, `strictAnti_factoredExpectedWealth`,
  `tendsto_factoredExpectedWealth_atTop_zero`, `strictMono_factoredExpectedWealth`,
  `tendsto_factoredExpectedWealth_atTop_atTop`,
  `errata_sec_4_1_factoredExpectedWealth_grows_at_53_100`.
- **Lemma 4.6 (`(4.35)`–`(4.46)`, `KELLYBINARYFINAL.tex:811-838`)**:
  `integral_kellyWealth_le_exp`, `factoredExpectedWealth_le_exp`,
  `isBigO_log_factoredExpectedWealth_sub`, `isBigO_integral_kellyWealth_sub_exp`,
  `isBigO_factoredExpectedWealth_sub_exp`, `tendsto_integral_kellyWealth_div_exp`,
  `tendsto_factoredExpectedWealth_div_exp`.
- **Lemma 4.7 (`(4.47)`–`(4.53)`, `KELLYBINARYFINAL.tex:840-859`)**:
  `measureReal_sup'_ge_le_div`, `measureReal_exists_le_ge_le_div`,
  `measureReal_sup_kellyWealth_ge_le`, `measureReal_sup'_kellyWealth_ge_le`,
  `expectedKellyWealth_div_le_one_iff`, `factoredExpectedWealth_div_le_one_iff`,
  `errata_lem_4_7_factored_bound_false`.
- **Corollaries 4.8–4.9 (`(4.54)`–`(4.57)`, `KELLYBINARYFINAL.tex:860-878`)**:
  `measureReal_sup_kellyWealth_kellyFraction_ge_le`,
  `measureReal_sup'_kellyWealth_kellyFraction_ge_le`, `errata_cor_4_8_factored_bound_false`,
  `tendsto_measureReal_sup_kellyWealth_atTop`, `measure_sup_kellyWealth_eq_top`.
- **Lemma 4.10 & Proposition 4.11 (`(4.58)`–`(4.65)`, `KELLYBINARYFINAL.tex:880-939`)**:
  `integral_martingalePart_eq_zero_step`, `integral_martingalePart_eq_initial`,
  `integral_eq_integral_martingalePart_add_predictablePart`, `integral_predictablePart_eq_sub`,
  `discountedKellyWealth`, `deterministicKellyDrift`, `martingale_discountedKellyWealth`,
  `integral_discountedKellyWealth`, `integral_kellyWealth_eq_discounted_add_drift`,
  `kellyWealth_eq_discountedKellyWealth_mul`, `ae_predictablePart_kellyWealth`,
  `ae_martingalePart_kellyWealth`, `integral_predictablePart_kellyWealth`,
  `errata_prop_4_11_not_ae_eq_discounted_add_drift`,
  `errata_prop_4_11_predictablePart_not_ae_const`.
-/

public section

namespace Papers.arxiv_2502_16859

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Exact expected wealth vs. factored binomial-surrogate expectation -/

section ExpectedWealth

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- Exact expected wealth `W₀ * (1 + F * (2 * p - 1)) ^ N` after `N` independent `{1, -1}`-valued
Bernoulli trials with win probability `p`. -/
theorem integral_kellyWealth (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    P[kellyWealth W₀ F Z N] = W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  induction N with
  | zero =>
    rw [funext (kellyWealth_zero W₀ F Z), integral_const, probReal_univ, one_smul, pow_zero,
      mul_one]
  | succ n ih =>
    have hmul : kellyWealth W₀ F Z (n + 1) =
        fun ω ↦ kellyWealth W₀ F Z n ω * (1 + F * Z n ω) :=
      funext (kellyWealth_succ_mul W₀ F Z n)
    have hind_step : IndepFun (kellyWealth W₀ F Z n) (fun ω ↦ 1 + F * Z n ω) P :=
      (indepFun_kellyWealth_step hindep hZ W₀ F n).comp
        (φ := id) (ψ := fun x : ℝ ↦ 1 + F * x) measurable_id (by fun_prop)
    have hstep_int : P[fun ω ↦ 1 + F * Z n ω] = 1 + F * (2 * (p : ℝ) - 1) := by
      rw [integral_add (integrable_const 1)
          ((integrable_of_hasLaw_bernoulli_pm_one (hZ n)).const_mul F),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_of_hasLaw_bernoulli_pm_one (hZ n)]
    rw [hmul, hind_step.integral_fun_mul_eq_mul_integral
        (integrable_kellyWealth hZ W₀ F n).aestronglyMeasurable
        ((hZ n).aemeasurable.const_mul F |>.const_add 1).aestronglyMeasurable,
      ih, hstep_int, pow_succ, mul_assoc]

/-- Factored binomial-surrogate expected wealth `W₀ * (1 + p * F) ^ N * (1 - (1 - p) * F) ^ N`
obtained by treating win and loss counts as independent binomial random variables. -/
def factoredExpectedWealth (W₀ F p : ℝ) (N : ℕ) : ℝ :=
  W₀ * (1 + p * F) ^ N * (1 - (1 - p) * F) ^ N

/-- Unfolding identity for `factoredExpectedWealth`. -/
theorem factoredExpectedWealth_def (W₀ F p : ℝ) (N : ℕ) :
    factoredExpectedWealth W₀ F p N = W₀ * (1 + p * F) ^ N * (1 - (1 - p) * F) ^ N := by
  rw [factoredExpectedWealth]

/-- At `N = 0` trials, `factoredExpectedWealth` equals the initial wealth `W₀`. -/
@[simp, grind =]
theorem factoredExpectedWealth_zero (W₀ F p : ℝ) :
    factoredExpectedWealth W₀ F p 0 = W₀ := by
  simp [factoredExpectedWealth_def]

/-- Single-power representation `W₀ * ((1 + p * F) * (1 - (1 - p) * F)) ^ N` of
`factoredExpectedWealth`. -/
theorem factoredExpectedWealth_eq_pow (W₀ F p : ℝ) (N : ℕ) :
    factoredExpectedWealth W₀ F p N = W₀ * ((1 + p * F) * (1 - (1 - p) * F)) ^ N := by
  rw [factoredExpectedWealth_def, mul_pow, mul_assoc]

/-- Expanded quadratic-base representation
`W₀ * (1 + F * (2 * p - 1) - p * (1 - p) * F ^ 2) ^ N` of `factoredExpectedWealth`. -/
theorem factoredExpectedWealth_eq_quadratic_pow (W₀ F p : ℝ) (N : ℕ) :
    factoredExpectedWealth W₀ F p N =
      W₀ * (1 + F * (2 * p - 1) - p * (1 - p) * F ^ 2) ^ N := by
  rw [factoredExpectedWealth_eq_pow]
  congr 2
  ring

/-- For independent binomial random variables `U ~ Bin(N, p)` and
`V ~ Bin(N, unitInterval.symm p)`, the expectation of `W₀ * (1 + F) ^ U * (1 - F) ^ V` equals
`factoredExpectedWealth W₀ F p N`. -/
theorem integral_pow_mul_pow_of_indepFun_binomial {U V : Ω → ℕ} {N : ℕ}
    (hU : HasLaw U Bin(N, p) P) (hV : HasLaw V Bin(N, unitInterval.symm p) P)
    (hUV : IndepFun U V P) (W₀ F : ℝ) :
    P[fun ω ↦ W₀ * (1 + F) ^ U ω * (1 - F) ^ V ω] = factoredExpectedWealth W₀ F p N := by
  have hind : IndepFun (fun ω ↦ (1 + F) ^ U ω) (fun ω ↦ (1 - F) ^ V ω) P :=
    hUV.comp Measurable.of_discrete Measurable.of_discrete
  have hU_int : P[fun ω ↦ (1 + F) ^ U ω] = (1 + (p : ℝ) * F) ^ N := by
    calc
      P[fun ω ↦ (1 + F) ^ U ω] = ∫ k : ℕ, (1 + F) ^ k ∂Bin(N, p) :=
        hU.integral_comp (f := fun k : ℕ ↦ (1 + F) ^ k) (by fun_prop)
      _ = TauCeti.Probability.pgf id Bin(N, p) (1 + F) :=
        (TauCeti.Probability.pgf_def id Bin(N, p) (1 + F)).symm
      _ = (1 - (p : ℝ) + (p : ℝ) * (1 + F)) ^ N :=
        TauCeti.Probability.pgf_binomial N p (1 + F)
      _ = (1 + (p : ℝ) * F) ^ N := by ring
  have hV_int : P[fun ω ↦ (1 - F) ^ V ω] = (1 - (1 - (p : ℝ)) * F) ^ N := by
    calc
      P[fun ω ↦ (1 - F) ^ V ω] = ∫ k : ℕ, (1 - F) ^ k ∂Bin(N, unitInterval.symm p) :=
        hV.integral_comp (f := fun k : ℕ ↦ (1 - F) ^ k) (by fun_prop)
      _ = TauCeti.Probability.pgf id Bin(N, unitInterval.symm p) (1 - F) :=
        (TauCeti.Probability.pgf_def id Bin(N, unitInterval.symm p) (1 - F)).symm
      _ = (1 - (unitInterval.symm p : ℝ) + (unitInterval.symm p : ℝ) * (1 - F)) ^ N :=
        TauCeti.Probability.pgf_binomial N (unitInterval.symm p) (1 - F)
      _ = (1 - (1 - (p : ℝ)) * F) ^ N := by simp only [unitInterval.coe_symm_eq]; ring
  have heq : (fun ω ↦ W₀ * (1 + F) ^ U ω * (1 - F) ^ V ω) =
      fun ω ↦ W₀ * ((1 + F) ^ U ω * (1 - F) ^ V ω) := by
    funext ω; ring
  rw [heq, integral_const_mul,
    hind.integral_fun_mul_eq_mul_integral
      (Measurable.of_discrete.comp_aemeasurable hU.aemeasurable).aestronglyMeasurable
      (Measurable.of_discrete.comp_aemeasurable hV.aemeasurable).aestronglyMeasurable,
    hU_int, hV_int, factoredExpectedWealth_def, mul_assoc]

/-- In a single `N`-trial binary game with `0 < W₀`, `1 ≤ N`, `0 < p < 1`, `F ≠ 0`, and `|F| ≤ 1`,
`factoredExpectedWealth W₀ F p N` is strictly smaller than the true expected wealth
`P[kellyWealth W₀ F Z N]`. -/
theorem factoredExpectedWealth_lt_integral_kellyWealth {W₀ F : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hN : 1 ≤ N) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hF0 : F ≠ 0) (hF1 : |F| ≤ 1) :
    factoredExpectedWealth W₀ F p N < P[kellyWealth W₀ F Z N] := by
  obtain ⟨hFlo, hFhi⟩ := abs_le.mp hF1
  have hbase_nonneg : 0 ≤ (1 + (p : ℝ) * F) * (1 - (1 - (p : ℝ)) * F) := by
    have h1 : 0 ≤ 1 + (p : ℝ) * F := by nlinarith
    have h2 : 0 ≤ 1 - (1 - (p : ℝ)) * F := by nlinarith
    exact mul_nonneg h1 h2
  have hquad_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) * F ^ 2 :=
    mul_pos (mul_pos hp0 (sub_pos.mpr hp1)) (sq_pos_of_ne_zero hF0)
  have hbase_eq : (1 + (p : ℝ) * F) * (1 - (1 - (p : ℝ)) * F) =
      1 + F * (2 * (p : ℝ) - 1) - (p : ℝ) * (1 - (p : ℝ)) * F ^ 2 := by ring
  have hlt_base : (1 + (p : ℝ) * F) * (1 - (1 - (p : ℝ)) * F) < 1 + F * (2 * (p : ℝ) - 1) := by
    linarith
  rw [factoredExpectedWealth_eq_pow, integral_kellyWealth hindep hZ W₀ F N]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hlt_base hbase_nonneg (Nat.one_le_iff_ne_zero.mp hN)) hW₀

/-- Under the hypotheses of `factoredExpectedWealth_lt_integral_kellyWealth`, the factored
surrogate does not equal the true single-game expected wealth. -/
theorem errata_lem_4_3_factoredExpectedWealth_ne {W₀ F : ℝ} {N : ℕ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hN : 1 ≤ N) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hF0 : F ≠ 0) (hF1 : |F| ≤ 1) :
    factoredExpectedWealth W₀ F p N ≠ P[kellyWealth W₀ F Z N] :=
  (factoredExpectedWealth_lt_integral_kellyWealth hindep hZ hW₀ hN hp0 hp1 hF0 hF1).ne

/-- Concrete single-trial witness at `W₀ = 1`, `F = 1 / 5`, `p = 3 / 5`, and `N = 1` where
`factoredExpectedWealth` strictly underestimates `P[kellyWealth]`. -/
theorem errata_lem_4_3_ne_three_fifths :
    factoredExpectedWealth 1 (1 / 5) (3 / 5) 1 ≠
      (bernoulliGameMeasure ⟨3 / 5, by norm_num⟩)[kellyWealth 1 (1 / 5) bernoulliOutcome 1] :=
  errata_lem_4_3_factoredExpectedWealth_ne (p := ⟨3 / 5, by norm_num⟩)
    (iIndepFun_bernoulliOutcome _) (hasLaw_bernoulliOutcome _) zero_lt_one le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma abs_pow_sub_pow_le {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hM : 0 ≤ M)
    (N : ℕ) :
    |a ^ N - b ^ N| ≤ N * M ^ (N - 1) * |a - b| := by
  induction N with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hdecomp : a ^ (m + 2) - b ^ (m + 2) =
          a * (a ^ (m + 1) - b ^ (m + 1)) + b ^ (m + 1) * (a - b) := by ring
      have h1 : |a * (a ^ (m + 1) - b ^ (m + 1))| ≤
          M * ((m + 1 : ℕ) * M ^ m * |a - b|) := by
        rw [abs_mul]
        exact mul_le_mul ha (by simpa using ih) (abs_nonneg _) hM
      have h2 : |b ^ (m + 1) * (a - b)| ≤ M ^ (m + 1) * |a - b| := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg b) hb (m + 1))
          (abs_nonneg _)
      calc
        |a ^ (m + 2) - b ^ (m + 2)|
          ≤ |a * (a ^ (m + 1) - b ^ (m + 1))| + |b ^ (m + 1) * (a - b)| := by
            rw [hdecomp]; exact abs_add_le _ _
        _ ≤ M * ((m + 1 : ℕ) * M ^ m * |a - b|) + M ^ (m + 1) * |a - b| := add_le_add h1 h2
        _ = (m + 2 : ℕ) * M ^ (m + 1) * |a - b| := by push_cast; ring

/-- For fixed `W₀`, `p`, and `N`, the difference between `factoredExpectedWealth W₀ F p N` and
`W₀ * (1 + F * (2 * p - 1)) ^ N` is `O(F ^ 2)` as `F → 0`. -/
theorem isBigO_factoredExpectedWealth_sub (W₀ p : ℝ) (N : ℕ) :
    Asymptotics.IsBigO (𝓝 0)
      (fun F ↦ factoredExpectedWealth W₀ F p N - W₀ * (1 + F * (2 * p - 1)) ^ N)
      (fun F ↦ F ^ 2) := by
  set M := 1 + |2 * p - 1| + |p * (1 - p)|
  have hM : 0 ≤ M := by positivity
  refine Asymptotics.IsBigO.of_bound (|W₀| * (N * M ^ (N - 1) * |p * (1 - p)|)) ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with F hF
  have hFabs : |F| ≤ 1 := abs_le.mpr ⟨hF.1.le, hF.2.le⟩
  have hF2 : F ^ 2 ≤ 1 := by nlinarith [hF.1, hF.2]
  set a := 1 + F * (2 * p - 1) - p * (1 - p) * F ^ 2
  set b := 1 + F * (2 * p - 1)
  have hb : |b| ≤ M := by
    calc
      |1 + F * (2 * p - 1)| ≤ 1 + |F| * |2 * p - 1| := by
        simpa [abs_mul] using abs_add_le (1 : ℝ) (F * (2 * p - 1))
      _ ≤ 1 + 1 * |2 * p - 1| :=
        add_le_add_right (mul_le_mul_of_nonneg_right hFabs (abs_nonneg _)) 1
      _ ≤ M := by dsimp [M]; linarith [abs_nonneg (p * (1 - p))]
  have ha : |a| ≤ M := by
    calc
      |b - p * (1 - p) * F ^ 2| ≤ |b| + |p * (1 - p)| * |F ^ 2| := by
        rw [sub_eq_add_neg, ← abs_mul, ← abs_neg (p * (1 - p) * F ^ 2)]
        exact abs_add_le b (-(p * (1 - p) * F ^ 2))
      _ ≤ (1 + |2 * p - 1|) + |p * (1 - p)| * 1 := by
        have hb' : |b| ≤ 1 + |2 * p - 1| := by
          calc
            |1 + F * (2 * p - 1)| ≤ 1 + |F| * |2 * p - 1| := by
              simpa [abs_mul] using abs_add_le (1 : ℝ) (F * (2 * p - 1))
            _ ≤ 1 + 1 * |2 * p - 1| :=
              add_le_add_right (mul_le_mul_of_nonneg_right hFabs (abs_nonneg _)) 1
            _ = 1 + |2 * p - 1| := by ring
        have hF2' : |F ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg F)]; exact hF2
        exact add_le_add hb' (mul_le_mul_of_nonneg_left hF2' (abs_nonneg _))
      _ = M := by dsimp [M]; ring
  rw [factoredExpectedWealth_eq_quadratic_pow, ← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (sq_nonneg F)]
  have hpow := abs_pow_sub_pow_le ha hb hM N
  have hab : |a - b| = |p * (1 - p)| * F ^ 2 := by
    dsimp [a, b]
    rw [show 1 + F * (2 * p - 1) - p * (1 - p) * F ^ 2 - (1 + F * (2 * p - 1)) =
      -(p * (1 - p) * F ^ 2) by ring, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg F)]
  rw [hab] at hpow
  calc
    |W₀| * |a ^ N - b ^ N| ≤ |W₀| * (N * M ^ (N - 1) * (|p * (1 - p)| * F ^ 2)) :=
      mul_le_mul_of_nonneg_left hpow (abs_nonneg W₀)
    _ = |W₀| * (N * M ^ (N - 1) * |p * (1 - p)|) * F ^ 2 := by ring

/-- For `W₀ ≠ 0` and fixed `N`, the ratio
`factoredExpectedWealth W₀ F p N / P[kellyWealth W₀ F Z N]` converges to `1` as `F → 0`. -/
theorem tendsto_factoredExpectedWealth_div_integral_kellyWealth {W₀ : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : W₀ ≠ 0) (N : ℕ) :
    Tendsto (fun F ↦ factoredExpectedWealth W₀ F p N / P[kellyWealth W₀ F Z N]) (𝓝 0) (𝓝 1) := by
  have heq : (fun F ↦ factoredExpectedWealth W₀ F p N / P[kellyWealth W₀ F Z N]) =
      fun F ↦ factoredExpectedWealth W₀ F p N / (W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N) := by
    funext F
    rw [integral_kellyWealth hindep hZ W₀ F N]
  rw [heq]
  have hnum : ContinuousAt (fun F ↦ factoredExpectedWealth W₀ F p N) 0 := by
    rw [funext fun F ↦ factoredExpectedWealth_def W₀ F p N]
    fun_prop
  have hden : ContinuousAt (fun F : ℝ ↦ W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N) 0 := by fun_prop
  have hval :
      factoredExpectedWealth W₀ 0 (p : ℝ) N / (W₀ * (1 + 0 * (2 * (p : ℝ) - 1)) ^ N) = 1 := by
    rw [factoredExpectedWealth_def]
    simp [hW₀]
  have ht : Tendsto (fun F ↦ factoredExpectedWealth W₀ F p N /
      (W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N)) (𝓝 0)
      (𝓝 (factoredExpectedWealth W₀ 0 (p : ℝ) N / (W₀ * (1 + 0 * (2 * (p : ℝ) - 1)) ^ N))) :=
    (hnum.div hden (by simp [hW₀])).tendsto
  rwa [hval] at ht

/-- At the Kelly fraction `F = kellyFraction p`, expected wealth equals
`W₀ * (1 + (2 * p - 1) ^ 2) ^ N`. -/
theorem integral_kellyWealth_kellyFraction (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    P[kellyWealth W₀ (kellyFraction p) Z N] = W₀ * (1 + (2 * (p : ℝ) - 1) ^ 2) ^ N := by
  rw [integral_kellyWealth hindep hZ W₀ (kellyFraction p) N, kellyFraction_eq_two_mul_sub_one, sq]

/-- Polynomial form `W₀ * (4 * p ^ 2 - 4 * p + 2) ^ N` of expected wealth at `kellyFraction p`. -/
theorem integral_kellyWealth_kellyFraction_eq_poly (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    P[kellyWealth W₀ (kellyFraction p) Z N] =
      W₀ * (4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 2) ^ N := by
  rw [integral_kellyWealth_kellyFraction hindep hZ W₀ N]
  congr 2
  ring

/-- Factored form `W₀ * (1 + p ^ 2 - p * (1 - p)) ^ N * (1 - p * (1 - p) + (1 - p) ^ 2) ^ N` of
`factoredExpectedWealth` evaluated at `kellyFraction p`. -/
theorem factoredExpectedWealth_kellyFraction (W₀ p : ℝ) (N : ℕ) :
    factoredExpectedWealth W₀ (kellyFraction p) p N =
      W₀ * (1 + p ^ 2 - p * (1 - p)) ^ N * (1 - p * (1 - p) + (1 - p) ^ 2) ^ N := by
  rw [factoredExpectedWealth_def, kellyFraction_def]
  congr 2 <;> congr 1 <;> ring

/-- Quartic-polynomial form `W₀ * (4 * p ^ 4 - 8 * p ^ 3 + 9 * p ^ 2 - 5 * p + 2) ^ N` of
`factoredExpectedWealth` evaluated at `kellyFraction p`. -/
theorem factoredExpectedWealth_kellyFraction_eq_quartic (W₀ p : ℝ) (N : ℕ) :
    factoredExpectedWealth W₀ (kellyFraction p) p N =
      W₀ * (4 * p ^ 4 - 8 * p ^ 3 + 9 * p ^ 2 - 5 * p + 2) ^ N := by
  rw [factoredExpectedWealth_eq_pow, kellyFraction_eq_two_mul_sub_one]
  congr 2
  ring

/-- For a fair game (`p = 1 / 2`), expected wealth at `kellyFraction p` stays constant at `W₀`. -/
theorem integral_kellyWealth_kellyFraction_of_fair (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (hp : (p : ℝ) = 1 / 2)
    (W₀ : ℝ) (N : ℕ) :
    P[kellyWealth W₀ (kellyFraction p) Z N] = W₀ := by
  rw [integral_kellyWealth_kellyFraction hindep hZ W₀ N, hp]
  norm_num

/-- At `p = 1 / 2`, `factoredExpectedWealth W₀ (kellyFraction (1 / 2)) (1 / 2) N` equals `W₀`. -/
theorem factoredExpectedWealth_kellyFraction_one_half (W₀ : ℝ) (N : ℕ) :
    factoredExpectedWealth W₀ (kellyFraction (1 / 2)) (1 / 2) N = W₀ := by
  rw [factoredExpectedWealth_kellyFraction_eq_quartic]
  norm_num

/-! ### Monotonicity of expected wealth vs. quadratic surrogate in the overbetting realm -/

/-- Exact expected wealth `N ↦ P[kellyWealth W₀ F Z N]` is strictly increasing whenever `0 < W₀`,
`0 < F`, and `1 / 2 < p`. -/
theorem strictMono_integral_kellyWealth {W₀ F : ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : 0 < F) (hp : 1 / 2 < (p : ℝ)) :
    StrictMono (fun N ↦ P[kellyWealth W₀ F Z N]) := by
  intro m n hmn
  dsimp only
  rw [integral_kellyWealth hindep hZ W₀ F m, integral_kellyWealth hindep hZ W₀ F n]
  have hgt1 : 1 < 1 + F * (2 * (p : ℝ) - 1) := by
    linarith [mul_pos hF (show 0 < 2 * (p : ℝ) - 1 by linarith)]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hgt1 hmn) hW₀

/-- For `0 < F` and `0 < p < 1`, the single-trial base `(1 + p * F) * (1 - (1 - p) * F)` of
`factoredExpectedWealth` is strictly less than `1` iff `(2 * p - 1) / (p * (1 - p)) < F`. -/
theorem factoredExpectedWealth_base_lt_one_iff {F p : ℝ} (hF : 0 < F) (hp0 : 0 < p)
    (hp1 : p < 1) :
    (1 + p * F) * (1 - (1 - p) * F) < 1 ↔ (2 * p - 1) / (p * (1 - p)) < F := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  rw [div_lt_iff₀ hpq]
  have hid : (1 + p * F) * (1 - (1 - p) * F) - 1 = F * (2 * p - 1 - p * (1 - p) * F) := by ring
  constructor
  · intro hlt
    have hneg : F * (2 * p - 1 - p * (1 - p) * F) < 0 := by linarith
    have hsub : 2 * p - 1 - p * (1 - p) * F < 0 :=
      (mul_neg_iff.mp hneg).resolve_right (fun h ↦ h.1.not_gt hF) |>.2
    linarith
  · intro hlt
    have hneg : F * (2 * p - 1 - p * (1 - p) * F) < 0 :=
      mul_neg_of_pos_of_neg hF (by linarith)
    linarith

private lemma factoredExpectedWealth_base_pos {F p : ℝ} (hF0 : 0 < F) (hF1 : F ≤ 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < (1 + p * F) * (1 - (1 - p) * F) := by
  have h1 : 0 < 1 + p * F := by linarith [mul_pos hp0 hF0]
  have h2 : 0 < 1 - (1 - p) * F := by
    have hle : (1 - p) * F ≤ 1 - p := mul_le_of_le_one_right (sub_pos.mpr hp1).le hF1
    linarith
  exact mul_pos h1 h2

/-- When `0 < W₀`, `0 < p < 1`, `0 < F ≤ 1`, and `(2 * p - 1) / (p * (1 - p)) < F`,
`factoredExpectedWealth W₀ F p` is strictly decreasing in `N`. -/
theorem strictAnti_factoredExpectedWealth {W₀ F p : ℝ} (hW₀ : 0 < W₀) (hp0 : 0 < p)
    (hp1 : p < 1) (hF0 : 0 < F) (hF1 : F ≤ 1) (hFgt : (2 * p - 1) / (p * (1 - p)) < F) :
    StrictAnti (factoredExpectedWealth W₀ F p) := by
  intro m n hmn
  rw [factoredExpectedWealth_eq_pow, factoredExpectedWealth_eq_pow]
  exact mul_lt_mul_of_pos_left
    (pow_lt_pow_right_of_lt_one₀ (factoredExpectedWealth_base_pos hF0 hF1 hp0 hp1)
      ((factoredExpectedWealth_base_lt_one_iff hF0 hp0 hp1).mpr hFgt) hmn) hW₀

/-- Under the hypotheses of `strictAnti_factoredExpectedWealth`,
`factoredExpectedWealth W₀ F p N` converges to `0` as `N → ∞`. -/
theorem tendsto_factoredExpectedWealth_atTop_zero {W₀ F p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hF0 : 0 < F) (hF1 : F ≤ 1) (hFgt : (2 * p - 1) / (p * (1 - p)) < F) (W₀' : ℝ := W₀) :
    Tendsto (factoredExpectedWealth W₀' F p) atTop (𝓝 0) := by
  rw [funext (factoredExpectedWealth_eq_pow W₀' F p), ← mul_zero W₀']
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (factoredExpectedWealth_base_pos hF0 hF1 hp0 hp1).le
    ((factoredExpectedWealth_base_lt_one_iff hF0 hp0 hp1).mpr hFgt)).const_mul W₀'

/-- Conversely, when `0 < W₀`, `0 < p < 1`, and `0 < F < (2 * p - 1) / (p * (1 - p))`,
`factoredExpectedWealth W₀ F p` is strictly increasing in `N`. -/
theorem strictMono_factoredExpectedWealth {W₀ F p : ℝ} (hW₀ : 0 < W₀) (hp0 : 0 < p)
    (hp1 : p < 1) (hF0 : 0 < F) (hFlt : F < (2 * p - 1) / (p * (1 - p))) :
    StrictMono (factoredExpectedWealth W₀ F p) := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hlt' : p * (1 - p) * F < 2 * p - 1 := by
    have h := (lt_div_iff₀ hpq).mp hFlt
    linarith [show p * (1 - p) * F = F * (p * (1 - p)) by ring]
  have hgt1 : 1 < (1 + p * F) * (1 - (1 - p) * F) := by
    have hid : (1 + p * F) * (1 - (1 - p) * F) - 1 = F * (2 * p - 1 - p * (1 - p) * F) := by ring
    linarith [mul_pos hF0 (sub_pos.mpr hlt')]
  intro m n hmn
  rw [factoredExpectedWealth_eq_pow, factoredExpectedWealth_eq_pow]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hgt1 hmn) hW₀

/-- When `0 < W₀`, `0 < p < 1`, and `0 < F < (2 * p - 1) / (p * (1 - p))`,
`factoredExpectedWealth W₀ F p N` diverges to `+∞` as `N → ∞`. -/
theorem tendsto_factoredExpectedWealth_atTop_atTop {W₀ F p : ℝ} (hW₀ : 0 < W₀) (hp0 : 0 < p)
    (hp1 : p < 1) (hF0 : 0 < F) (hFlt : F < (2 * p - 1) / (p * (1 - p))) :
    Tendsto (factoredExpectedWealth W₀ F p) atTop atTop := by
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hlt' : p * (1 - p) * F < 2 * p - 1 := by
    have h := (lt_div_iff₀ hpq).mp hFlt
    linarith [show p * (1 - p) * F = F * (p * (1 - p)) by ring]
  have hgt1 : 1 < (1 + p * F) * (1 - (1 - p) * F) := by
    have hid : (1 + p * F) * (1 - (1 - p) * F) - 1 = F * (2 * p - 1 - p * (1 - p) * F) := by ring
    linarith [mul_pos hF0 (sub_pos.mpr hlt')]
  rw [funext (factoredExpectedWealth_eq_pow W₀ F p)]
  exact Tendsto.const_mul_atTop hW₀ (tendsto_pow_atTop_atTop_of_one_lt hgt1)

/-- At `p = 53 / 100` and `F = 1 / 5`, the fraction `F` lies strictly inside the overbetting
supermartingale interval `(criticalFraction (53 / 100), 1)`, yet `factoredExpectedWealth 1 (1 / 5)
(53 / 100)` is strictly increasing and diverges to `+∞`. -/
theorem errata_sec_4_1_factoredExpectedWealth_grows_at_53_100 :
    (1 / 5 : ℝ) ∈ Set.Ioo (criticalFraction (53 / 100)) 1 ∧
      StrictMono (factoredExpectedWealth 1 (1 / 5) (53 / 100)) ∧
      Tendsto (factoredExpectedWealth 1 (1 / 5) (53 / 100)) atTop atTop := by
  have hc_lt : criticalFraction (53 / 100) < 2 * kellyFraction (53 / 100) :=
    criticalFraction_lt_two_mul_kellyFraction (by norm_num) (by norm_num)
  have hk_eq : 2 * kellyFraction (53 / 100) = 3 / 25 := by
    rw [kellyFraction_eq_two_mul_sub_one]; norm_num
  refine ⟨⟨by linarith, by norm_num⟩,
    strictMono_factoredExpectedWealth zero_lt_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num),
    tendsto_factoredExpectedWealth_atTop_atTop zero_lt_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)⟩

end ExpectedWealth

/-! ### Exponential upper bounds and small-fraction asymptotics of expected wealth -/

section ExponentialApproximation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- Universal exponential upper bound `P[kellyWealth W₀ F Z N] ≤ W₀ * exp (N * F * (2 * p - 1))`
for `0 ≤ W₀` and `|F| ≤ 1`. -/
theorem integral_kellyWealth_le_exp {W₀ F : ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : |F| ≤ 1) (N : ℕ) :
    P[kellyWealth W₀ F Z N] ≤ W₀ * Real.exp ((N : ℝ) * F * (2 * (p : ℝ) - 1)) := by
  obtain ⟨hFlo, hFhi⟩ := abs_le.mp hF
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hnonneg : 0 ≤ 1 + F * (2 * (p : ℝ) - 1) := by
    have hid : 1 + F * (2 * (p : ℝ) - 1) = (p : ℝ) * (1 + F) + (1 - (p : ℝ)) * (1 - F) := by ring
    rw [hid]
    exact add_nonneg (mul_nonneg hp0 (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hstep : 1 + F * (2 * (p : ℝ) - 1) ≤ Real.exp (F * (2 * (p : ℝ) - 1)) := by
    linarith [Real.add_one_le_exp (F * (2 * (p : ℝ) - 1))]
  rw [integral_kellyWealth hindep hZ W₀ F N,
    show (N : ℝ) * F * (2 * (p : ℝ) - 1) = (N : ℝ) * (F * (2 * (p : ℝ) - 1)) by ring,
    Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hstep N) hW₀

/-- Universal exponential upper bound
`factoredExpectedWealth W₀ F p N ≤ W₀ * exp (N * F * (2 * p - 1))` for `0 ≤ W₀`, `0 ≤ p ≤ 1`,
and `|F| ≤ 1`. -/
theorem factoredExpectedWealth_le_exp {W₀ F p : ℝ} (hW₀ : 0 ≤ W₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hF : |F| ≤ 1) (N : ℕ) :
    factoredExpectedWealth W₀ F p N ≤ W₀ * Real.exp ((N : ℝ) * F * (2 * p - 1)) := by
  obtain ⟨hFlo, hFhi⟩ := abs_le.mp hF
  have h1_nonneg : 0 ≤ 1 + p * F := by nlinarith
  have h2_nonneg : 0 ≤ 1 - (1 - p) * F := by nlinarith
  have hbase_le : (1 + p * F) * (1 - (1 - p) * F) ≤ Real.exp (F * (2 * p - 1)) := by
    calc
      (1 + p * F) * (1 - (1 - p) * F)
        ≤ Real.exp (p * F) * Real.exp (-(1 - p) * F) := by
          refine mul_le_mul ?_ ?_ h2_nonneg (Real.exp_pos _).le
          · linarith [Real.add_one_le_exp (p * F)]
          · linarith [Real.add_one_le_exp (-(1 - p) * F)]
      _ = Real.exp (F * (2 * p - 1)) := by
          rw [← Real.exp_add]; congr 1; ring
  rw [factoredExpectedWealth_eq_pow,
    show (N : ℝ) * F * (2 * p - 1) = (N : ℝ) * (F * (2 * p - 1)) by ring,
    Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg h1_nonneg h2_nonneg) hbase_le N) hW₀

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have hpos : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hlo : x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hinv
    have hfrac : x + ((1 + x)⁻¹ - 1) = x ^ 2 / (1 + x) := by field_simp [hpos.ne']; ring
    have hdiv : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg x]⟩

private lemma abs_exp_sub_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - (1 + x)| ≤ 2 * x ^ 2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have hpos : 0 < 1 - x := by linarith
  have hlo : 0 ≤ Real.exp x - (1 + x) := by linarith [Real.add_one_le_exp x]
  have hinv : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [Real.exp_neg] at hinv
  have hexp_le : Real.exp x ≤ (1 - x)⁻¹ := by
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      calc
        (1 - x) * Real.exp x ≤ (Real.exp x)⁻¹ * Real.exp x :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_pos x).le
        _ = 1 := inv_mul_cancel₀ (Real.exp_pos x).ne'
    rwa [← le_inv_mul_iff₀ hpos, mul_one] at hmul
  have hdiff : (1 - x)⁻¹ - (1 + x) ≤ 2 * x ^ 2 := by
    rw [show (1 - x)⁻¹ - (1 + x) = x ^ 2 / (1 - x) by field_simp [hpos.ne']; ring,
      div_le_iff₀ hpos]
    nlinarith [sq_nonneg x]
  rw [abs_of_nonneg hlo]
  linarith

/-- Logarithmic expansion residual
`log (factoredExpectedWealth 1 F p N) - N * F * (2 * p - 1) = O(F ^ 2)` as `F → 0`
for `0 < p < 1`. -/
theorem isBigO_log_factoredExpectedWealth_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) :
    Asymptotics.IsBigO (𝓝 0)
      (fun F ↦ Real.log (factoredExpectedWealth 1 F p N) - (N : ℝ) * F * (2 * p - 1))
      (fun F ↦ F ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (4 * (N : ℝ)) ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)] with F hF
  have hFabs : |F| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hF.1], hF.2.le⟩
  have hpF : |p * F| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hp0]
    nlinarith
  have hqF : |-(1 - p) * F| ≤ 1 / 2 := by
    rw [abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hp1)]
    nlinarith
  have h1pos : 0 < 1 + p * F := by linarith [(abs_le.mp hpF).1]
  have h2pos : 0 < 1 - (1 - p) * F := by linarith [(abs_le.mp hqF).1]
  have hlog : Real.log (factoredExpectedWealth 1 F p N) =
      (N : ℝ) * Real.log (1 + p * F) + (N : ℝ) * Real.log (1 - (1 - p) * F) := by
    rw [factoredExpectedWealth_def, one_mul,
      Real.log_mul (pow_pos h1pos N).ne' (pow_pos h2pos N).ne',
      Real.log_pow, Real.log_pow]
  rw [hlog, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg F),
    show (N : ℝ) * Real.log (1 + p * F) + (N : ℝ) * Real.log (1 - (1 - p) * F) -
        (N : ℝ) * F * (2 * p - 1) =
      (N : ℝ) * ((Real.log (1 + p * F) - p * F) +
        (Real.log (1 + (-(1 - p) * F)) - (-(1 - p) * F))) by ring,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
  have hb1 := abs_log_one_add_sub_le hpF
  have hb2 := abs_log_one_add_sub_le hqF
  have hsum : |(Real.log (1 + p * F) - p * F) +
      (Real.log (1 + (-(1 - p) * F)) - (-(1 - p) * F))| ≤ 4 * F ^ 2 := by
    calc
      |(Real.log (1 + p * F) - p * F) +
          (Real.log (1 + (-(1 - p) * F)) - (-(1 - p) * F))|
        ≤ |Real.log (1 + p * F) - p * F| +
            |Real.log (1 + (-(1 - p) * F)) - (-(1 - p) * F)| := abs_add_le _ _
      _ ≤ 2 * (p * F) ^ 2 + 2 * (-(1 - p) * F) ^ 2 := add_le_add hb1 hb2
      _ ≤ 2 * F ^ 2 + 2 * F ^ 2 := by
            have hp2 : p ^ 2 ≤ 1 := by nlinarith
            have hq2 : (1 - p) ^ 2 ≤ 1 := by nlinarith
            nlinarith [sq_nonneg F]
      _ = 4 * F ^ 2 := by ring
  calc
    (N : ℝ) * |(Real.log (1 + p * F) - p * F) +
        (Real.log (1 + (-(1 - p) * F)) - (-(1 - p) * F))|
      ≤ (N : ℝ) * (4 * F ^ 2) := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg N)
    _ = 4 * (N : ℝ) * F ^ 2 := by ring

/-- Quadratic residual `P[kellyWealth W₀ F Z N] - W₀ * exp (N * F * (2 * p - 1)) = O(F ^ 2)` as
`F → 0` for fixed `N`. -/
theorem isBigO_integral_kellyWealth_sub_exp (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ : ℝ) (N : ℕ) :
    Asymptotics.IsBigO (𝓝 0)
      (fun F ↦ P[kellyWealth W₀ F Z N] - W₀ * Real.exp ((N : ℝ) * F * (2 * (p : ℝ) - 1)))
      (fun F ↦ F ^ 2) := by
  have heq : (fun F ↦ P[kellyWealth W₀ F Z N] -
        W₀ * Real.exp ((N : ℝ) * F * (2 * (p : ℝ) - 1))) =
      fun F ↦ W₀ * ((1 + F * (2 * (p : ℝ) - 1)) ^ N -
        (Real.exp (F * (2 * (p : ℝ) - 1))) ^ N) := by
    funext F
    rw [integral_kellyWealth hindep hZ W₀ F N,
      show (N : ℝ) * F * (2 * (p : ℝ) - 1) = (N : ℝ) * (F * (2 * (p : ℝ) - 1)) by ring,
      Real.exp_nat_mul]
    ring
  rw [heq]
  refine Asymptotics.IsBigO.of_bound (|W₀| * (N * (Real.exp 1) ^ (N - 1) * 2)) ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 2)] with F hF
  set x := F * (2 * (p : ℝ) - 1)
  have h2p : |2 * (p : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith [p.2.1], by linarith [p.2.2]⟩
  have hx : |x| ≤ 1 / 2 := by
    dsimp [x]
    rw [abs_mul]
    calc
      |F| * |2 * (p : ℝ) - 1| ≤ (1 / 2) * 1 :=
        mul_le_mul (abs_le.mpr ⟨by linarith [hF.1], hF.2.le⟩) h2p (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := mul_one _
  have ha : |1 + x| ≤ Real.exp 1 := by
    have h1 : |1 + x| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hx).1],
      by linarith [(abs_le.mp hx).2]⟩
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hb : |Real.exp x| ≤ Real.exp 1 := by
    rw [abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).2])
  have hpow := abs_pow_sub_pow_le ha hb (Real.exp_pos 1).le N
  have hexp_diff : |(1 + x) - Real.exp x| ≤ 2 * F ^ 2 := by
    rw [abs_sub_comm]
    calc
      |Real.exp x - (1 + x)| ≤ 2 * x ^ 2 := abs_exp_sub_one_add_le hx
      _ = 2 * F ^ 2 * |2 * (p : ℝ) - 1| ^ 2 := by dsimp [x]; rw [sq_abs]; ring
      _ ≤ 2 * F ^ 2 * 1 ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2p 2) (by positivity)
      _ = 2 * F ^ 2 := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg F)]
  calc
    |W₀| * |(1 + x) ^ N - Real.exp x ^ N|
      ≤ |W₀| * (N * Real.exp 1 ^ (N - 1) * (2 * F ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (hpow.trans (mul_le_mul_of_nonneg_left hexp_diff (by positivity))) (abs_nonneg W₀)
    _ = |W₀| * (N * Real.exp 1 ^ (N - 1) * 2) * F ^ 2 := by ring

/-- Quadratic residual `factoredExpectedWealth W₀ F p N - W₀ * exp (N * F * (2 * p - 1)) = O(F ^ 2)`
as `F → 0` for `p ∈ [0, 1]` and fixed `N`. -/
theorem isBigO_factoredExpectedWealth_sub_exp (W₀ : ℝ) (p : unitInterval) (N : ℕ) :
    Asymptotics.IsBigO (𝓝 0)
      (fun F ↦ factoredExpectedWealth W₀ F p N - W₀ * Real.exp ((N : ℝ) * F * (2 * (p : ℝ) - 1)))
      (fun F ↦ F ^ 2) := by
  have h1 := isBigO_factoredExpectedWealth_sub W₀ (p : ℝ) N
  have h2 := isBigO_integral_kellyWealth_sub_exp (iIndepFun_bernoulliOutcome p)
    (hasLaw_bernoulliOutcome p) W₀ N
  have h2' : Asymptotics.IsBigO (𝓝 0)
      (fun F ↦ W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N -
        W₀ * Real.exp ((N : ℝ) * F * (2 * (p : ℝ) - 1)))
      (fun F ↦ F ^ 2) := by
    refine h2.congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun F ↦ by
      dsimp only
      rw [integral_kellyWealth (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p)]
  simpa only [Pi.add_apply, sub_add_sub_cancel] using h1.add h2'

/-- Small-fraction asymptotic equivalence
`P[kellyWealth W₀ F Z N] / (W₀ * exp (N * F * (2 * p - 1))) → 1` as `F → 0` when `W₀ ≠ 0`. -/
theorem tendsto_integral_kellyWealth_div_exp {W₀ : ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (hW₀ : W₀ ≠ 0) (N : ℕ) :
    Tendsto
      (fun F ↦ P[kellyWealth W₀ F Z N] / (W₀ * Real.exp ((N : ℝ) * F * (2 * (p : ℝ) - 1))))
      (𝓝 0) (𝓝 1) := by
  have heq : (fun F ↦ P[kellyWealth W₀ F Z N] /
        (W₀ * Real.exp ((N : ℝ) * F * (2 * (p : ℝ) - 1)))) =
      fun F ↦ (W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N) /
        (W₀ * Real.exp ((N : ℝ) * F * (2 * (p : ℝ) - 1))) := by
    funext F
    rw [integral_kellyWealth hindep hZ W₀ F N]
  rw [heq]
  have hcont : ContinuousAt
      (fun F : ℝ ↦ (W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N) /
        (W₀ * Real.exp ((N : ℝ) * F * (2 * (p : ℝ) - 1)))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp [hW₀]
  simpa [hW₀] using hcont.tendsto

/-- Small-fraction asymptotic equivalence
`factoredExpectedWealth W₀ F p N / (W₀ * exp (N * F * (2 * p - 1))) → 1` as `F → 0` when
`W₀ ≠ 0`. -/
theorem tendsto_factoredExpectedWealth_div_exp {W₀ p : ℝ} (hW₀ : W₀ ≠ 0) (N : ℕ) :
    Tendsto
      (fun F ↦ factoredExpectedWealth W₀ F p N / (W₀ * Real.exp ((N : ℝ) * F * (2 * p - 1))))
      (𝓝 0) (𝓝 1) := by
  have heq : (fun F : ℝ ↦ factoredExpectedWealth W₀ F p N /
        (W₀ * Real.exp ((N : ℝ) * F * (2 * p - 1)))) =
      fun F : ℝ ↦ (W₀ * (1 + p * F) ^ N * (1 - (1 - p) * F) ^ N) /
        (W₀ * Real.exp ((N : ℝ) * F * (2 * p - 1))) := by
    funext F
    rw [factoredExpectedWealth_def]
  have hcont : ContinuousAt
      (fun F : ℝ ↦ factoredExpectedWealth W₀ F p N /
        (W₀ * Real.exp ((N : ℝ) * F * (2 * p - 1)))) 0 := by
    rw [heq]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simp [hW₀]
  have hval :
      factoredExpectedWealth W₀ 0 p N / (W₀ * Real.exp ((N : ℝ) * 0 * (2 * p - 1))) = 1 := by
    rw [factoredExpectedWealth_def]
    simp [hW₀]
  simpa only [hval] using hcont.tendsto

end ExponentialApproximation

/-! ### Doob submartingale maximal inequality and finite-horizon non-explosion -/

section MaximalInequality

/-- Doob's maximal inequality in real-measure `sup'` form for an almost-everywhere nonnegative
submartingale: `P.real {ω | c ≤ sup_{k ≤ N} S k ω} ≤ P[S N] / c` for `0 < c`. -/
theorem measureReal_sup'_ge_le_div {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} {c : ℝ}
    (hsub : Submartingale S ℱ P) (hnonneg : ∀ n, 0 ≤ᵐ[P] S n) (hc : 0 < c) (N : ℕ) :
    P.real {ω | c ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one fun k ↦ S k ω} ≤
      P[S N] / c := by
  let ε : ℝ≥0 := ⟨c, hc.le⟩
  have hpos_nonneg : 0 ≤ (S⁺) := fun n ω ↦ posPart_nonneg (S n ω)
  have hset : {ω | c ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one fun k ↦ S k ω} =
      {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one fun k ↦ (S⁺) k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, ε, Pi.posPart_apply,
      posPart_def, le_max_iff]
    refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right hc.not_ge⟩
  have hmax := maximal_ineq hsub.pos hpos_nonneg (ε := ε) N
  have hint_eq : P[(S⁺) N] = P[S N] := by
    refine integral_congr_ae ?_
    filter_upwards [hnonneg N] with ω hω
    simp only [Pi.zero_apply] at hω
    simp [posPart_def, max_eq_left hω]
  have hset_int_le :
      ∫ ω in {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one fun k ↦ (S⁺) k ω},
        (S⁺) N ω ∂P ≤ P[S N] := by
    rw [← hint_eq]
    exact setIntegral_le_integral (hsub.pos.integrable N)
      (Eventually.of_forall fun ω ↦ hpos_nonneg N ω)
  have hineq : (ε : ℝ≥0∞) *
      P {ω | c ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one fun k ↦ S k ω} ≤
      ENNReal.ofReal (P[S N]) := by
    rw [hset]
    exact hmax.trans (ENNReal.ofReal_le_ofReal hset_int_le)
  have hSN_nonneg : 0 ≤ P[S N] := integral_nonneg_of_ae (hnonneg N)
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hineq
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def,
    ENNReal.toReal_ofReal hSN_nonneg] at htoReal
  rwa [le_div_iff₀' hc]

/-- Doob's maximal inequality in existential `∃ k ≤ N` form for an almost-everywhere nonnegative
submartingale. -/
theorem measureReal_exists_le_ge_le_div {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ} {c : ℝ}
    (hsub : Submartingale S ℱ P) (hnonneg : ∀ n, 0 ≤ᵐ[P] S n) (hc : 0 < c) (N : ℕ) :
    P.real {ω | ∃ k ≤ N, c ≤ S k ω} ≤ P[S N] / c := by
  have hset : {ω | ∃ k ≤ N, c ≤ S k ω} =
      {ω | c ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one fun k ↦ S k ω} := by
    ext ω
    simp [Finset.le_sup'_iff]
  rw [hset]
  exact measureReal_sup'_ge_le_div hsub hnonneg hc N

section KellyMaximal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- Doob maximal upper bound `P.real {ω | ∃ k ≤ N, c ≤ W(k)} ≤ W₀ * (1 + F * (2 * p - 1)) ^ N / c`
for the proportional-betting wealth process in the submartingale regime (`0 ≤ W₀`, `F ∈ [0, 1]`,
`1 / 2 ≤ p`, `0 < c`). -/
theorem measureReal_sup_kellyWealth_ge_le {W₀ F c : ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : F ∈ Set.Icc 0 1) (hp : 1 / 2 ≤ (p : ℝ)) (hc : 0 < c) (N : ℕ) :
    P.real {ω | ∃ k ≤ N, c ≤ kellyWealth W₀ F Z k ω} ≤
      W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N / c := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Z' : ℕ → Ω → ℝ := fun i ↦ (hZ i).aemeasurable.mk (Z i)
  have hZ'm : ∀ i, Measurable (Z' i) := fun i ↦ (hZ i).aemeasurable.measurable_mk
  have hae : ∀ i, Z i =ᵐ[P] Z' i := fun i ↦ (hZ i).aemeasurable.ae_eq_mk
  have hindep' : iIndepFun Z' P := hindep.congr hae
  have hZ' : ∀ i, HasLaw (Z' i) Ber((1 : ℝ), (-1 : ℝ), p) P :=
    fun i ↦ (hasLaw_congr (hae i)).mp (hZ i)
  have hset_ae : {ω | ∃ k ≤ N, c ≤ kellyWealth W₀ F Z k ω} =ᵐ[P]
      {ω | ∃ k ≤ N, c ≤ kellyWealth W₀ F Z' k ω} := by
    filter_upwards [ae_all_iff.mpr hae] with ω hω
    have hW_eq : ∀ k, kellyWealth W₀ F Z k ω = kellyWealth W₀ F Z' k ω := fun k ↦ by
      simp only [kellyWealth_eq_mul_prod, hω]
    simp [hW_eq]
  have habs : |F| ≤ 1 := abs_le.mpr ⟨by linarith [hF.1], hF.2⟩
  rw [measureReal_congr hset_ae, ← integral_kellyWealth hindep' hZ' W₀ F N]
  exact measureReal_exists_le_ge_le_div
    (submartingale_kellyWealth hZ'm hindep' hZ' hW₀ hF hp)
    (ae_kellyWealth_nonneg hZ' hW₀ habs) hc N

/-- Finite-supremum (`Finset.sup'`) version of `measureReal_sup_kellyWealth_ge_le`. -/
theorem measureReal_sup'_kellyWealth_ge_le {W₀ F c : ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : F ∈ Set.Icc 0 1) (hp : 1 / 2 ≤ (p : ℝ)) (hc : 0 < c) (N : ℕ) :
    P.real {ω | c ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one
        fun k ↦ kellyWealth W₀ F Z k ω} ≤
      W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N / c := by
  have hset : {ω | c ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one
        fun k ↦ kellyWealth W₀ F Z k ω} =
      {ω | ∃ k ≤ N, c ≤ kellyWealth W₀ F Z k ω} := by
    ext ω
    simp [Finset.le_sup'_iff]
  rw [hset]
  exact measureReal_sup_kellyWealth_ge_le hindep hZ hW₀ hF hp hc N

/-- For `0 < c`, the Doob upper bound `W₀ * (1 + F * (2 * p - 1)) ^ N / c` is non-trivial (`≤ 1`)
if and only if `W₀ * (1 + F * (2 * p - 1)) ^ N ≤ c`. -/
theorem expectedKellyWealth_div_le_one_iff {W₀ F p c : ℝ} (hc : 0 < c) (N : ℕ) :
    W₀ * (1 + F * (2 * p - 1)) ^ N / c ≤ 1 ↔ W₀ * (1 + F * (2 * p - 1)) ^ N ≤ c :=
  div_le_one hc

/-- For `0 < c`, the factored ratio `factoredExpectedWealth W₀ F p N / c` satisfies `≤ 1` if and
only if `factoredExpectedWealth W₀ F p N ≤ c`. -/
theorem factoredExpectedWealth_div_le_one_iff {W₀ F p c : ℝ} (hc : 0 < c) (N : ℕ) :
    factoredExpectedWealth W₀ F p N / c ≤ 1 ↔ factoredExpectedWealth W₀ F p N ≤ c :=
  div_le_one hc

/-- At the Kelly fraction `F = kellyFraction p` with `1 / 2 ≤ p`, `0 ≤ W₀`, and `0 < c`,
`P.real {ω | ∃ k ≤ N, c ≤ W(k)} ≤ W₀ * (4 * p ^ 2 - 4 * p + 2) ^ N / c`. -/
theorem measureReal_sup_kellyWealth_kellyFraction_ge_le {W₀ c : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hp : 1 / 2 ≤ (p : ℝ)) (hc : 0 < c) (N : ℕ) :
    P.real {ω | ∃ k ≤ N, c ≤ kellyWealth W₀ (kellyFraction p) Z k ω} ≤
      W₀ * (4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 2) ^ N / c := by
  have hk_mem : kellyFraction (p : ℝ) ∈ Set.Icc 0 1 := by
    rw [kellyFraction_eq_two_mul_sub_one]
    exact ⟨by linarith, by linarith [p.2.2]⟩
  refine (measureReal_sup_kellyWealth_ge_le hindep hZ hW₀ hk_mem hp hc N).trans_eq ?_
  rw [← integral_kellyWealth hindep hZ W₀ (kellyFraction p) N,
    integral_kellyWealth_kellyFraction_eq_poly hindep hZ W₀ N]

/-- Finite-supremum (`Finset.sup'`) version of `measureReal_sup_kellyWealth_kellyFraction_ge_le`. -/
theorem measureReal_sup'_kellyWealth_kellyFraction_ge_le {W₀ c : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hp : 1 / 2 ≤ (p : ℝ)) (hc : 0 < c) (N : ℕ) :
    P.real {ω | c ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one
        fun k ↦ kellyWealth W₀ (kellyFraction p) Z k ω} ≤
      W₀ * (4 * (p : ℝ) ^ 2 - 4 * (p : ℝ) + 2) ^ N / c := by
  have hset : {ω | c ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one
        fun k ↦ kellyWealth W₀ (kellyFraction p) Z k ω} =
      {ω | ∃ k ≤ N, c ≤ kellyWealth W₀ (kellyFraction p) Z k ω} := by
    ext ω
    simp [Finset.le_sup'_iff]
  rw [hset]
  exact measureReal_sup_kellyWealth_kellyFraction_ge_le hindep hZ hW₀ hp hc N

/-- Single-step counterexample at `W₀ = 1`, `p = 4 / 5`,
`F = 9 / 10 ∈ (0, criticalFraction (4 / 5))`, and `c = 19 / 10` showing that
`factoredExpectedWealth` violates Doob's maximal upper bound. -/
theorem errata_lem_4_7_factored_bound_false :
    (9 / 10 : ℝ) ∈ Set.Ioo 0 (criticalFraction (4 / 5)) ∧
      factoredExpectedWealth 1 (9 / 10) (4 / 5) 1 / (19 / 10) <
        (bernoulliGameMeasure ⟨4 / 5, by norm_num⟩).real
          {ω | ∃ k ≤ 1, 19 / 10 ≤ kellyWealth 1 (9 / 10) bernoulliOutcome k ω} := by
  have hU_pos : 0 < kellyUtility (9 / 10) (4 / 5) := by
    rw [kellyUtility_def]
    have hlog : (4 / 5 : ℝ) * Real.log (1 + 9 / 10) +
        (1 - 4 / 5) * Real.log (1 - 9 / 10) =
        (1 / 5 : ℝ) * Real.log ((19 / 10 : ℝ) ^ 4 * (1 / 10)) := by
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow]
      norm_num
      ring
    rw [hlog]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hmem : (9 / 10 : ℝ) ∈ Set.Ioo 0 (criticalFraction (4 / 5)) :=
    (kellyUtility_pos_iff (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩).mp hU_pos
  refine ⟨hmem, ?_⟩
  let p₀ : unitInterval := ⟨4 / 5, by norm_num⟩
  have hsub : {ω : ℕ → ℝ | bernoulliOutcome 0 ω = 1} ⊆
      {ω | ∃ k ≤ 1, 19 / 10 ≤ kellyWealth 1 (9 / 10) bernoulliOutcome k ω} := by
    intro ω hω
    refine ⟨1, le_rfl, ?_⟩
    rw [kellyWealth_succ_mul, kellyWealth_zero, hω]
    norm_num
  have hprob : (4 / 5 : ℝ) ≤ (bernoulliGameMeasure p₀).real
      {ω | ∃ k ≤ 1, 19 / 10 ≤ kellyWealth 1 (9 / 10) bernoulliOutcome k ω} := by
    have h1 := measureReal_eq_one_of_hasLaw_bernoulli_pm_one (hasLaw_bernoulliOutcome p₀ 0)
    exact (show (4 / 5 : ℝ) = (bernoulliGameMeasure p₀).real {ω | bernoulliOutcome 0 ω = 1} by
      simpa [p₀] using h1.symm).trans_le (measureReal_mono hsub)
  have hbound : factoredExpectedWealth 1 (9 / 10) (4 / 5) 1 / (19 / 10) < 4 / 5 := by
    rw [factoredExpectedWealth_def]; norm_num
  exact hbound.trans_le hprob

/-- Single-step counterexample at `W₀ = 1`, `p = 9 / 10`, `F = kellyFraction (9 / 10)`, and
`c = 9 / 5` showing that the quartic factored bound at the Kelly fraction underestimates the
maximal exceedance probability. -/
theorem errata_cor_4_8_factored_bound_false :
    1 * (4 * (9 / 10 : ℝ) ^ 4 - 8 * (9 / 10) ^ 3 + 9 * (9 / 10) ^ 2 - 5 * (9 / 10) + 2) ^ 1 /
        (9 / 5) <
      (bernoulliGameMeasure ⟨9 / 10, by norm_num⟩).real
        {ω | ∃ k ≤ 1, 9 / 5 ≤ kellyWealth 1 (kellyFraction (9 / 10)) bernoulliOutcome k ω} := by
  let p₀ : unitInterval := ⟨9 / 10, by norm_num⟩
  have hsub : {ω : ℕ → ℝ | bernoulliOutcome 0 ω = 1} ⊆
      {ω | ∃ k ≤ 1, 9 / 5 ≤ kellyWealth 1 (kellyFraction (9 / 10)) bernoulliOutcome k ω} := by
    intro ω hω
    refine ⟨1, le_rfl, ?_⟩
    rw [kellyWealth_succ_mul, kellyWealth_zero, kellyFraction_eq_two_mul_sub_one, hω]
    norm_num
  have hprob : (9 / 10 : ℝ) ≤ (bernoulliGameMeasure p₀).real
      {ω | ∃ k ≤ 1, 9 / 5 ≤ kellyWealth 1 (kellyFraction (9 / 10)) bernoulliOutcome k ω} := by
    have h1 := measureReal_eq_one_of_hasLaw_bernoulli_pm_one (hasLaw_bernoulliOutcome p₀ 0)
    exact (show (9 / 10 : ℝ) = (bernoulliGameMeasure p₀).real {ω | bernoulliOutcome 0 ω = 1} by
      simpa [p₀] using h1.symm).trans_le (measureReal_mono hsub)
  exact (by norm_num :
    1 * (4 * (9 / 10 : ℝ) ^ 4 - 8 * (9 / 10) ^ 3 + 9 * (9 / 10) ^ 2 - 5 * (9 / 10) + 2) ^ 1 /
      (9 / 5) < 9 / 10).trans_le hprob

/-- As the threshold `c → ∞`, the finite-horizon maximal tail probability
`P.real {ω | ∃ k ≤ N, c ≤ kellyWealth W₀ F Z k ω}` converges to `0` by squeezing Doob's maximal
bound. -/
theorem tendsto_measureReal_sup_kellyWealth_atTop {W₀ F : ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : F ∈ Set.Icc 0 1) (hp : 1 / 2 ≤ (p : ℝ)) (N : ℕ) :
    Tendsto (fun c : ℝ ↦ P.real {ω | ∃ k ≤ N, c ≤ kellyWealth W₀ F Z k ω}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ ↦ 0) (h := fun c ↦ W₀ * (1 + F * (2 * (p : ℝ) - 1)) ^ N / c)
    tendsto_const_nhds (tendsto_const_nhds.div_atTop tendsto_id)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  exact measureReal_sup_kellyWealth_ge_le hindep hZ hW₀ hF hp hc N

/-- Over any finite horizon `N`, the probability that the running maximum of `kellyWealth` in
`EReal` equals `⊤` vanishes. -/
theorem measure_sup_kellyWealth_eq_top (P : Measure Ω) (W₀ F : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) :
    P {ω | ((Finset.range (N + 1)).sup' nonempty_range_add_one
        fun k ↦ (kellyWealth W₀ F Z k ω : EReal)) = ⊤} = 0 := by
  have hempty : {ω | ((Finset.range (N + 1)).sup' nonempty_range_add_one
        fun k ↦ (kellyWealth W₀ F Z k ω : EReal)) = ⊤} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' nonempty_range_add_one
      (fun k ↦ (kellyWealth W₀ F Z k ω : EReal))
    rw [hk]
    exact EReal.coe_ne_top _
  simp [hempty]

end KellyMaximal

end MaximalInequality

/-! ### Doob submartingale decomposition and discounted martingale -/

section DoobDecomposition

section GeneralDecomposition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℕ mΩ} {S : ℕ → Ω → ℝ}

/-- For a strongly adapted integrable process `S`, the expectation of `martingalePart S ℱ P N`
equals the expectation at step `0`. -/
theorem integral_martingalePart_eq_zero_step (hS : StronglyAdapted ℱ S)
    (hint : ∀ n, Integrable (S n) P) (N : ℕ) :
    P[martingalePart S ℱ P N] = P[martingalePart S ℱ P 0] := by
  have hmart := martingale_martingalePart hS hint
  simpa only [Measure.restrict_univ] using
    (hmart.setIntegral_eq (Nat.zero_le N) MeasurableSet.univ).symm

/-- For a strongly adapted integrable process `S`, `P[martingalePart S ℱ P N] = P[S 0]`. -/
theorem integral_martingalePart_eq_initial (hS : StronglyAdapted ℱ S)
    (hint : ∀ n, Integrable (S n) P) (N : ℕ) :
    P[martingalePart S ℱ P N] = P[S 0] := by
  rw [integral_martingalePart_eq_zero_step hS hint N, martingalePart_zero]

omit [IsFiniteMeasure P] in
/-- Integrability of `predictablePart S ℱ P N` when each `S n` is integrable. -/
theorem integrable_predictablePart (hint : ∀ n, Integrable (S n) P) (N : ℕ) :
    Integrable (predictablePart S ℱ P N) P := by
  have heq : predictablePart S ℱ P N = S N - martingalePart S ℱ P N := by
    funext ω
    have h := congr_fun (congr_fun (martingalePart_add_predictablePart ℱ P S) N) ω
    simp only [Pi.add_apply, Pi.sub_apply] at h ⊢
    linarith
  rw [heq]
  exact (hint N).sub (integrable_martingalePart hint N)

omit [IsFiniteMeasure P] in
/-- Expectation identity `P[S N] = P[martingalePart S ℱ P N] + P[predictablePart S ℱ P N]` of the
Doob decomposition. -/
theorem integral_eq_integral_martingalePart_add_predictablePart (hint : ∀ n, Integrable (S n) P)
    (N : ℕ) :
    P[S N] = P[martingalePart S ℱ P N] + P[predictablePart S ℱ P N] := by
  have hS_eq : S N = martingalePart S ℱ P N + predictablePart S ℱ P N :=
    (congr_fun (martingalePart_add_predictablePart ℱ P S) N).symm
  nth_rw 1 [hS_eq]
  exact integral_add (integrable_martingalePart hint N) (integrable_predictablePart hint N)

omit [IsFiniteMeasure P] in
/-- Expected predictable drift `P[predictablePart S ℱ P N] = P[S N] - P[martingalePart S ℱ P N]`. -/
theorem integral_predictablePart_eq_sub (hint : ∀ n, Integrable (S n) P) (N : ℕ) :
    P[predictablePart S ℱ P N] = P[S N] - P[martingalePart S ℱ P N] := by
  linarith [integral_eq_integral_martingalePart_add_predictablePart (ℱ := ℱ) hint N]

/-- Expected predictable drift equals `P[S N] - P[S 0]` for a strongly adapted integrable
process. -/
theorem integral_predictablePart_eq_sub_initial (hS : StronglyAdapted ℱ S)
    (hint : ∀ n, Integrable (S n) P) (N : ℕ) :
    P[predictablePart S ℱ P N] = P[S N] - P[S 0] := by
  rw [integral_predictablePart_eq_sub hint N, integral_martingalePart_eq_initial hS hint N]

end GeneralDecomposition

section KellyDoob

/-- Multiplicatively discounted wealth process
`kellyWealth W₀ F Z N ω * (1 + F * (2 * p - 1)) ^ (-N)`. -/
noncomputable def discountedKellyWealth {Ω : Type*} (W₀ F p : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ)
    (ω : Ω) : ℝ :=
  kellyWealth W₀ F Z N ω * (1 + F * (2 * p - 1)) ^ (-(N : ℤ))

/-- Unfolding identity for `discountedKellyWealth`. -/
theorem discountedKellyWealth_def {Ω : Type*} (W₀ F p : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    discountedKellyWealth W₀ F p Z N ω =
      kellyWealth W₀ F Z N ω * (1 + F * (2 * p - 1)) ^ (-(N : ℤ)) := by
  rw [discountedKellyWealth]

/-- At `N = 0`, `discountedKellyWealth` equals the initial wealth `W₀`. -/
@[simp, grind =]
theorem discountedKellyWealth_zero {Ω : Type*} (W₀ F p : ℝ) (Z : ℕ → Ω → ℝ) (ω : Ω) :
    discountedKellyWealth W₀ F p Z 0 ω = W₀ := by
  simp [discountedKellyWealth_def]

/-- Quotient representation `kellyWealth W₀ F Z N ω / (1 + F * (2 * p - 1)) ^ N` of
`discountedKellyWealth`. -/
theorem discountedKellyWealth_eq_div {Ω : Type*} (W₀ F p : ℝ) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    discountedKellyWealth W₀ F p Z N ω =
      kellyWealth W₀ F Z N ω / (1 + F * (2 * p - 1)) ^ N := by
  rw [discountedKellyWealth_def, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Deterministic cumulative expected wealth drift `W₀ * (1 + F * (2 * p - 1)) ^ N - W₀`. -/
def deterministicKellyDrift (W₀ F p : ℝ) (N : ℕ) : ℝ :=
  W₀ * (1 + F * (2 * p - 1)) ^ N - W₀

/-- Unfolding identity for `deterministicKellyDrift`. -/
theorem deterministicKellyDrift_def (W₀ F p : ℝ) (N : ℕ) :
    deterministicKellyDrift W₀ F p N = W₀ * (1 + F * (2 * p - 1)) ^ N - W₀ := by
  rw [deterministicKellyDrift]

/-- At `N = 0`, `deterministicKellyDrift` vanishes. -/
@[simp, grind =]
theorem deterministicKellyDrift_zero (W₀ F p : ℝ) :
    deterministicKellyDrift W₀ F p 0 = 0 := by
  simp [deterministicKellyDrift_def]

/-- Pathwise multiplicative factorization
`kellyWealth W₀ F Z N ω = discountedKellyWealth W₀ F p Z N ω * (1 + F * (2 * p - 1)) ^ N` when
`1 + F * (2 * p - 1) ≠ 0`. -/
theorem kellyWealth_eq_discountedKellyWealth_mul {Ω : Type*} {W₀ F p : ℝ}
    (hdrift : 1 + F * (2 * p - 1) ≠ 0) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    kellyWealth W₀ F Z N ω =
      discountedKellyWealth W₀ F p Z N ω * (1 + F * (2 * p - 1)) ^ N := by
  rw [discountedKellyWealth_eq_div, div_mul_cancel₀ _ (pow_ne_zero N hdrift)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- Strong adaptedness of `discountedKellyWealth` with respect to `kellyFiltration Z hZm`. -/
theorem stronglyAdapted_discountedKellyWealth (W₀ F q : ℝ) (hZm : ∀ i, Measurable (Z i)) :
    StronglyAdapted (kellyFiltration Z hZm) (discountedKellyWealth W₀ F q Z) := by
  intro n
  rw [funext (discountedKellyWealth_def W₀ F q Z n)]
  exact (stronglyAdapted_kellyWealth W₀ F hZm n).mul_const _

/-- Integrability of `discountedKellyWealth` under `{1, -1}` Bernoulli marginals. -/
theorem integrable_discountedKellyWealth
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F q : ℝ) (N : ℕ) :
    Integrable (discountedKellyWealth W₀ F q Z N) P := by
  rw [funext (discountedKellyWealth_def W₀ F q Z N)]
  exact (integrable_kellyWealth hZ W₀ F N).mul_const _

/-- One-step martingale conditional expectation identity for `discountedKellyWealth` whenever
`1 + F * (2 * p - 1) ≠ 0`. -/
theorem condExp_discountedKellyWealth_succ {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hdrift : 1 + F * (2 * (p : ℝ) - 1) ≠ 0) (N : ℕ) :
    P[discountedKellyWealth W₀ F p Z (N + 1) | kellyFiltration Z hZm N] =ᵐ[P]
      discountedKellyWealth W₀ F p Z N := by
  have hdef : discountedKellyWealth W₀ F p Z (N + 1) =
      ((1 + F * (2 * (p : ℝ) - 1)) ^ (N + 1))⁻¹ • kellyWealth W₀ F Z (N + 1) := by
    funext ω
    rw [discountedKellyWealth_eq_div, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hdef]
  filter_upwards [condExp_smul (((1 + F * (2 * (p : ℝ) - 1)) ^ (N + 1))⁻¹)
      (kellyWealth W₀ F Z (N + 1)) (kellyFiltration Z hZm N),
    condExp_kellyWealth_succ hZm hindep hZ W₀ F N] with ω hsmul hce
  simp only [Pi.smul_apply, smul_eq_mul] at hsmul
  rw [hsmul, hce, discountedKellyWealth_eq_div]
  field_simp [hdrift]
  ring

/-- Whenever `1 + F * (2 * p - 1) ≠ 0`, `discountedKellyWealth W₀ F p Z` is a martingale with
respect to `kellyFiltration Z hZm`. -/
theorem martingale_discountedKellyWealth {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hdrift : 1 + F * (2 * (p : ℝ) - 1) ≠ 0) :
    Martingale (discountedKellyWealth W₀ F p Z) (kellyFiltration Z hZm) P := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact martingale_nat (stronglyAdapted_discountedKellyWealth W₀ F p hZm)
    (integrable_discountedKellyWealth hZ W₀ F p)
    (fun N ↦ (condExp_discountedKellyWealth_succ hZm hindep hZ hdrift N).symm)

/-- For every interior betting fraction `|F| < 1`, `discountedKellyWealth W₀ F p Z` is a
martingale. -/
theorem martingale_discountedKellyWealth_of_abs_lt_one {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hF : |F| < 1) :
    Martingale (discountedKellyWealth W₀ F p Z) (kellyFiltration Z hZm) P := by
  obtain ⟨hF1, hF2⟩ := abs_lt.mp hF
  have hpos : 0 < 1 + F * (2 * (p : ℝ) - 1) := by
    have hid : 1 + F * (2 * (p : ℝ) - 1) =
        (p : ℝ) * (1 + F) + (1 - (p : ℝ)) * (1 - F) := by ring
    rw [hid]
    rcases eq_or_lt_of_le p.2.1 with hp0 | hp_pos
    · rw [← hp0]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hp_pos (by linarith))
        (mul_nonneg (sub_nonneg.mpr p.2.2) (by linarith))
  exact martingale_discountedKellyWealth hZm hindep hZ hpos.ne'

/-- When `0 ≤ F` and `1 / 2 ≤ p`, `discountedKellyWealth W₀ F p Z` is a martingale. -/
theorem martingale_discountedKellyWealth_of_nonneg {W₀ F : ℝ} (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hF : 0 ≤ F) (hp : 1 / 2 ≤ (p : ℝ)) :
    Martingale (discountedKellyWealth W₀ F p Z) (kellyFiltration Z hZm) P := by
  have hpos : 0 < 1 + F * (2 * (p : ℝ) - 1) := by
    linarith [mul_nonneg hF (show 0 ≤ 2 * (p : ℝ) - 1 by linarith)]
  exact martingale_discountedKellyWealth hZm hindep hZ hpos.ne'

/-- Constant expectation `P[discountedKellyWealth W₀ F p Z N] = W₀` when
`1 + F * (2 * p - 1) ≠ 0`. -/
theorem integral_discountedKellyWealth {W₀ F : ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hdrift : 1 + F * (2 * (p : ℝ) - 1) ≠ 0) (N : ℕ) :
    P[discountedKellyWealth W₀ F p Z N] = W₀ := by
  rw [funext (discountedKellyWealth_eq_div W₀ F p Z N), integral_div,
    integral_kellyWealth hindep hZ W₀ F N, mul_div_cancel_right₀ _ (pow_ne_zero N hdrift)]

/-- Expectation-level decomposition
`P[kellyWealth W₀ F Z N] = P[discountedKellyWealth W₀ F p Z N] + deterministicKellyDrift W₀ F p N`
when `1 + F * (2 * p - 1) ≠ 0`. -/
theorem integral_kellyWealth_eq_discounted_add_drift {W₀ F : ℝ} (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hdrift : 1 + F * (2 * (p : ℝ) - 1) ≠ 0) (N : ℕ) :
    P[kellyWealth W₀ F Z N] =
      P[discountedKellyWealth W₀ F p Z N] + deterministicKellyDrift W₀ F p N := by
  rw [integral_kellyWealth hindep hZ W₀ F N, integral_discountedKellyWealth hindep hZ hdrift N,
    deterministicKellyDrift_def]
  ring

/-- Exact pathwise predictable part of `kellyWealth` in the additive Doob decomposition:
`predictablePart (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P N =ᵐ[P]
  fun ω ↦ F * (2 * p - 1) * ∑ k ∈ range N, kellyWealth W₀ F Z k ω`. -/
theorem ae_predictablePart_kellyWealth (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    predictablePart (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P N =ᵐ[P]
      fun ω ↦ F * (2 * (p : ℝ) - 1) * ∑ k ∈ Finset.range N, kellyWealth W₀ F Z k ω := by
  have hsum : predictablePart (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P N =ᵐ[P]
      ∑ k ∈ Finset.range N, fun ω ↦ F * (2 * (p : ℝ) - 1) * kellyWealth W₀ F Z k ω :=
    eventuallyEq_sum fun k _ ↦ condExp_kellyWealth_sub_eq hZm hindep hZ W₀ F k
  refine hsum.trans (Eventually.of_forall fun ω ↦ ?_)
  simp [Finset.mul_sum]

/-- Exact pathwise martingale part of `kellyWealth` in the additive Doob decomposition:
`martingalePart (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P N =ᵐ[P]
  fun ω ↦ W₀ + F * ∑ k ∈ range N, kellyWealth W₀ F Z k ω * (Z k ω - (2 * p - 1))`. -/
theorem ae_martingalePart_kellyWealth (hZm : ∀ i, Measurable (Z i)) (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (W₀ F : ℝ) (N : ℕ) :
    martingalePart (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P N =ᵐ[P]
      fun ω ↦ W₀ +
        F * ∑ k ∈ Finset.range N, kellyWealth W₀ F Z k ω * (Z k ω - (2 * (p : ℝ) - 1)) := by
  filter_upwards [ae_predictablePart_kellyWealth hZm hindep hZ W₀ F N] with ω hpred
  have hadd := congr_fun (congr_fun (martingalePart_add_predictablePart
    (kellyFiltration Z hZm) P (kellyWealth W₀ F Z)) N) ω
  simp only [Pi.add_apply] at hadd
  have hW := kellyWealth_eq_add_sum W₀ F Z N ω
  simp only [kellyBet_def] at hW
  have hdiff : (∑ k ∈ Finset.range N, Z k ω * (F * kellyWealth W₀ F Z k ω)) -
      F * (2 * (p : ℝ) - 1) * ∑ k ∈ Finset.range N, kellyWealth W₀ F Z k ω =
      F * ∑ k ∈ Finset.range N, kellyWealth W₀ F Z k ω * (Z k ω - (2 * (p : ℝ) - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- The expectation of the additive Doob predictable part of `kellyWealth` equals
`deterministicKellyDrift W₀ F p N`. -/
theorem integral_predictablePart_kellyWealth (hZm : ∀ i, Measurable (Z i))
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (W₀ F : ℝ) (N : ℕ) :
    P[predictablePart (kellyWealth W₀ F Z) (kellyFiltration Z hZm) P N] =
      deterministicKellyDrift W₀ F p N := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rw [integral_predictablePart_eq_sub_initial (stronglyAdapted_kellyWealth W₀ F hZm)
      (integrable_kellyWealth hZ W₀ F) N,
    integral_kellyWealth hindep hZ W₀ F N,
    integral_kellyWealth hindep hZ W₀ F 0, pow_zero, mul_one, deterministicKellyDrift_def]

/-- On the canonical binary game with `0 < W₀`, `1 / 2 < p < 1`, and `0 < F`, the pathwise additive
equality `W(1) = discountedKellyWealth(1) + deterministicKellyDrift(1)` fails with positive
probability. -/
theorem errata_prop_4_11_not_ae_eq_discounted_add_drift {W₀ F : ℝ} {p : unitInterval}
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hF : 0 < F) :
    ¬ (kellyWealth W₀ F bernoulliOutcome 1 =ᵐ[bernoulliGameMeasure p]
        fun ω ↦ discountedKellyWealth W₀ F p bernoulliOutcome 1 ω +
          deterministicKellyDrift W₀ F p 1) := by
  intro hae
  set d := 1 + F * (2 * (p : ℝ) - 1)
  have hd_gt : 1 < d := by dsimp [d]; linarith [mul_pos hF (show 0 < 2 * (p : ℝ) - 1 by linarith)]
  have hd_ne : d ≠ 0 := by linarith
  have hsub : {ω : ℕ → ℝ | bernoulliOutcome 0 ω = 1} ⊆
      {ω | kellyWealth W₀ F bernoulliOutcome 1 ω ≠
        discountedKellyWealth W₀ F p bernoulliOutcome 1 ω +
          deterministicKellyDrift W₀ F p 1} := by
    intro ω hω heq
    rw [kellyWealth_succ_mul, kellyWealth_zero, discountedKellyWealth_eq_div,
      kellyWealth_succ_mul, kellyWealth_zero, deterministicKellyDrift_def, pow_one, hω,
      mul_one] at heq
    change W₀ * (1 + F) = W₀ * (1 + F) / d + (W₀ * d - W₀) at heq
    have hmul : W₀ * (1 + F) * d = W₀ * (1 + F) + (W₀ * d - W₀) * d := by
      field_simp [hd_ne] at heq
      linear_combination W₀ * heq
    have hfac : W₀ * (d - 1) * (1 + F - d) = 0 := by linarith
    have h1F : 1 + F = d := by
      rcases mul_eq_zero.mp hfac with h0 | h0
      · exfalso; exact (mul_pos hW₀ (by linarith)).ne' h0
      · linarith
    have hp_eq : (p : ℝ) = 1 := by
      dsimp [d] at h1F
      have : F * (2 * (p : ℝ) - 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with hF0 | hp'
      · exfalso; exact hF.ne' hF0
      · linarith
    exact hp1.ne hp_eq
  have hnull : (bernoulliGameMeasure p) {ω | bernoulliOutcome 0 ω = 1} = 0 :=
    measure_mono_null hsub hae
  have hreal := measureReal_eq_one_of_hasLaw_bernoulli_pm_one (hasLaw_bernoulliOutcome p 0)
  rw [measureReal_def, hnull, ENNReal.toReal_zero] at hreal
  linarith

/-- Concrete single-trial witness at `W₀ = 1`, `p = 3 / 5`, and `F = 1 / 5` refuting pathwise
equality between `kellyWealth` and `discountedKellyWealth + deterministicKellyDrift`. -/
theorem errata_prop_4_11_three_fifths :
    ¬ (kellyWealth 1 (1 / 5) bernoulliOutcome 1 =ᵐ[bernoulliGameMeasure ⟨3 / 5, by norm_num⟩]
        fun ω ↦ discountedKellyWealth 1 (1 / 5) (3 / 5) bernoulliOutcome 1 ω +
          deterministicKellyDrift 1 (1 / 5) (3 / 5) 1) :=
  errata_prop_4_11_not_ae_eq_discounted_add_drift (p := ⟨3 / 5, by norm_num⟩)
    zero_lt_one (by norm_num) (by norm_num) (by norm_num)

/-- At `N = 2` on the canonical binary game with `0 < W₀`, `1 / 2 < p < 1`, and `0 < F`, the
additive Doob predictable part of `kellyWealth` is not almost-surely equal to any constant. -/
theorem errata_prop_4_11_predictablePart_not_ae_const {W₀ F : ℝ} {p : unitInterval}
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hF : 0 < F) (c : ℝ) :
    ¬ (predictablePart (kellyWealth W₀ F bernoulliOutcome)
          (kellyFiltration bernoulliOutcome measurable_bernoulliOutcome)
          (bernoulliGameMeasure p) 2 =ᵐ[bernoulliGameMeasure p] fun _ ↦ c) := by
  intro hc
  have hae := (ae_predictablePart_kellyWealth measurable_bernoulliOutcome
    (iIndepFun_bernoulliOutcome p) (hasLaw_bernoulliOutcome p) W₀ F 2).symm.trans hc
  set g : ℝ → ℝ := fun x ↦ F * (2 * (p : ℝ) - 1) * (W₀ + W₀ * (1 + F * x))
  have hae_g : (fun ω ↦ g (bernoulliOutcome 0 ω)) =ᵐ[bernoulliGameMeasure p] fun _ ↦ c := by
    refine hae.mono fun ω hω ↦ ?_
    simpa [g, Finset.sum_range_succ, kellyWealth_succ_mul] using hω
  have hne : g 1 ≠ g (-1) := by
    intro heq
    have hdiff : g 1 - g (-1) = 2 * W₀ * F ^ 2 * (2 * (p : ℝ) - 1) := by dsimp [g]; ring
    have hpos : 0 < 2 * W₀ * F ^ 2 * (2 * (p : ℝ) - 1) :=
      mul_pos (mul_pos (mul_pos two_pos hW₀) (sq_pos_of_pos hF)) (by linarith)
    linarith
  have hcases : c ≠ g 1 ∨ c ≠ g (-1) := by
    by_cases h : c = g 1
    · exact Or.inr (h ▸ hne)
    · exact Or.inl h
  rcases hcases with hc1 | hc_neg1
  · have hsub : {ω : ℕ → ℝ | bernoulliOutcome 0 ω = 1} ⊆
        {ω | g (bernoulliOutcome 0 ω) ≠ c} := fun ω hω hgc ↦ hc1 (hgc.symm.trans (by rw [hω]))
    have hnull : (bernoulliGameMeasure p) {ω | bernoulliOutcome 0 ω = 1} = 0 :=
      measure_mono_null hsub hae_g
    have hreal := measureReal_eq_one_of_hasLaw_bernoulli_pm_one (hasLaw_bernoulliOutcome p 0)
    rw [measureReal_def, hnull, ENNReal.toReal_zero] at hreal
    linarith
  · have hsub : {ω : ℕ → ℝ | bernoulliOutcome 0 ω = -1} ⊆
        {ω | g (bernoulliOutcome 0 ω) ≠ c} := fun ω hω hgc ↦ hc_neg1 (hgc.symm.trans (by rw [hω]))
    have hnull : (bernoulliGameMeasure p) {ω | bernoulliOutcome 0 ω = -1} = 0 :=
      measure_mono_null hsub hae_g
    have hreal := measureReal_eq_neg_one_of_hasLaw_bernoulli_pm_one (hasLaw_bernoulliOutcome p 0)
    rw [measureReal_def, hnull, ENNReal.toReal_zero] at hreal
    linarith

end KellyDoob

end DoobDecomposition

end Papers.arxiv_2502_16859
