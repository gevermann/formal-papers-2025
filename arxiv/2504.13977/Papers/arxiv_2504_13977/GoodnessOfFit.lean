module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 Lucas Kania, Larry
   Wasserman, Sivaraman Balakrishnan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_13977.DualityMomentMatching
public import Papers.arxiv_2504_13977.Kravchuk
public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.MultinomialL1
public import Papers.arxiv_2504_13977.PolyApproximation
public import Papers.arxiv_2504_13977.TestingFramework
public import Papers.arxiv_2504_13977.WassersteinTransport

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Goodness-of-Fit Testing: Plug-In, Debiased Pearson, and Global Minimax Rates

Formalization of the plug-in $W_1$ test (`\label{lemma:plugin_test}`), $W_1$ separation rates of
the debiased Pearson's $\chi^2$ test (`\label{lemma:fingerprint_test}`), the combined Bonferroni
global minimax test (`\label{eq:global_minimax_test}`), the two-point probability perturbation
construction (`\label{eq:low_prob_perturbation}`), and the matching global minimax critical
separation lower bounds (`\label{lemma:global_minimax_rates}`) for Lucas Kania, Larry Wasserman,
and Sivaraman Balakrishnan, *Testing Random Effects for Binomial Data* (`arXiv:2504.13977`,
Section 3 and Appendix E).

## Main declarations

* Plug-in $W_1$ test (`\label{sec:plugin_test}`, `\label{lemma:plugin_test}`):
  `pluginStat`, `pluginTest`, `pluginTest_valid`, `plugin_test`.
* Debiased Pearson's $\chi^2$ $W_1$ rates (`\label{sec:debiased_pearson_test}`,
  `\label{lemma:fingerprint_test}`): `fingerprint_test`.
* Global minimax Bonferroni test (`\label{eq:global_minimax_test}`):
  `globalMinimaxTest`, `globalMinimaxTest_valid`,
  `testRisk_globalMinimaxTest_le_debiasedPearsonTest`, `testRisk_globalMinimaxTest_le_pluginTest`,
  `globalMinimaxTest_rates`, `globalMinimaxTest_large_t_rate`.
* Probability perturbation & global minimax lower bounds (`\label{eq:low_prob_perturbation}`,
  `\label{lemma:global_minimax_rates}`): `twoPointHalf`, `w1Dist_twoPointHalf`,
  `marginalMeasure_twoPointHalf`, `chiSqDiv_marginalMeasure_twoPointHalf`,
  `globalCriticalSeparation_large_t_lb`, `globalCriticalSeparation_small_t_lb`,
  `globalCriticalSeparation_medium_t_lb`, `global_minimax_rates`.

## Source correspondence

* Section 3.1 (`\label{sec:plugin_test}`), eqs. `(295)`, `(304)`–`(309)` and Appendix E.1.2
  (`\label{sec:plugin_test_proof}`, eqs. `(1152)`–`(1205)`): `pluginTest`, `plugin_test`.
* Section 3.2 (`\label{sec:debiased_pearson_test}`), eqs. `(352)`–`(357)` and Appendix E.1.1
  (`\label{sec:fingerprint_test_proof}`, eqs. `(1103)`–`(1148)`): `fingerprint_test`.
* Section 3.3 (`\label{sec:lower_bounds_gof}`), eq. `(363)`: `globalMinimaxTest`,
  `globalMinimaxTest_rates`.
* Section 3.3–3.4 (`\label{sec:lower_bounds_gof}`, `\label{sec:general_testing_simulations}`),
  eqs. `(385)`–`(392)`, `(405)` and Appendix E.2 (`\label{sec:global_minimax_lowerbounds}`,
  eqs. `(1226)`–`(1292)`): `twoPointHalf`, `global_minimax_rates`.

## Formalization notes

* Line 295 (`\label{eq:w1_plugin_test}`): writes `≥ q_α` rather than strict `> q_α`, which is
  required for Type I error control under discrete laws (`pluginTest` uses strict `>`).
* Lines 1159–1161 (`\label{lemma:plugin_test}` proof): invokes `√(Var[T]) ≤ √(E[T^2]) ≤
  √((E[T])^2) = E[T]` (reverse of Jensen's inequality); `plugin_test` is proved directly from
  `abs_integral_w1Dist_empiricalBinomial_sub_le` and `sqrt_variance_w1Dist_empiricalBinomial_le`.
* Lines 1257–1258 (`\label{lemma:global_minimax_rates}` medium-$t$ proof): claims
  `\binom{t}{m} ≤ \binom{t}{L+1}` for `m ≥ L+1` (false when `L + 1 < t / 2`); our proof uses
  `t.choose m ≤ t^m / ((L+1)! * (L+1)^(m - L - 1))` and `(L+1)^(L+1) / (L+1)! ≤ exp (L+1)`.
* Lines 1284–1290 (`\label{lemma:global_minimax_rates}` large-$t$ proof): writes
  `χ²(P_{π₀}^n, P_{π₁}^n)` while evaluating `χ²(P_{π₁}, P_{π₀}) = 4ε^2` and omits the `1/2`
  factor in `V ≤ (1/2) √χ²`; `globalCriticalSeparation_large_t_lb` uses `chiSqDiv (P_{π₁})
  (P_{π₀})` and `probTvDist_le_half_sqrt_chiSqDiv`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory InformationTheory Set Finset Filter
open scoped ENNReal NNReal unitInterval Topology BigOperators

noncomputable section

/-! ### Plug-In $W_1$ Test and Separation Rate (`lemma:plugin_test`) -/

section PluginTest

/-- Plug-in $1$-Wasserstein statistic `W_1(π̂(X), π₀)` (zero when `n = 0`). -/
def pluginStat {n : ℕ} (t : ℕ) (π₀ : MixingDist) (x : Fin n → ℕ) : ℝ :=
  if hn : n = 0 then 0 else w1Dist (@empiricalBinomialMeasure n ⟨hn⟩ t x) π₀

/-- Unfolding lemma for `pluginStat`. -/
theorem pluginStat_def {n : ℕ} (t : ℕ) (π₀ : MixingDist) (x : Fin n → ℕ) :
    pluginStat t π₀ x =
      if hn : n = 0 then 0 else w1Dist (@empiricalBinomialMeasure n ⟨hn⟩ t x) π₀ := rfl

/-- Evaluation of `pluginStat` at `n = 0`. -/
@[simp]
theorem pluginStat_zero (t : ℕ) (π₀ : MixingDist) (x : Fin 0 → ℕ) :
    pluginStat t π₀ x = 0 := by
  rw [pluginStat_def]; simp

/-- Evaluation of `pluginStat` for `[NeZero n]`. -/
@[simp]
theorem pluginStat_eq_w1Dist {n : ℕ} [NeZero n] (t : ℕ) (π₀ : MixingDist) (x : Fin n → ℕ) :
    pluginStat t π₀ x = w1Dist (empiricalBinomialMeasure t x) π₀ := by
  rw [pluginStat_def, dite_eq_right_of_eq_false (eq_false (NeZero.ne n))]

/-- Nonnegativity of `pluginStat`. -/
theorem pluginStat_nonneg {n : ℕ} (t : ℕ) (π₀ : MixingDist) (x : Fin n → ℕ) :
    0 ≤ pluginStat t π₀ x := by
  rw [pluginStat_def]; split_ifs with hn
  · exact le_rfl
  · exact w1Dist_nonneg _ _

/-- Upper bound `pluginStat t π₀ x ≤ 1`. -/
theorem pluginStat_le_one {n : ℕ} (t : ℕ) (π₀ : MixingDist) (x : Fin n → ℕ) :
    pluginStat t π₀ x ≤ 1 := by
  rw [pluginStat_def]; split_ifs with hn
  · norm_num
  · exact w1Dist_le_one _ _

/-- Measurability of `pluginStat t π₀` on the countable domain `Fin n → ℕ`. -/
theorem measurable_pluginStat (n t : ℕ) (π₀ : MixingDist) :
    Measurable (pluginStat (n := n) t π₀) :=
  measurable_of_countable _

/-- `L^q` membership of `pluginStat t π₀` under `iidMarginalMeasure n t π`. -/
theorem memLp_pluginStat (n t : ℕ) (π₀ π : MixingDist) (q : ℝ≥0∞) :
    MemLp (pluginStat (n := n) t π₀) q (iidMarginalMeasure n t π) :=
  MemLp.of_bound (measurable_pluginStat n t π₀).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (pluginStat_nonneg t π₀ x)]; exact pluginStat_le_one t π₀ x)

/-- Plug-in $W_1$ test rejecting when `pluginStat t π₀ x` strictly exceeds its `1 - α` null
quantile (`\label{eq:w1_plugin_test}`, line 295). -/
def pluginTest (n t : ℕ) (π₀ : MixingDist) (α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ decide (pluginStat t π₀ x > quantile (iidMarginalMeasure n t π₀) (pluginStat t π₀) α)

/-- Unfolding lemma for `pluginTest`. -/
theorem pluginTest_def (n t : ℕ) (π₀ : MixingDist) (α : ℝ) (x : Fin n → ℕ) :
    pluginTest n t π₀ α x =
      decide (pluginStat t π₀ x > quantile (iidMarginalMeasure n t π₀) (pluginStat t π₀) α) :=
  rfl

/-- Level-`α` Type I error validity of `pluginTest` for any `0 < α`. -/
theorem pluginTest_valid (n t : ℕ) (π₀ : MixingDist) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {π₀} α (pluginTest n t π₀ α) := by
  have hval := quantile_test_valid (n := n) (t := t) (D₀ := {π₀}) (T := pluginStat t π₀) hα
    ⟨quantile (iidMarginalMeasure n t π₀) (pluginStat t π₀) α,
      fun _ ⟨π₂, hπ₂, hq⟩ ↦ by rw [Set.mem_singleton_iff.mp hπ₂] at hq; exact hq.le⟩
  intro π₁ hπ₁
  have heq : sSup {q : ℝ | ∃ π₂ ∈ ({π₀} : Set MixingDist),
      q = quantile (iidMarginalMeasure n t π₂) (pluginStat t π₀) α} =
      quantile (iidMarginalMeasure n t π₀) (pluginStat t π₀) α := by
    rw [show {q : ℝ | ∃ π₂ ∈ ({π₀} : Set MixingDist),
      q = quantile (iidMarginalMeasure n t π₂) (pluginStat t π₀) α} =
      {quantile (iidMarginalMeasure n t π₀) (pluginStat t π₀) α} by ext; simp, csSup_singleton]
  simpa only [pluginTest_def, heq] using hval π₁ hπ₁

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma plugin_test_pointwise {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) {α β C ε : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β)
    (hCA : 2 * (2 + 1 / Real.sqrt α + 1 / Real.sqrt β) ≤ C)
    (hCK : 1 + 6 * (1 + 1 / Real.sqrt β) ^ 2 ≤ C) (π₀ π : MixingDist)
    (hε : C * (bobkovConstant π₀ / Real.sqrt n +
      Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t) +
      1 / (n : ℝ) + 1 / (t : ℝ)) ≤ ε)
    (hπ : ε ≤ w1Dist π π₀) :
    (iidMarginalMeasure n t π).real {x | pluginTest n t π₀ α x = false} ≤ β := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  let P₀ := iidMarginalMeasure n t π₀; let P₁ := iidMarginalMeasure n t π
  let T : (Fin n → ℕ) → ℝ := pluginStat t π₀
  have hT_eq : T = fun x ↦ w1Dist (empiricalBinomialMeasure t x) π₀ :=
    funext fun x ↦ pluginStat_eq_w1Dist t π₀ x
  let J₀ : ℝ := bobkovConstant π₀
  let M₀ : ℝ := ∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)
  let M₁ : ℝ := ∫ p : unitInterval, muVal (p : ℝ) ∂(π : Measure unitInterval)
  let Δ₀ : ℝ := J₀ / Real.sqrt n + Real.sqrt (M₀ / t)
  have hJ₀_nn : 0 ≤ J₀ := bobkovConstant_nonneg π₀
  have hM₀_nn : 0 ≤ M₀ := integral_nonneg fun p ↦ muVal_unit_nonneg p
  have hΔ₀_nn : 0 ≤ Δ₀ := add_nonneg (div_nonneg hJ₀_nn (Real.sqrt_nonneg n)) (Real.sqrt_nonneg _)
  let w : ℝ := w1Dist π π₀
  have hw_nn : 0 ≤ w := w1Dist_nonneg π π₀
  have hE₀_le : ∫ x, T x ∂P₀ ≤ Δ₀ := by
    rw [hT_eq]
    simpa only [w1Dist_self, sub_zero] using
      (le_abs_self _).trans (abs_integral_w1Dist_empiricalBinomial_sub_le (n := n) ht π₀ π₀)
  have hV₀_le : Real.sqrt (variance T P₀) ≤ Δ₀ := by
    rw [hT_eq]; exact sqrt_variance_w1Dist_empiricalBinomial_le (n := n) ht π₀ π₀
  have hS₀_le : Real.sqrt (variance T P₀ / α) ≤ (1 / Real.sqrt α) * Δ₀ := by
    rw [Real.sqrt_div (variance_nonneg _ _), div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_left hV₀_le (by positivity)
  have hE₁_ge : w - (bobkovConstant π / Real.sqrt n + Real.sqrt (M₁ / t)) ≤ ∫ x, T x ∂P₁ := by
    rw [hT_eq]
    linarith [(abs_le.mp (abs_integral_w1Dist_empiricalBinomial_sub_le (n := n) ht π π₀)).1]
  have hV₁_le : Real.sqrt (variance T P₁) ≤
      bobkovConstant π / Real.sqrt n + Real.sqrt (M₁ / t) := by
    rw [hT_eq]; exact sqrt_variance_w1Dist_empiricalBinomial_le (n := n) ht π π₀
  have hJ_loc : bobkovConstant π / Real.sqrt n ≤
      J₀ / Real.sqrt n + Real.sqrt 3 * Real.sqrt (w / n) := by
    have hdiv := div_le_div_of_nonneg_right
      (bobkovConstant_le_add_sqrt_three_mul_sqrt_w1 π π₀) (Real.sqrt_nonneg n)
    rwa [add_div, mul_div_assoc, ← Real.sqrt_div hw_nn] at hdiv
  have hM_loc : Real.sqrt (M₁ / t) ≤ Real.sqrt (M₀ / t) + Real.sqrt 3 * Real.sqrt (w / t) := by
    have h1 : M₁ ≤ M₀ + 3 * w := by
      linarith [(le_abs_self _).trans (abs_integral_mu_sub_le_three_mul_w1 π π₀)]
    have h2 : M₁ / t ≤ M₀ / t + 3 * (w / t) := by
      rw [← mul_div_assoc, ← add_div]; exact div_le_div_of_nonneg_right h1 ht_pos.le
    calc Real.sqrt (M₁ / t) ≤ Real.sqrt (M₀ / t + 3 * (w / t)) := Real.sqrt_le_sqrt h2
      _ ≤ Real.sqrt (M₀ / t) + Real.sqrt (3 * (w / t)) :=
          sqrt_add_le_sqrt_add_sqrt (div_nonneg hM₀_nn ht_pos.le) (by positivity)
      _ = Real.sqrt (M₀ / t) + Real.sqrt 3 * Real.sqrt (w / t) := by
          rw [Real.sqrt_mul (by norm_num)]
  let K : ℝ := 1 + 1 / Real.sqrt β
  have hΔ₁_le : bobkovConstant π / Real.sqrt n + Real.sqrt (M₁ / t) ≤
      Δ₀ + Real.sqrt 3 * Real.sqrt (w / n) + Real.sqrt 3 * Real.sqrt (w / t) := by
    dsimp only [Δ₀]; linarith
  have hS₁_le : Real.sqrt (variance T P₁ / β) ≤
      (1 / Real.sqrt β) * (Δ₀ + Real.sqrt 3 * Real.sqrt (w / n) +
        Real.sqrt 3 * Real.sqrt (w / t)) := by
    rw [Real.sqrt_div (variance_nonneg _ _), div_eq_inv_mul, ← one_div]
    exact mul_le_mul_of_nonneg_left (hV₁_le.trans hΔ₁_le) (by positivity)
  have hAM (u : ℝ) (hu : 0 < u) :
      Real.sqrt 3 * K * Real.sqrt (w / u) ≤ w / 4 + 3 * K ^ 2 / u := by
    have hsq : 0 ≤ (Real.sqrt w / 2 - Real.sqrt 3 * K / Real.sqrt u) ^ 2 := sq_nonneg _
    have hid : Real.sqrt 3 * K * Real.sqrt (w / u) =
        2 * (Real.sqrt w / 2) * (Real.sqrt 3 * K / Real.sqrt u) := by
      rw [Real.sqrt_div hw_nn]; ring
    have hsq1 : (Real.sqrt w / 2) ^ 2 = w / 4 := by rw [div_pow, Real.sq_sqrt hw_nn]; norm_num
    have hsq2 : (Real.sqrt 3 * K / Real.sqrt u) ^ 2 = 3 * K ^ 2 / u := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hu.le]
    linarith [hsq, hid, hsq1, hsq2]
  have hnt_pos : 0 < 1 / (n : ℝ) + 1 / (t : ℝ) := by positivity
  have hA_mul : (2 + 1 / Real.sqrt α + 1 / Real.sqrt β) * Δ₀ ≤ (C / 2) * Δ₀ := by
    gcongr; linarith
  have hK_mul : 3 * K ^ 2 * (1 / (n : ℝ) + 1 / (t : ℝ)) <
      (C / 2) * (1 / (n : ℝ) + 1 / (t : ℝ)) :=
    mul_lt_mul_of_pos_right (by dsimp only [K] at *; linarith) hnt_pos
  have hw_half : (2 + 1 / Real.sqrt α + 1 / Real.sqrt β) * Δ₀ +
      3 * K ^ 2 * (1 / (n : ℝ) + 1 / (t : ℝ)) < w / 2 := by
    have h1 : (C / 2) * (Δ₀ + (1 / (n : ℝ) + 1 / (t : ℝ))) ≤ w / 2 := by
      dsimp only [Δ₀] at *; linarith
    linarith
  have hRHS_gt : ∫ x, T x ∂P₀ + Real.sqrt (variance T P₀ / α) <
      ∫ x, T x ∂P₁ - Real.sqrt (variance T P₁ / β) := by
    have hcomb : K * (Δ₀ + Real.sqrt 3 * Real.sqrt (w / n) + Real.sqrt 3 * Real.sqrt (w / t)) ≤
        K * Δ₀ + w / 2 + 3 * K ^ 2 * (1 / (n : ℝ) + 1 / (t : ℝ)) := by
      have hexp : K * (Δ₀ + Real.sqrt 3 * Real.sqrt (w / n) + Real.sqrt 3 * Real.sqrt (w / t)) =
          K * Δ₀ + Real.sqrt 3 * K * Real.sqrt (w / n) + Real.sqrt 3 * K * Real.sqrt (w / t) := by
        ring
      have hdiv_sum : 3 * K ^ 2 / (n : ℝ) + 3 * K ^ 2 / (t : ℝ) =
          3 * K ^ 2 * (1 / (n : ℝ) + 1 / (t : ℝ)) := by ring
      linarith [hexp, hAM n hn_pos, hAM t ht_pos, hdiv_sum]
    have hA_eq : K * Δ₀ + (1 + 1 / Real.sqrt α) * Δ₀ =
        (2 + 1 / Real.sqrt α + 1 / Real.sqrt β) * Δ₀ := by dsimp only [K]; ring
    have hK_eq : K * (Δ₀ + Real.sqrt 3 * Real.sqrt (w / n) + Real.sqrt 3 * Real.sqrt (w / t)) =
        (Δ₀ + Real.sqrt 3 * Real.sqrt (w / n) + Real.sqrt 3 * Real.sqrt (w / t)) +
        (1 / Real.sqrt β) *
          (Δ₀ + Real.sqrt 3 * Real.sqrt (w / n) + Real.sqrt 3 * Real.sqrt (w / t)) := by
      dsimp only [K]; ring
    linarith [hcomb, hw_half, hA_eq, hK_eq, hE₁_ge, hΔ₁_le, hS₁_le, hE₀_le, hS₀_le]
  have hsSup_eq (f : Measure (Fin n → ℕ) → ℝ) (P : Measure (Fin n → ℕ)) :
      sSup {u : ℝ | ∃ Q ∈ ({P} : Set (Measure (Fin n → ℕ))), u = f Q} = f P := by simp
  have hsInf_eq (f : Measure (Fin n → ℕ) → ℝ) (P : Measure (Fin n → ℕ)) :
      sInf {u : ℝ | ∃ Q ∈ ({P} : Set (Measure (Fin n → ℕ))), u = f Q} = f P := by simp
  have hsep : sSup {u : ℝ | ∃ P ∈ ({P₀} : Set (Measure (Fin n → ℕ))),
        u = ∫ x, T x ∂P + Real.sqrt (variance T P / α)} <
      sInf {r : ℝ | ∃ P ∈ ({P₁} : Set (Measure (Fin n → ℕ))),
        r = ∫ x, T x ∂P - Real.sqrt (variance T P / β)} := by
    rwa [hsSup_eq _ P₀, hsInf_eq _ P₁]
  have hdom := mean_difference_dominates_std ⟨P₀, Set.mem_singleton P₀⟩
    (fun P hP ↦ by rw [Set.mem_singleton_iff.mp hP]; dsimp [P₀]; infer_instance)
    (fun P hP ↦ by rw [Set.mem_singleton_iff.mp hP]; dsimp [P₁]; infer_instance)
    (measurable_pluginStat n t π₀)
    (fun P hP ↦ by rw [Set.mem_singleton_iff.mp hP]; exact memLp_pluginStat n t π₀ π₀ 2)
    (fun P hP ↦ by rw [Set.mem_singleton_iff.mp hP]; exact memLp_pluginStat n t π₀ π 2)
    hα₀ hα₁ hβ₀ (by simp [bddAbove_singleton]) (by simp [bddBelow_singleton]) hsep
  have htest_eq :
      {x : Fin n → ℕ | decide (T x > sSup {q : ℝ | ∃ P ∈ ({P₀} : Set (Measure (Fin n → ℕ))),
        q = quantile P T α}) = false} =
      {x : Fin n → ℕ | pluginTest n t π₀ α x = false} := by
    rw [hsSup_eq (fun P ↦ quantile P T α) P₀]; rfl
  exact htest_eq ▸ hdom.2 P₁ (Set.mem_singleton P₁)

/-- Separation rate for the plug-in $W_1$ test (`\label{lemma:plugin_test}`, eqs. 304–309):
`pluginTest n t π₀ α` controls Type I error at level `α` and Type II error at level `β` whenever
`ε ≥ C * (J(π₀) / √n + √(E_{π₀}[μ_p] / t) + 1 / n + 1 / t)`. -/
theorem plugin_test {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) :
    ∃ C > 0, ∀ (n t : ℕ), 1 ≤ n → 1 ≤ t → ∀ π₀ : MixingDist,
      ∀ ε ≥ C * (bobkovConstant π₀ / Real.sqrt n +
        Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t) +
        1 / (n : ℝ) + 1 / (t : ℝ)),
        ValidTest n t {π₀} α (pluginTest n t π₀ α) ∧
          testRisk n t (pluginTest n t π₀ α) π₀ ε ≤ β := by
  let A : ℝ := 2 + 1 / Real.sqrt α + 1 / Real.sqrt β
  let K : ℝ := 1 + 1 / Real.sqrt β
  let C : ℝ := max (2 * A) (1 + 6 * K ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun n t hn ht π₀ ε hε ↦ ⟨pluginTest_valid n t π₀ hα₀, ?_⟩⟩
  exact testRisk_le_of_forall hβ₀.le fun π hπ ↦
    plugin_test_pointwise hn ht hα₀ hα₁ hβ₀ (le_max_left _ _) (le_max_right _ _) π₀ π hε hπ

end PluginTest

/-! ### Debiased Pearson's $\chi^2$ Test $W_1$ Separation Rates (`lemma:fingerprint_test`) -/

section FingerprintTest

private lemma sum_fin_succ_abs_sub_expectedFingerprint (t : ℕ) (π π₀ : MixingDist) :
    ∑ j : Fin (t + 1), |expectedFingerprint t π j - expectedFingerprint t π₀ j| =
      ∑ j ∈ Finset.Iic t, |expectedFingerprint t π j - expectedFingerprint t π₀ j| := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ |expectedFingerprint t π j - expectedFingerprint t π₀ j|),
    Nat.range_succ_eq_Iic]

private lemma two_pow_four_le_exp_three : (2 : ℝ) ^ 4 ≤ Real.exp 3 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
  have hval : ∑ i ∈ Finset.range 5, (3 : ℝ) ^ i / i.factorial = 131 / 8 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  linarith [hsum, hval, show (2 : ℝ) ^ 4 ≤ 131 / 8 by norm_num]

private lemma two_pow_nat_le_exp (t : ℕ) : (2 : ℝ) ^ t ≤ Real.exp (((3 : ℝ) / 4) * t) := by
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.exp_pos _).le ?_
  have hlhs : ((2 : ℝ) ^ t) ^ 4 = ((2 : ℝ) ^ 4) ^ t := by rw [← pow_mul, ← pow_mul, mul_comm t 4]
  have hrhs : (Real.exp (((3 : ℝ) / 4) * t)) ^ 4 = (Real.exp 3) ^ t := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; norm_num; ring
  rw [hlhs, hrhs]
  exact pow_le_pow_left₀ (by norm_num) two_pow_four_le_exp_three t

private lemma sq_le_mul_exp_div_four {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ 64 * Real.exp (x / 4) := by
  have h1 : x / 8 ≤ Real.exp (x / 8) := by linarith [Real.add_one_le_exp (x / 8)]
  have hsq := pow_le_pow_left₀ (by positivity) h1 2
  rw [div_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (x / 8) = x / 4 by norm_num; ring] at hsq
  linarith

private lemma rpow_seven_fourth_mul_two_pow_le {t : ℕ} (ht : 1 ≤ t) :
    (t : ℝ) ^ ((7 : ℝ) / 4) * (2 : ℝ) ^ t ≤ 64 * Real.exp (t : ℝ) := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht_pow : (t : ℝ) ^ ((7 : ℝ) / 4) ≤ (t : ℝ) ^ 2 := by
    simpa only [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (7 : ℝ) / 4 ≤ 2)
  have hmul := mul_le_mul (ht_pow.trans (sq_le_mul_exp_div_four (by positivity)))
    (two_pow_nat_le_exp t) (by positivity) (by positivity)
  refine hmul.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma fingerprint_test_small_t {α β C_L C_δ : ℝ} (hβ₀ : 0 < β) (hCL₀ : 0 < C_L)
    (hmul : ∀ (n t : ℕ), 2 ≤ n → 1 ≤ t → ∀ (π₀ : MixingDist) (ε : ℝ),
      C_L * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n ≤ ε →
      ValidTest n t {π₀} α (debiasedPearsonTest n t π₀ α) ∧
      ∀ π : MixingDist,
        ε ≤ ∑ j ∈ Finset.Iic t, |expectedFingerprint t π j - expectedFingerprint t π₀ j| →
        (iidMarginalMeasure n t π).real {x | debiasedPearsonTest n t π₀ α x = false} ≤ β)
    (hpi : 2 * Real.pi ≤ C_δ) (hCL_bd : 128 * C_L ≤ C_δ)
    {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (ht_le : (t : ℝ) ≤ (1 / 2 : ℝ) * Real.log n)
    (π₀ : MixingDist) {ε : ℝ} (hε : C_δ / (t : ℝ) ≤ ε) :
    testRisk n t (debiasedPearsonTest n t π₀ α) π₀ ε ≤ β := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  refine testRisk_le_of_forall hβ₀.le fun π hπ ↦ ?_
  let L1 : ℝ := ∑ j ∈ Finset.Iic t, |expectedFingerprint t π j - expectedFingerprint t π₀ j|
  have hw := (w1Dist_le_bernstein_witness (t := t) (k := t) ht ht le_rfl π π₀).2.2.2.1 rfl
  rw [sum_fin_succ_abs_sub_expectedFingerprint] at hw
  have hpi_le : Real.pi / (t : ℝ) ≤ ε / 2 := by
    calc Real.pi / (t : ℝ) ≤ (C_δ / 2) / (t : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) ht_pos.le
      _ = (C_δ / (t : ℝ)) / 2 := by ring
      _ ≤ ε / 2 := div_le_div_of_nonneg_right hε (by norm_num)
  have hterm_ge : C_δ / (2 * (t : ℝ)) ≤ (Real.sqrt t * (2 : ℝ) ^ t) * L1 := by
    have h1 : ε / 2 ≤ (Real.sqrt t * (2 : ℝ) ^ t) * L1 := by linarith [hπ, hw, hpi_le]
    have h2 : C_δ / (2 * (t : ℝ)) ≤ ε / 2 := by
      rw [show C_δ / (2 * (t : ℝ)) = (C_δ / (t : ℝ)) / 2 by ring]
      exact div_le_div_of_nonneg_right hε (by norm_num)
    exact h2.trans h1
  have hexp_n : Real.exp (t : ℝ) ≤ Real.sqrt n := by
    calc Real.exp (t : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * Real.log n) := Real.exp_le_exp.mpr ht_le
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      _ = Real.sqrt n := (Real.sqrt_eq_rpow n).symm
  have halg : C_L * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n * (Real.sqrt t * (2 : ℝ) ^ t) ≤
      C_δ / (2 * (t : ℝ)) := by
    have h74 : (t : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt t * (t : ℝ) = (t : ℝ) ^ ((7 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs =>
        rw [show (t : ℝ) ^ ((1 : ℝ) / 4) * (t : ℝ) ^ ((1 : ℝ) / 2) * (t : ℝ) =
          (t : ℝ) ^ ((1 : ℝ) / 4) * (t : ℝ) ^ ((1 : ℝ) / 2) * (t : ℝ) ^ (1 : ℝ) by
            rw [Real.rpow_one]]
      rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; congr 1; norm_num
    have hpow_le : (t : ℝ) ^ ((7 : ℝ) / 4) * (2 : ℝ) ^ t ≤ 64 * Real.sqrt n :=
      (rpow_seven_fourth_mul_two_pow_le ht).trans (mul_le_mul_of_nonneg_left hexp_n (by norm_num))
    rw [show C_L * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n * (Real.sqrt t * (2 : ℝ) ^ t) =
      (2 * C_L * ((t : ℝ) ^ ((7 : ℝ) / 4) * (2 : ℝ) ^ t)) / (2 * (t : ℝ) * Real.sqrt n) by
        rw [← h74]; field_simp [ht_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']]
    rw [show C_δ / (2 * (t : ℝ)) = (C_δ * Real.sqrt n) / (2 * (t : ℝ) * Real.sqrt n) by
      field_simp [ht_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc 2 * C_L * ((t : ℝ) ^ ((7 : ℝ) / 4) * (2 : ℝ) ^ t)
        ≤ 2 * C_L * (64 * Real.sqrt n) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (128 * C_L) * Real.sqrt n := by ring
      _ ≤ C_δ * Real.sqrt n := mul_le_mul_of_nonneg_right hCL_bd (Real.sqrt_nonneg _)
  rw [mul_comm (Real.sqrt t * (2 : ℝ) ^ t) L1] at hterm_ge
  exact (hmul n t hn ht π₀ _ le_rfl).2 π
    (le_of_mul_le_mul_right (halg.trans hterm_ge) (by positivity))

private lemma fingerprint_test_medium_t {α β δ C_L C_δ : ℝ} (hβ₀ : 0 < β) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / 4) (hCL₀ : 0 < C_L)
    (hmul : ∀ (n t : ℕ), 2 ≤ n → 1 ≤ t → ∀ (π₀ : MixingDist) (ε : ℝ),
      C_L * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n ≤ ε →
      ValidTest n t {π₀} α (debiasedPearsonTest n t π₀ α) ∧
      ∀ π : MixingDist,
        ε ≤ ∑ j ∈ Finset.Iic t, |expectedFingerprint t π j - expectedFingerprint t π₀ j| →
        (iidMarginalMeasure n t π).real {x | debiasedPearsonTest n t π₀ α x = false} ≤ β)
    (hC_small : 2 / Real.sqrt δ ≤ C_δ)
    (hC_pi : 2 * Real.pi * Real.sqrt 2 / Real.sqrt δ ≤ C_δ)
    (hC_main : 4 * C_L ≤ C_δ)
    {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (ht_gt : (1 / 2 : ℝ) * Real.log n < (t : ℝ))
    (ht_ub : (t : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - δ) / (Real.log n) ^ ((3 : ℝ) / 8))
    (π₀ : MixingDist) {ε : ℝ} (hε : C_δ / Real.sqrt ((t : ℝ) * Real.log n) ≤ ε) :
    testRisk n t (debiasedPearsonTest n t π₀ α) π₀ ε ≤ β := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have htlog_pos : 0 < (t : ℝ) * Real.log n := mul_pos ht_pos hlog_pos
  have hsqrt_tlog : 0 < Real.sqrt ((t : ℝ) * Real.log n) := Real.sqrt_pos.mpr htlog_pos
  by_cases hlt2 : Real.sqrt (2 * δ * (t : ℝ) * Real.log n) < 2
  · have hsq : 2 * δ * (t : ℝ) * Real.log n < 4 := by
      have := pow_lt_pow_left₀ hlt2 (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num] at this
    have htlog_lt : (t : ℝ) * Real.log n < 2 / δ := by rw [lt_div_iff₀ hδ₀]; linarith
    have hsqrt_lt : Real.sqrt ((t : ℝ) * Real.log n) < C_δ := by
      have h1 : Real.sqrt ((t : ℝ) * Real.log n) < Real.sqrt (2 / δ) :=
        Real.sqrt_lt_sqrt htlog_pos.le htlog_lt
      have h2 : Real.sqrt (2 / δ) < 2 / Real.sqrt δ := by
        rw [Real.sqrt_div (by norm_num)]
        refine div_lt_div_of_pos_right ?_ (Real.sqrt_pos.mpr hδ₀)
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact h1.trans (h2.trans_le hC_small)
    have h0 := testRisk_eq_zero_of_one_lt n t (debiasedPearsonTest n t π₀ α) π₀
      (((one_lt_div hsqrt_tlog).mpr hsqrt_lt).trans_le hε)
    exact h0.le.trans hβ₀.le
  · push Not at hlt2
    let S : ℝ := Real.sqrt (2 * δ * (t : ℝ) * Real.log n)
    let k : ℕ := Nat.floor S
    have hk1 : 1 ≤ k := Nat.le_floor (by push_cast; exact (by norm_num : (1 : ℝ) ≤ 2).trans hlt2)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hk_le_S : (k : ℝ) ≤ S := Nat.floor_le (Real.sqrt_nonneg _)
    have hk_ge_half : S / 2 ≤ (k : ℝ) := by linarith [Nat.sub_one_lt_floor S, hlt2]
    have hk_lt_t : k < t := by
      have h2δ : 2 * δ < 1 / 2 := by linarith
      have h1 : 2 * δ * (t : ℝ) * Real.log n < (1 / 2 : ℝ) * Real.log n * (t : ℝ) := by nlinarith
      have h2 : (1 / 2 : ℝ) * Real.log n * (t : ℝ) < (t : ℝ) * (t : ℝ) :=
        mul_lt_mul_of_pos_right ht_gt ht_pos
      have hsq : S ^ 2 < (t : ℝ) ^ 2 := by
        dsimp only [S]; rw [Real.sq_sqrt (by positivity)]; nlinarith
      exact_mod_cast hk_le_S.trans_lt (lt_of_pow_lt_pow_left₀ 2 ht_pos.le hsq)
    have hS_eq : S = Real.sqrt (2 * δ) * Real.sqrt ((t : ℝ) * Real.log n) := by
      dsimp only [S]
      rw [show 2 * δ * (t : ℝ) * Real.log n = (2 * δ) * ((t : ℝ) * Real.log n) by ring,
        Real.sqrt_mul (by positivity)]
    have hpi_le : Real.pi / (k : ℝ) ≤ ε / 2 := by
      have h1 : Real.pi / (k : ℝ) ≤ Real.pi / (S / 2) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) hk_ge_half
      have h2 : Real.pi / (S / 2) =
          (Real.pi * Real.sqrt 2 / Real.sqrt δ) / Real.sqrt ((t : ℝ) * Real.log n) := by
        rw [hS_eq, Real.sqrt_mul (by norm_num)]
        have hsr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [(Real.sqrt_pos.mpr hδ₀).ne', hsqrt_tlog.ne']; nlinarith [hsr2]
      have hC2 : Real.pi * Real.sqrt 2 / Real.sqrt δ ≤ C_δ / 2 := by
        have h := div_le_div_of_nonneg_right hC_pi (by norm_num : (0 : ℝ) ≤ 2)
        rwa [show 2 * Real.pi * Real.sqrt 2 / Real.sqrt δ / 2 =
          Real.pi * Real.sqrt 2 / Real.sqrt δ by ring] at h
      have h3 : (Real.pi * Real.sqrt 2 / Real.sqrt δ) / Real.sqrt ((t : ℝ) * Real.log n) ≤
          (C_δ / 2) / Real.sqrt ((t : ℝ) * Real.log n) :=
        div_le_div_of_nonneg_right hC2 hsqrt_tlog.le
      linarith [h1, h2, h3, div_le_div_of_nonneg_right hε (by norm_num : (0 : ℝ) ≤ 2),
        show (C_δ / 2) / Real.sqrt ((t : ℝ) * Real.log n) =
          (C_δ / Real.sqrt ((t : ℝ) * Real.log n)) / 2 by ring]
    refine testRisk_le_of_forall hβ₀.le fun π hπ ↦ ?_
    let L1 : ℝ := ∑ j ∈ Finset.Iic t, |expectedFingerprint t π j - expectedFingerprint t π₀ j|
    have hw := (w1Dist_le_bernstein_witness (t := t) (k := k) ht hk1 hk_lt_t.le π π₀).2.2.2.2
      hk_lt_t
    rw [sum_fin_succ_abs_sub_expectedFingerprint] at hw
    let B : ℝ := Real.sqrt k * ((t : ℝ) + 1) * Real.exp ((k : ℝ) ^ 2 / t)
    have hB_pos : 0 < B := by positivity
    have hterm_ge : C_δ / (2 * Real.sqrt ((t : ℝ) * Real.log n)) ≤ B * L1 := by
      have h1 : ε / 2 ≤ B * L1 := by linarith [hπ, hw, hpi_le]
      have h2 : C_δ / (2 * Real.sqrt ((t : ℝ) * Real.log n)) =
          (C_δ / Real.sqrt ((t : ℝ) * Real.log n)) / 2 := by ring
      linarith [div_le_div_of_nonneg_right hε (by norm_num : (0 : ℝ) ≤ 2)]
    have hk_S_sq : (k : ℝ) ^ 2 ≤ 2 * δ * (t : ℝ) * Real.log n := by
      have hk_S := pow_le_pow_left₀ hk_pos.le hk_le_S 2
      rwa [Real.sq_sqrt (by positivity)] at hk_S
    have hsqrt_k_le : Real.sqrt k ≤ (t : ℝ) ^ ((1 : ℝ) / 4) * (Real.log n) ^ ((1 : ℝ) / 4) := by
      have hk_sq : (k : ℝ) ^ 2 ≤ (t : ℝ) * Real.log n := by
        have h2δ : 2 * δ ≤ 1 := by linarith
        nlinarith
      have hrt : Real.sqrt k = ((k : ℝ) ^ 2) ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le, Real.sqrt_eq_rpow]
        congr 1; norm_num
      rw [hrt, ← Real.mul_rpow ht_pos.le hlog_pos.le]
      exact Real.rpow_le_rpow (by positivity) hk_sq (by norm_num)
    have hexp_le : Real.exp ((k : ℝ) ^ 2 / t) ≤ (n : ℝ) ^ (2 * δ) := by
      calc Real.exp ((k : ℝ) ^ 2 / t)
          ≤ Real.exp (2 * δ * Real.log n) :=
            Real.exp_le_exp.mpr ((div_le_iff₀ ht_pos).mpr (by linarith))
        _ = (n : ℝ) ^ (2 * δ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    have ht1 : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hB_le : B ≤ 2 * (t : ℝ) ^ ((5 : ℝ) / 4) * (Real.log n) ^ ((1 : ℝ) / 4) *
        (n : ℝ) ^ (2 * δ) := by
      have h54 : (t : ℝ) ^ ((1 : ℝ) / 4) * (2 * (t : ℝ)) = 2 * (t : ℝ) ^ ((5 : ℝ) / 4) := by
        rw [show (t : ℝ) ^ ((1 : ℝ) / 4) * (2 * (t : ℝ)) = 2 * ((t : ℝ) ^ ((1 : ℝ) / 4) * (t : ℝ))
          by ring]
        congr 1
        conv_lhs => rhs; rw [← Real.rpow_one (t : ℝ)]
        rw [← Real.rpow_add ht_pos]; congr 1; norm_num
      calc B ≤ ((t : ℝ) ^ ((1 : ℝ) / 4) * (Real.log n) ^ ((1 : ℝ) / 4)) * (2 * (t : ℝ)) *
              (n : ℝ) ^ (2 * δ) := by dsimp only [B]; gcongr
        _ = 2 * (t : ℝ) ^ ((5 : ℝ) / 4) * (Real.log n) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (2 * δ) := by
              rw [← h54]; ring
    have ht2_le : (t : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - 2 * δ) / (Real.log n) ^ ((3 : ℝ) / 4) := by
      have hsq := pow_le_pow_left₀ ht_pos.le ht_ub 2
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_natCast ((Real.log n) ^ _), ← Real.rpow_mul hlog_pos.le] at hsq
      refine hsq.trans_eq ?_
      congr 1
      · congr 1; norm_num; ring
      · congr 1; norm_num
    have hprod_le : (t : ℝ) ^ 2 * (Real.log n) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ (2 * δ) ≤
        Real.sqrt n := by
      have h1 := mul_le_mul_of_nonneg_right
        ((le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _)).mp ht2_le)
        (Real.rpow_nonneg hn_pos.le (2 * δ))
      rw [← Real.rpow_add hn_pos] at h1
      simpa only [sub_add_cancel, ← Real.sqrt_eq_rpow] using h1
    have halg : C_L * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n * B ≤
        C_δ / (2 * Real.sqrt ((t : ℝ) * Real.log n)) := by
      have ht_pow : (t : ℝ) ^ ((1 : ℝ) / 4) * (t : ℝ) ^ ((5 : ℝ) / 4) * Real.sqrt t =
          (t : ℝ) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
          ← Real.rpow_natCast (t : ℝ) 2]
        congr 1; norm_num
      have hlog_pow : (Real.log n) ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log n) =
          (Real.log n) ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hlog_pos]; congr 1; norm_num
      have h1 : C_L * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n * B *
          (2 * Real.sqrt ((t : ℝ) * Real.log n)) ≤ C_δ := by
        calc C_L * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n * B *
              (2 * Real.sqrt ((t : ℝ) * Real.log n))
            ≤ C_L * (t : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt n *
                (2 * (t : ℝ) ^ ((5 : ℝ) / 4) * (Real.log n) ^ ((1 : ℝ) / 4) *
                  (n : ℝ) ^ (2 * δ)) *
                (2 * (Real.sqrt t * Real.sqrt (Real.log n))) := by
              rw [Real.sqrt_mul ht_pos.le]; gcongr
          _ = 4 * C_L * ((t : ℝ) ^ 2 * (Real.log n) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ (2 * δ)) /
                Real.sqrt n := by
              rw [← ht_pow, ← hlog_pow]; ring
          _ ≤ 4 * C_L * Real.sqrt n / Real.sqrt n := by gcongr
          _ = 4 * C_L := by field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
          _ ≤ C_δ := hC_main
      exact (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt ((t : ℝ) * Real.log n))).mpr h1
    rw [mul_comm B L1] at hterm_ge
    exact (hmul n t hn ht π₀ _ le_rfl).2 π (le_of_mul_le_mul_right (halg.trans hterm_ge) hB_pos)

/-- $W_1$ separation rates for the debiased Pearson's $\chi^2$ test
(`\label{lemma:fingerprint_test}`, eqs. 352–357): achieves `1 / t` when `t ≤ c₁ log n` and
`1 / √(t log n)` when `c₁ log n < t ≤ c₂ n^(1/4 - δ) / (log n)^(3/8)` for any `δ > 0`. -/
theorem fingerprint_test {α β δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β)
    (hδ₀ : 0 < δ) :
    ∃ C_δ c₁ c₂ : ℝ, 0 < C_δ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n t : ℕ), 2 ≤ n → 1 ≤ t → ∀ π₀ : MixingDist,
        (((t : ℝ) ≤ c₁ * Real.log n → ∀ ε ≥ C_δ / (t : ℝ),
          ValidTest n t {π₀} α (debiasedPearsonTest n t π₀ α) ∧
            testRisk n t (debiasedPearsonTest n t π₀ α) π₀ ε ≤ β) ∧
        (c₁ * Real.log n < (t : ℝ) →
          (t : ℝ) ≤ c₂ * (n : ℝ) ^ ((1 : ℝ) / 4 - δ) / (Real.log n) ^ ((3 : ℝ) / 8) →
          ∀ ε ≥ C_δ / Real.sqrt ((t : ℝ) * Real.log n),
            ValidTest n t {π₀} α (debiasedPearsonTest n t π₀ α) ∧
              testRisk n t (debiasedPearsonTest n t π₀ α) π₀ ε ≤ β)) := by
  obtain ⟨C_L, hC_L, hmul⟩ := multinomial_l1_rates hα₀ hα₁ hβ₀
  let C_δ : ℝ := max (max (2 * Real.pi) (128 * C_L))
    (max (2 / Real.sqrt δ) (max (2 * Real.pi * Real.sqrt 2 / Real.sqrt δ) (4 * C_L)))
  have hC_pos : 0 < C_δ := lt_of_lt_of_le (by positivity [Real.pi_pos])
    ((le_max_left _ _).trans (le_max_left _ _))
  by_cases hδ₁ : δ < 1 / 4
  · refine ⟨C_δ, 1 / 2, 1, hC_pos, by norm_num, one_pos, fun n t hn ht π₀ ↦ ⟨?_, ?_⟩⟩
    · intro ht_le ε hε
      exact ⟨debiasedPearsonTest_valid n t π₀ hα₀,
        fingerprint_test_small_t hβ₀ hC_L hmul ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_left _ _)) hn ht ht_le π₀ hε⟩
    · intro ht_gt ht_ub ε hε
      have ht_ub' : (t : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4 - δ) / (Real.log n) ^ ((3 : ℝ) / 8) := by
        simpa using ht_ub
      exact ⟨debiasedPearsonTest_valid n t π₀ hα₀,
        fingerprint_test_medium_t hβ₀ hδ₀ hδ₁ hC_L hmul
          ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          hn ht ht_gt ht_ub' π₀ hε⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let c₂ : ℝ := (1 / 4) * (Real.log 2) ^ ((11 : ℝ) / 8)
    have hc₂ : 0 < c₂ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hlog2 _)
    refine ⟨C_δ, 1 / 2, c₂, hC_pos, by norm_num, hc₂, fun n t hn ht π₀ ↦ ⟨?_, ?_⟩⟩
    · intro ht_le ε hε
      exact ⟨debiasedPearsonTest_valid n t π₀ hα₀,
        fingerprint_test_small_t hβ₀ hC_L hmul ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_left _ _)) hn ht ht_le π₀ hε⟩
    · intro ht_gt ht_ub _ _
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
      have hnpow : (n : ℝ) ^ ((1 : ℝ) / 4 - δ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hlogpow : (Real.log 2) ^ ((3 : ℝ) / 8) ≤ (Real.log n) ^ ((3 : ℝ) / 8) :=
        Real.rpow_le_rpow hlog2.le hlogn (by norm_num)
      have hub_le : c₂ * (n : ℝ) ^ ((1 : ℝ) / 4 - δ) / (Real.log n) ^ ((3 : ℝ) / 8) ≤
          (1 / 4) * Real.log 2 := by
        calc c₂ * (n : ℝ) ^ ((1 : ℝ) / 4 - δ) / (Real.log n) ^ ((3 : ℝ) / 8)
            ≤ c₂ / (Real.log 2) ^ ((3 : ℝ) / 8) := by
              refine div_le_div₀ hc₂.le
                ((mul_le_mul_of_nonneg_left hnpow hc₂.le).trans_eq (mul_one c₂))
                (Real.rpow_pos_of_pos hlog2 _) hlogpow
          _ = (1 / 4) * ((Real.log 2) ^ ((11 : ℝ) / 8) / (Real.log 2) ^ ((3 : ℝ) / 8)) := by
              dsimp [c₂]; ring
          _ = (1 / 4) * Real.log 2 := by
              rw [← Real.rpow_sub hlog2, show ((11 : ℝ) / 8) - 3 / 8 = 1 by norm_num,
                Real.rpow_one]
      exact absurd (ht_gt.trans_le (ht_ub.trans hub_le)) (by linarith)

end FingerprintTest

/-! ### Global Minimax Bonferroni Test (`eq:global_minimax_test`) -/

section GlobalMinimaxTest

/-- Global minimax test combining `debiasedPearsonTest` and `pluginTest` via Bonferroni
correction at level `α / 2` (`\label{eq:global_minimax_test}`, line 363). -/
def globalMinimaxTest (n t : ℕ) (π₀ : MixingDist) (α : ℝ) : (Fin n → ℕ) → Bool :=
  fun x ↦ debiasedPearsonTest n t π₀ (α / 2) x || pluginTest n t π₀ (α / 2) x

/-- Unfolding lemma for `globalMinimaxTest`. -/
theorem globalMinimaxTest_def (n t : ℕ) (π₀ : MixingDist) (α : ℝ) (x : Fin n → ℕ) :
    globalMinimaxTest n t π₀ α x =
      (debiasedPearsonTest n t π₀ (α / 2) x || pluginTest n t π₀ (α / 2) x) := rfl

/-- Level-`α` Type I error validity of `globalMinimaxTest` for any `0 < α`. -/
theorem globalMinimaxTest_valid (n t : ℕ) (π₀ : MixingDist) {α : ℝ} (hα : 0 < α) :
    ValidTest n t {π₀} α (globalMinimaxTest n t π₀ α) := by
  intro π₁ hπ₁
  have h1 := debiasedPearsonTest_valid n t π₀ (half_pos hα) π₁ hπ₁
  have h2 := pluginTest_valid n t π₀ (half_pos hα) π₁ hπ₁
  have hsub : {x : Fin n → ℕ | globalMinimaxTest n t π₀ α x = true} =
      {x : Fin n → ℕ | debiasedPearsonTest n t π₀ (α / 2) x = true} ∪
      {x : Fin n → ℕ | pluginTest n t π₀ (α / 2) x = true} := by
    ext x; simp [globalMinimaxTest_def, Bool.or_eq_true]
  rw [hsub]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- Risk of `globalMinimaxTest` is bounded above by the risk of `debiasedPearsonTest` at `α / 2`. -/
theorem testRisk_globalMinimaxTest_le_debiasedPearsonTest (n t : ℕ) (π₀ : MixingDist)
    (α ε : ℝ) :
    testRisk n t (globalMinimaxTest n t π₀ α) π₀ ε ≤
      testRisk n t (debiasedPearsonTest n t π₀ (α / 2)) π₀ ε := by
  refine testRisk_le_of_forall (testRisk_nonneg _ _ _ _ _) fun π hπ ↦ ?_
  have hsub : {x : Fin n → ℕ | globalMinimaxTest n t π₀ α x = false} ⊆
      {x : Fin n → ℕ | debiasedPearsonTest n t π₀ (α / 2) x = false} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, globalMinimaxTest_def, Bool.or_eq_false_iff] at hx ⊢
    exact hx.1
  exact (measureReal_mono hsub).trans (le_csSup (bddAbove_testRisk_set n t _ π₀ ε) ⟨π, hπ, rfl⟩)

/-- Risk of `globalMinimaxTest` is bounded above by the risk of `pluginTest` at `α / 2`. -/
theorem testRisk_globalMinimaxTest_le_pluginTest (n t : ℕ) (π₀ : MixingDist) (α ε : ℝ) :
    testRisk n t (globalMinimaxTest n t π₀ α) π₀ ε ≤
      testRisk n t (pluginTest n t π₀ (α / 2)) π₀ ε := by
  refine testRisk_le_of_forall (testRisk_nonneg _ _ _ _ _) fun π hπ ↦ ?_
  have hsub : {x : Fin n → ℕ | globalMinimaxTest n t π₀ α x = false} ⊆
      {x : Fin n → ℕ | pluginTest n t π₀ (α / 2) x = false} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, globalMinimaxTest_def, Bool.or_eq_false_iff] at hx ⊢
    exact hx.2
  exact (measureReal_mono hsub).trans (le_csSup (bddAbove_testRisk_set n t _ π₀ ε) ⟨π, hπ, rfl⟩)

private lemma plugin_rate_terms_le {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (π₀ : MixingDist) :
    bobkovConstant π₀ / Real.sqrt n +
      Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t) +
      1 / (n : ℝ) + 1 / (t : ℝ) ≤ 2 * (1 / Real.sqrt n + 1 / Real.sqrt t) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hJ : bobkovConstant π₀ / Real.sqrt n ≤ (1 / 2 : ℝ) / Real.sqrt n :=
    div_le_div_of_nonneg_right (bobkovConstant_le_half π₀) (Real.sqrt_nonneg _)
  have hM_int : ∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval) ≤ 1 / 4 := by
    have hcont : Continuous (fun p : unitInterval ↦ muVal (p : ℝ)) := by
      simp_rw [muVal_apply]; fun_prop
    calc ∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)
        ≤ ∫ _ : unitInterval, (1 / 4 : ℝ) ∂(π₀ : Measure unitInterval) :=
          integral_mono (integrable_continuous_mixing π₀ hcont) (integrable_const _)
            fun p ↦ muVal_le_quarter (p : ℝ)
      _ = 1 / 4 := by simp
  have hM : Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t) ≤
      (1 / 2 : ℝ) / Real.sqrt t := by
    calc Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t)
        ≤ Real.sqrt ((1 / 4 : ℝ) / t) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hM_int (by linarith))
      _ = (1 / 2 : ℝ) / Real.sqrt t := by
          rw [Real.sqrt_div (by norm_num),
            show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
  have hinv_le (k : ℕ) (hk : (1 : ℝ) ≤ k) : 1 / (k : ℝ) ≤ 1 / Real.sqrt k := by
    refine one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) ?_
    calc Real.sqrt k ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (k : ℝ) := Real.sqrt_sq (by linarith)
  have h12_n : (1 / 2 : ℝ) / Real.sqrt n ≤ 1 / Real.sqrt n :=
    div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have h12_t : (1 / 2 : ℝ) / Real.sqrt t ≤ 1 / Real.sqrt t :=
    div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  linarith [hJ, hM, h12_n, h12_t, hinv_le n hn1, hinv_le t ht1]

/-- Combined upper bound rates for `globalMinimaxTest`: simultaneously achieves the `1 / t`
small-$t$ rate, the `1 / √(t log n)` medium-$t$ rate, and the `1 / √n + 1 / √t` worst-case
plug-in rate for any `δ > 0`. -/
theorem globalMinimaxTest_rates {α β δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β)
    (hδ₀ : 0 < δ) :
    ∃ C c₁ c₂ : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n t : ℕ), 2 ≤ n → 1 ≤ t → ∀ π₀ : MixingDist,
        ValidTest n t {π₀} α (globalMinimaxTest n t π₀ α) ∧
        (((t : ℝ) ≤ c₁ * Real.log n → ∀ ε ≥ C / (t : ℝ),
          testRisk n t (globalMinimaxTest n t π₀ α) π₀ ε ≤ β) ∧
        (c₁ * Real.log n < (t : ℝ) →
          (t : ℝ) ≤ c₂ * (n : ℝ) ^ ((1 : ℝ) / 4 - δ) / (Real.log n) ^ ((3 : ℝ) / 8) →
          ∀ ε ≥ C / Real.sqrt ((t : ℝ) * Real.log n),
            testRisk n t (globalMinimaxTest n t π₀ α) π₀ ε ≤ β) ∧
        (∀ ε ≥ C * (1 / Real.sqrt n + 1 / Real.sqrt t),
          testRisk n t (globalMinimaxTest n t π₀ α) π₀ ε ≤ β)) := by
  have hα2₀ : 0 < α / 2 := half_pos hα₀
  have hα2₁ : α / 2 < 1 := by linarith
  obtain ⟨C_f, c₁, c₂, hCf, hc₁, hc₂, hf⟩ := fingerprint_test hα2₀ hα2₁ hβ₀ hδ₀
  obtain ⟨C_p, hCp, hp⟩ := plugin_test hα2₀ hα2₁ hβ₀
  let C : ℝ := max C_f (2 * C_p)
  have hC_pos : 0 < C := lt_of_lt_of_le hCf (le_max_left _ _)
  refine ⟨C, c₁, c₂, hC_pos, hc₁, hc₂, fun n t hn ht π₀ ↦
    ⟨globalMinimaxTest_valid n t π₀ hα₀, ?_, ?_, ?_⟩⟩
  · intro ht_le ε hε
    exact (testRisk_globalMinimaxTest_le_debiasedPearsonTest n t π₀ α ε).trans
      ((hf n t hn ht π₀).1 ht_le ε
        ((div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg t)).trans hε)).2
  · intro ht_gt ht_ub ε hε
    exact (testRisk_globalMinimaxTest_le_debiasedPearsonTest n t π₀ α ε).trans
      ((hf n t hn ht π₀).2 ht_gt ht_ub ε
        ((div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hε)).2
  · intro ε hε
    have hrate : C_p * (bobkovConstant π₀ / Real.sqrt n +
        Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t) +
        1 / (n : ℝ) + 1 / (t : ℝ)) ≤ ε := by
      calc C_p * (bobkovConstant π₀ / Real.sqrt n +
            Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t) +
            1 / (n : ℝ) + 1 / (t : ℝ))
          ≤ C_p * (2 * (1 / Real.sqrt n + 1 / Real.sqrt t)) :=
            mul_le_mul_of_nonneg_left (plugin_rate_terms_le (by omega) ht π₀) hCp.le
        _ = (2 * C_p) * (1 / Real.sqrt n + 1 / Real.sqrt t) := by ring
        _ ≤ C * (1 / Real.sqrt n + 1 / Real.sqrt t) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ ε := hε
    exact (testRisk_globalMinimaxTest_le_pluginTest n t π₀ α ε).trans
      (hp n t (by omega) ht π₀ ε hrate).2

/-- Parametric `1 / √n` upper bound from `globalMinimaxTest` in the large-`t` regime `n ≤ t`. -/
theorem globalMinimaxTest_large_t_rate {α β : ℝ} (hα₀ : 0 < α) (hβ₀ : 0 < β) (hαβ : α + β < 1) :
    ∃ C > 0, ∀ (n t : ℕ), 1 ≤ n → n ≤ t →
      (∀ π₀ : MixingDist, ValidTest n t {π₀} α (globalMinimaxTest n t π₀ α) ∧
        testRisk n t (globalMinimaxTest n t π₀ α) π₀ (C / Real.sqrt n) ≤ β) ∧
      globalCriticalSeparation n t α β ≤ C / Real.sqrt n := by
  obtain ⟨C_p, hCp, hp⟩ := plugin_test (half_pos hα₀) (by linarith) hβ₀
  refine ⟨4 * C_p, by positivity, fun n t hn ht ↦ ?_⟩
  have h1 : ∀ π₀ : MixingDist, ValidTest n t {π₀} α (globalMinimaxTest n t π₀ α) ∧
      testRisk n t (globalMinimaxTest n t π₀ α) π₀ (4 * C_p / Real.sqrt n) ≤ β := fun π₀ ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_le : Real.sqrt n ≤ Real.sqrt t := Real.sqrt_le_sqrt (by exact_mod_cast ht)
    have hsqrt_inv : 1 / Real.sqrt t ≤ 1 / Real.sqrt n :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn_pos) hsqrt_le
    have hsum : bobkovConstant π₀ / Real.sqrt n +
        Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t) +
        1 / (n : ℝ) + 1 / (t : ℝ) ≤ 4 / Real.sqrt n := by
      linarith [plugin_rate_terms_le hn (hn.trans ht) π₀, hsqrt_inv,
        show 2 * (1 / Real.sqrt n + 1 / Real.sqrt n) = 4 / Real.sqrt n by ring]
    have hrate : C_p * (bobkovConstant π₀ / Real.sqrt n +
        Real.sqrt ((∫ p : unitInterval, muVal (p : ℝ) ∂(π₀ : Measure unitInterval)) / t) +
        1 / (n : ℝ) + 1 / (t : ℝ)) ≤ 4 * C_p / Real.sqrt n :=
      (mul_le_mul_of_nonneg_left hsum hCp.le).trans_eq (by ring)
    exact ⟨globalMinimaxTest_valid n t π₀ hα₀,
      (testRisk_globalMinimaxTest_le_pluginTest n t π₀ α _).trans
        (hp n t hn (hn.trans ht) π₀ _ hrate).2⟩
  exact ⟨h1, globalCriticalSeparation_le_of_validTest hα₀.le hαβ
    (fun π₀ ↦ (h1 π₀).1) (fun π₀ ↦ (h1 π₀).2)⟩

end GlobalMinimaxTest

/-! ### Probability Perturbation and Global Minimax Lower Bounds (`lemma:global_minimax_rates`) -/

section GlobalMinimaxLowerBounds

/-- Two-point boundary mixing distribution `(1 / 2 - ε) δ_0 + (1 / 2 + ε) δ_1`
(`\label{eq:low_prob_perturbation}`, eqs. 405 & 1276). -/
def twoPointHalf (ε : ℝ) (hε₀ : -1 / 2 ≤ ε) (hε₁ : ε ≤ 1 / 2) : MixingDist :=
  ⟨ENNReal.ofReal (1 / 2 - ε) • Measure.dirac 0 + ENNReal.ofReal (1 / 2 + ε) • Measure.dirac 1,
    ⟨by
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; norm_num⟩⟩

/-- Unfolding lemma for `twoPointHalf`. -/
theorem twoPointHalf_def (ε : ℝ) (hε₀ : -1 / 2 ≤ ε) (hε₁ : ε ≤ 1 / 2) :
    twoPointHalf ε hε₀ hε₁ =
      ⟨ENNReal.ofReal (1 / 2 - ε) • Measure.dirac 0 +
          ENNReal.ofReal (1 / 2 + ε) • Measure.dirac 1,
        ⟨by
          simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; norm_num⟩⟩ := rfl

/-- Underlying measure of `twoPointHalf`. -/
@[simp, grind =]
theorem twoPointHalf_coe (ε : ℝ) (hε₀ : -1 / 2 ≤ ε) (hε₁ : ε ≤ 1 / 2) :
    (twoPointHalf ε hε₀ hε₁ : Measure unitInterval) =
      ENNReal.ofReal (1 / 2 - ε) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2 + ε) • Measure.dirac 1 := rfl

/-- Expectation of `f : unitInterval → ℝ` under `twoPointHalf`. -/
theorem integral_twoPointHalf (ε : ℝ) (hε₀ : -1 / 2 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (f : unitInterval → ℝ) :
    ∫ p, f p ∂(twoPointHalf ε hε₀ hε₁ : Measure unitInterval) =
      (1 / 2 - ε) * f 0 + (1 / 2 + ε) * f 1 := by
  have hi0 : Integrable f (ENNReal.ofReal (1 / 2 - ε) • Measure.dirac (0 : unitInterval)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal (1 / 2 + ε) • Measure.dirac (1 : unitInterval)) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointHalf_coe, integral_add_measure hi0 hi1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul, smul_eq_mul]

/-- Exact $1$-Wasserstein distance `W_1(twoPointHalf ε₁, twoPointHalf ε₂) = |ε₁ - ε₂|`. -/
theorem w1Dist_twoPointHalf {ε₁ ε₂ : ℝ} (h₀₁ : -1 / 2 ≤ ε₁) (h₁₁ : ε₁ ≤ 1 / 2)
    (h₀₂ : -1 / 2 ≤ ε₂) (h₁₂ : ε₂ ≤ 1 / 2) :
    w1Dist (twoPointHalf ε₁ h₀₁ h₁₁) (twoPointHalf ε₂ h₀₂ h₁₂) = |ε₁ - ε₂| := by
  refine le_antisymm ?_ ?_
  · rw [w1Dist_eq_iSup_lipschitzWith]
    refine csSup_le ⟨0, fun _ ↦ 0, (LipschitzWith.const 0).weaken (by simp), by simp⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [integral_twoPointHalf, integral_twoPointHalf]
    have hdiff : |f 1 - f 0| ≤ 1 := by
      have h := hf.dist_le_mul (1 : unitInterval) 0
      simpa only [Real.dist_eq, Subtype.dist_eq, Set.Icc.coe_one, Set.Icc.coe_zero, sub_zero,
        abs_one, NNReal.coe_one, mul_one] using h
    calc ((1 / 2 - ε₁) * f 0 + (1 / 2 + ε₁) * f 1) -
          ((1 / 2 - ε₂) * f 0 + (1 / 2 + ε₂) * f 1)
        = (ε₁ - ε₂) * (f 1 - f 0) := by ring
      _ ≤ |(ε₁ - ε₂) * (f 1 - f 0)| := le_abs_self _
      _ = |ε₁ - ε₂| * |f 1 - f 0| := abs_mul _ _
      _ ≤ |ε₁ - ε₂| * 1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = |ε₁ - ε₂| := mul_one _
  · let g : unitInterval → ℝ := fun p ↦ (p : ℝ)
    have hg : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun p q ↦ by
      simp [g, Real.dist_eq, Subtype.dist_eq]
    have hkr := abs_integral_sub_integral_le_w1Dist
      (π₁ := twoPointHalf ε₁ h₀₁ h₁₁) (π₀ := twoPointHalf ε₂ h₀₂ h₁₂) hg
    rw [integral_twoPointHalf, integral_twoPointHalf] at hkr
    simpa [g] using hkr

/-- Expected fingerprint of `twoPointHalf` for `1 ≤ t`. -/
theorem expectedFingerprint_twoPointHalf {t : ℕ} (ht : 1 ≤ t) (ε : ℝ) (hε₀ : -1 / 2 ≤ ε)
    (hε₁ : ε ≤ 1 / 2) (j : ℕ) :
    expectedFingerprint t (twoPointHalf ε hε₀ hε₁) j =
      if j = 0 then 1 / 2 - ε else if j = t then 1 / 2 + ε else 0 := by
  rw [expectedFingerprint_def, integral_twoPointHalf, Set.Icc.coe_zero, Set.Icc.coe_one]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [bernsteinBasis_apply, pow_zero, sub_zero, one_pow, mul_one, Nat.choose_zero_right,
      Nat.cast_one, one_mul, sub_self, tsub_zero, ↓reduceIte]
    rw [zero_pow (by omega), mul_zero, add_zero]
  · by_cases hjt : j = t
    · subst hjt
      simp only [hj0, ↓reduceIte, bernsteinBasis_apply, Nat.choose_self, Nat.cast_one, one_mul,
        sub_self, tsub_self, pow_zero, mul_one, sub_zero, one_pow]
      rw [zero_pow (by omega), mul_zero, zero_add]
    · have hb0 : bernsteinBasis t j 0 = 0 := by
        rw [bernsteinBasis_apply, zero_pow (by omega), mul_zero, zero_mul]
      have hb1 : bernsteinBasis t j 1 = 0 := by
        rcases lt_or_gt_of_ne hjt with hlt | hgt
        · rw [bernsteinBasis_apply, sub_self, zero_pow (by omega), mul_zero]
        · exact bernsteinBasis_of_gt hgt 1
      simp only [hj0, hjt, ↓reduceIte, hb0, hb1, mul_zero, add_zero]

/-- Exact marginal measure of `twoPointHalf` for `1 ≤ t`: supported solely on `{0, t}`
(`\label{eq:low_prob_perturbation}`, eq. 1280). -/
theorem marginalMeasure_twoPointHalf {t : ℕ} (ht : 1 ≤ t) (ε : ℝ) (hε₀ : -1 / 2 ≤ ε)
    (hε₁ : ε ≤ 1 / 2) :
    marginalMeasure t (twoPointHalf ε hε₀ hε₁) =
      ENNReal.ofReal (1 / 2 - ε) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2 + ε) • Measure.dirac t := by
  have h0t : (0 : ℕ) ≠ t := by omega
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top (marginalMeasure t _) {k}),
    ← measureReal_def, marginalMeasure_real_singleton,
    expectedFingerprint_twoPointHalf ht ε hε₀ hε₁ k]
  by_cases hk0 : k = 0
  · subst hk0; simp [Measure.dirac_apply', h0t]
  · by_cases hkt : k = t
    · subst hkt; simp [hk0, Measure.dirac_apply']
    · simp [hk0, hkt, Measure.dirac_apply']

/-- Exact single-draw $\chi^2$-divergence between `twoPointHalf ε` and `twoPointHalf 0` for
`1 ≤ t`, equal to `4 * ε ^ 2` independent of `t`. -/
theorem chiSqDiv_marginalMeasure_twoPointHalf {t : ℕ} (ht : 1 ≤ t) {ε : ℝ}
    (hε₀ : -1 / 2 ≤ ε) (hε₁ : ε ≤ 1 / 2) :
    let π₀ := twoPointHalf 0 (by norm_num) (by norm_num)
    let π₁ := twoPointHalf ε hε₀ hε₁
    chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞ ∧
      (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal = 4 * ε ^ 2 := by
  intro π₀ π₁
  have h0t : (0 : ℕ) ≠ t := by omega
  let S : Finset ℕ := {0, t}
  have hS_null (η : ℝ) (h₀ : -1 / 2 ≤ η) (h₁ : η ≤ 1 / 2) :
      marginalMeasure t (twoPointHalf η h₀ h₁) (S : Set ℕ)ᶜ = 0 := by
    rw [marginalMeasure_twoPointHalf ht η h₀ h₁, add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ S.measurableSet.compl,
      Measure.dirac_apply' _ S.measurableSet.compl]
    simp [S]
  have hreal0 : (marginalMeasure t π₀).real {0} = 1 / 2 := by
    rw [marginalMeasure_real_singleton, expectedFingerprint_twoPointHalf ht 0 (by norm_num)
      (by norm_num) 0]; simp
  have hrealt : (marginalMeasure t π₀).real {t} = 1 / 2 := by
    rw [marginalMeasure_real_singleton, expectedFingerprint_twoPointHalf ht 0 (by norm_num)
      (by norm_num) t]; simp [h0t.symm]
  have hreal0_1 : (marginalMeasure t π₁).real {0} = 1 / 2 - ε := by
    rw [marginalMeasure_real_singleton, expectedFingerprint_twoPointHalf ht ε hε₀ hε₁ 0]; simp
  have hrealt_1 : (marginalMeasure t π₁).real {t} = 1 / 2 + ε := by
    rw [marginalMeasure_real_singleton, expectedFingerprint_twoPointHalf ht ε hε₀ hε₁ t]
    simp [h0t.symm]
  have hac : ∀ x ∈ S, marginalMeasure t π₀ {x} = 0 → marginalMeasure t π₁ {x} = 0 := by
    intro x hx hzero
    have hreal : (marginalMeasure t π₀).real {x} = 0 := by simp [Measure.real, hzero]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> linarith
  have hfin : chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞ := by
    rw [chiSqDiv_eq_ofReal_sum_of_support (hS_null ε hε₀ hε₁) (hS_null 0 (by norm_num)
      (by norm_num)) hac]
    exact ENNReal.ofReal_ne_top
  refine ⟨hfin, ?_⟩
  have hadd := chiSqDiv_toReal_add_one_eq_sum_of_support (hS_null ε hε₀ hε₁)
    (hS_null 0 (by norm_num) (by norm_num)) hac
  have hsum : ∑ x ∈ S, (marginalMeasure t π₁).real {x} ^ 2 / (marginalMeasure t π₀).real {x} =
      1 + 4 * ε ^ 2 := by
    rw [show S = insert 0 {t} from rfl, Finset.sum_insert (by simp [h0t]),
      Finset.sum_singleton, hreal0, hrealt, hreal0_1, hrealt_1]; ring
  linarith

private lemma probTvDist_iidMarginalMeasure_lt_of_chiSqDiv_single {n t : ℕ} {α β : ℝ}
    (hαβ : α + β < 1) {π₀ π₁ : MixingDist}
    (hχfin : chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀) ≠ ∞)
    (hχlt : (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal <
      Real.log (1 + 4 * (1 - (α + β)) ^ 2) / (n : ℝ)) :
    probTvDist (iidMarginalMeasure n t π₀) (iidMarginalMeasure n t π₁) < 1 - (α + β) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, div_zero] at hχlt
    exact absurd ENNReal.toReal_nonneg (not_le.mpr hχlt)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨hfin_n, hadd_n⟩ := chiSqDiv_iidMarginalMeasure_add_one (n := n) hχfin
  have h1_lt : 1 + (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal ≤
      Real.exp (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal := by
    linarith [Real.add_one_le_exp
      (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal]
  have hpow : (1 + (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal) ^ n <
      1 + 4 * (1 - (α + β)) ^ 2 := by
    calc (1 + (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal) ^ n
        ≤ (Real.exp (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal) ^ n :=
          pow_le_pow_left₀ (by linarith [ENNReal.toReal_nonneg (a := chiSqDiv
            (marginalMeasure t π₁) (marginalMeasure t π₀))]) h1_lt n
      _ = Real.exp ((n : ℝ) *
            (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal) :=
          (Real.exp_nat_mul _ n).symm
      _ < Real.exp (Real.log (1 + 4 * (1 - (α + β)) ^ 2)) :=
          Real.exp_lt_exp.mpr ((lt_div_iff₀' hn_pos).mp hχlt)
      _ = 1 + 4 * (1 - (α + β)) ^ 2 := Real.exp_log (by positivity)
  have hχn_lt : (chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀)).toReal <
      4 * (1 - (α + β)) ^ 2 := by
    rw [add_comm 1 _] at hpow; linarith only [hpow, hadd_n]
  have hC : 0 < 1 - (α + β) := sub_pos.mpr hαβ
  have hsqrt : (1 / 2 : ℝ) * Real.sqrt
      (chiSqDiv (iidMarginalMeasure n t π₁) (iidMarginalMeasure n t π₀)).toReal <
      1 - (α + β) := by
    have hlt := Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hχn_lt
    have hrhs : Real.sqrt (4 * (1 - (α + β)) ^ 2) = 2 * (1 - (α + β)) := by
      rw [show 4 * (1 - (α + β)) ^ 2 = (2 * (1 - (α + β))) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    linarith
  rw [probTvDist_comm]
  exact (probTvDist_le_half_sqrt_chiSqDiv hfin_n).trans_lt hsqrt

/-- Large-$t$ global minimax lower bound `c / √n ≤ ε_*(n, t)` valid for all `n ≥ 1, t ≥ 1`
(`\label{lemma:global_minimax_rates}`, eqs. 1273–1292). -/
theorem globalCriticalSeparation_large_t_lb {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) :
    ∃ c > 0, ∀ (n t : ℕ), 1 ≤ n → 1 ≤ t →
      c / Real.sqrt n ≤ globalCriticalSeparation n t α β := by
  let C_α : ℝ := 1 - (α + β)
  have hC_pos : 0 < C_α := sub_pos.mpr hαβ
  let L : ℝ := Real.log (1 + 4 * C_α ^ 2)
  have hL_pos : 0 < L := Real.log_pos (by linarith [sq_pos_of_pos hC_pos])
  let c : ℝ := min (1 / 2) (Real.sqrt L / 4)
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  refine ⟨c, hc_pos, fun n t hn ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let ε : ℝ := c / Real.sqrt n
  have hε0 : 0 ≤ ε := by positivity
  have hε_half : ε ≤ 1 / 2 := (div_le_self hc_pos.le hsqrt_ge1).trans (min_le_left _ _)
  let π₀ := twoPointHalf 0 (by norm_num) (by norm_num)
  let π₁ := twoPointHalf ε (by linarith) hε_half
  obtain ⟨hfin, hchi⟩ := chiSqDiv_marginalMeasure_twoPointHalf ht (by linarith) hε_half
  have hchi_lt : (chiSqDiv (marginalMeasure t π₁) (marginalMeasure t π₀)).toReal < L / (n : ℝ) := by
    rw [hchi]
    have hc_sq : c ^ 2 ≤ L / 16 := by
      have h := pow_le_pow_left₀ hc_pos.le (min_le_right _ _) 2
      rw [div_pow, Real.sq_sqrt hL_pos.le] at h; linarith
    have h4 : 4 * ε ^ 2 ≤ L / (4 * (n : ℝ)) := by
      dsimp only [ε]; rw [div_pow, Real.sq_sqrt hn_pos.le]
      calc 4 * (c ^ 2 / (n : ℝ)) ≤ 4 * ((L / 16) / (n : ℝ)) := by gcongr
        _ = L / (4 * (n : ℝ)) := by ring
    exact h4.trans_lt (div_lt_div_of_pos_left hL_pos hn_pos (by linarith))
  have htv := probTvDist_iidMarginalMeasure_lt_of_chiSqDiv_single hαβ hfin hchi_lt
  have hloc := lecam_lb_prod (n := n) (t := t) hα hβ htv
  rw [w1Dist_twoPointHalf, sub_zero, abs_of_nonneg hε0] at hloc
  exact hloc.trans (localCriticalSeparation_le_globalCriticalSeparation hα hβ hαβ π₀)

/-- Small-$t$ global minimax lower bound `c / (t + 1) ≤ ε_*(n, t)` valid for all `n ≥ 1, t : ℕ`
(`\label{lemma:global_minimax_rates}`, eqs. 1238–1247). -/
theorem globalCriticalSeparation_small_t_lb {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) :
    ∃ c > 0, ∀ (n t : ℕ), 1 ≤ n →
      c / ((t : ℝ) + 1) ≤ globalCriticalSeparation n t α β := by
  refine ⟨1 / (18 * Real.pi), by positivity [Real.pi_pos], fun n t hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hC_pos : 0 < 1 - (α + β) := sub_pos.mpr hαβ
  obtain ⟨π₁, π₀, hmom, hw⟩ := moment_matching_distributions t
  have hmom0 : ∀ l ≤ t, unitMoment π₁ l = unitMoment π₀ l := fun l hl ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · simp
    · exact hmom l hl_pos hl
  have htv0 : probTvDist (marginalMeasure t π₀) (marginalMeasure t π₁) ≤ 0 := by
    rw [probTvDist_comm]
    have h := tvbound (p := 1 / 2) (by norm_num) (by norm_num) t π₁ π₀
    rwa [momentDist_eq_zero_of_unitMoment_eq t (1 / 2) hmom0, Real.sqrt_zero, zero_div] at h
  exact hw.trans (lecam_lb hα hβ hαβ (htv0.trans_lt (by positivity))).2

private lemma choose_le_pow_div_factorial_mul_pow {t L m : ℕ} (hm : L + 1 ≤ m) :
    (t.choose m : ℝ) ≤
      (t : ℝ) ^ m / (((L + 1).factorial : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (m - (L + 1))) := by
  have hnat : t.choose m * ((L + 1).factorial * (L + 1) ^ (m - (L + 1))) ≤ t ^ m := by
    calc t.choose m * ((L + 1).factorial * (L + 1) ^ (m - (L + 1)))
        ≤ t.choose m * m.factorial :=
          Nat.mul_le_mul_left _ (Nat.factorial_mul_pow_sub_le_factorial hm)
      _ = m.factorial * t.choose m := mul_comm _ _
      _ = t.descFactorial m := (Nat.descFactorial_eq_factorial_mul_choose t m).symm
      _ ≤ t ^ m := Nat.descFactorial_le_pow t m
  have hr : (t.choose m : ℝ) * (((L + 1).factorial : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (m - (L + 1))) ≤
      (t : ℝ) ^ m := by exact_mod_cast hnat
  have hden : 0 < ((L + 1).factorial : ℝ) * ((L + 1 : ℕ) : ℝ) ^ (m - (L + 1)) := by
    have hf : 0 < (L + 1).factorial := Nat.factorial_pos _
    have hk : (0 : ℝ) < (L + 1 : ℕ) := by positivity
    positivity
  exact (le_div_iff₀ hden).mpr hr

private lemma nat_pow_div_factorial_le_exp (k : ℕ) :
    ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact hle.trans hsum

private lemma sum_half_pow_le_two (N : ℕ) :
    ∑ d ∈ Finset.range N, (1 / 2 : ℝ) ^ d ≤ 2 := by
  have h : ∀ k : ℕ, ∑ d ∈ Finset.range k, (1 / 2 : ℝ) ^ d = 2 - 2 * (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h N]; linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ N by positivity]

private lemma sum_choose_mul_r_pow_le {t L : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hstep : (t : ℝ) * r / ((L : ℝ) + 1) ≤ 1 / 2) :
    ∑ m ∈ Finset.Icc (L + 1) t, (t.choose m : ℝ) * r ^ m ≤
      2 * (Real.exp 1 * (t : ℝ) * r / ((L : ℝ) + 1)) ^ (L + 1) := by
  by_cases hlt : t < L + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hlt
    let q : ℝ := (t : ℝ) * r / ((L : ℝ) + 1)
    have hq_nn : 0 ≤ q := by positivity
    have hpt : ∀ d : ℕ,
        (t.choose (L + 1 + d) : ℝ) * r ^ (L + 1 + d) ≤
          (Real.exp 1 * q) ^ (L + 1) * (1 / 2 : ℝ) ^ d := fun d ↦ by
      have hch := choose_le_pow_div_factorial_mul_pow (t := t) (Nat.le_add_right (L + 1) d)
      rw [Nat.add_sub_cancel_left] at hch
      have hL1 : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have hfac_pos : (0 : ℝ) < (L + 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hsplit : (t : ℝ) ^ (L + 1 + d) /
          (((L + 1).factorial : ℝ) * ((L + 1 : ℕ) : ℝ) ^ d) * r ^ (L + 1 + d) =
          ((((L + 1 : ℕ) : ℝ) ^ (L + 1)) / ((L + 1).factorial : ℝ)) *
            q ^ (L + 1) * q ^ d := by
        dsimp only [q]
        rw [show (t : ℝ) ^ (L + 1 + d) = (t : ℝ) ^ (L + 1) * (t : ℝ) ^ d from pow_add _ _ _,
          show r ^ (L + 1 + d) = r ^ (L + 1) * r ^ d from pow_add _ _ _, hL1,
          div_pow, div_pow, mul_pow, mul_pow]
        field_simp [hL1_pos.ne', hfac_pos.ne']
      have h1 := mul_le_mul_of_nonneg_right hch (pow_nonneg hr (L + 1 + d))
      have h2 : ((((L + 1 : ℕ) : ℝ) ^ (L + 1)) / ((L + 1).factorial : ℝ)) *
            q ^ (L + 1) * q ^ d ≤
          Real.exp ((L + 1 : ℕ) : ℝ) * q ^ (L + 1) * (1 / 2 : ℝ) ^ d :=
        mul_le_mul (mul_le_mul_of_nonneg_right (nat_pow_div_factorial_le_exp (L + 1))
            (pow_nonneg hq_nn _))
          (pow_le_pow_left₀ hq_nn hstep d) (pow_nonneg hq_nn d) (by positivity)
      have hexp_eq : Real.exp ((L + 1 : ℕ) : ℝ) * q ^ (L + 1) = (Real.exp 1 * q) ^ (L + 1) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one]
      exact (h1.trans_eq hsplit).trans (h2.trans_eq (by rw [hexp_eq]))
    have hIcc : Finset.Icc (L + 1) t = Finset.Ico (L + 1) (t + 1) := by ext; simp
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    calc ∑ d ∈ Finset.range (t + 1 - (L + 1)), (t.choose (L + 1 + d) : ℝ) * r ^ (L + 1 + d)
        ≤ ∑ d ∈ Finset.range (t + 1 - (L + 1)), (Real.exp 1 * q) ^ (L + 1) * (1 / 2 : ℝ) ^ d :=
          Finset.sum_le_sum fun d _ ↦ hpt d
      _ = (Real.exp 1 * q) ^ (L + 1) * ∑ d ∈ Finset.range (t + 1 - (L + 1)), (1 / 2 : ℝ) ^ d := by
          rw [← Finset.mul_sum]
      _ ≤ (Real.exp 1 * q) ^ (L + 1) * 2 :=
          mul_le_mul_of_nonneg_left (sum_half_pow_le_two _) (by positivity)
      _ = 2 * (Real.exp 1 * (t : ℝ) * r / ((L : ℝ) + 1)) ^ (L + 1) := by dsimp only [q]; ring

private lemma momentDist_half_le_of_support_Icc {t L : ℕ} {δ : ℝ}
    {π₁ π₀ : MixingDist}
    (h1 : ∀ᵐ (p : unitInterval) ∂(π₁ : Measure unitInterval),
      (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ))
    (h0 : ∀ᵐ (p : unitInterval) ∂(π₀ : Measure unitInterval),
      (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ))
    (hmom : ∀ l : ℕ, 1 ≤ l → l ≤ L → unitMoment π₁ l = unitMoment π₀ l)
    (hstep : (t : ℝ) * (4 * δ ^ 2) / ((L : ℝ) + 1) ≤ 1 / 2) :
    momentDist t (1 / 2) π₁ π₀ ≤
      8 * (4 * Real.exp 1 * (t : ℝ) * δ ^ 2 / ((L : ℝ) + 1)) ^ (L + 1) := by
  have hzero : ∀ m ∈ Finset.Icc 1 t, m ≤ L →
      centeredMoment π₁ (1 / 2) m = centeredMoment π₀ (1 / 2) m := fun m _ hmL ↦ by
    rw [centeredMoment_eq_sum_unitMoment, centeredMoment_eq_sum_unitMoment]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkL : k ≤ L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hmL
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · rw [hmom k hk_pos hkL]
  have hcm_bd (π : MixingDist)
      (hsupp : ∀ᵐ (p : unitInterval) ∂(π : Measure unitInterval),
        (p : ℝ) ∈ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) (m : ℕ) :
      |centeredMoment π (1 / 2) m| ≤ δ ^ m := by
    have hint : Integrable (fun p : unitInterval ↦ ((p : ℝ) - 1 / 2) ^ m)
        (π : Measure unitInterval) := integrable_continuous_mixing π (by fun_prop)
    have hae : ∀ᵐ (p : unitInterval) ∂(π : Measure unitInterval),
        |((p : ℝ) - 1 / 2) ^ m| ≤ δ ^ m := by
      filter_upwards [hsupp] with p hp
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩) m
    calc |centeredMoment π (1 / 2) m|
        ≤ ∫ p : unitInterval, |((p : ℝ) - 1 / 2) ^ m| ∂(π : Measure unitInterval) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : unitInterval, δ ^ m ∂(π : Measure unitInterval) :=
          integral_mono_ae hint.abs (integrable_const _) hae
      _ = δ ^ m := by simp
  have hmu : muVal (1 / 2 : ℝ) = 1 / 4 := by norm_num [muVal_apply]
  have hterm_le (m : ℕ) :
      (t.choose m : ℝ) * (centeredMoment π₁ (1 / 2) m - centeredMoment π₀ (1 / 2) m) ^ 2 /
          muVal (1 / 2) ^ m ≤ 4 * ((t.choose m : ℝ) * (4 * δ ^ 2) ^ m) := by
    have hdiff : |centeredMoment π₁ (1 / 2) m - centeredMoment π₀ (1 / 2) m| ≤ 2 * δ ^ m :=
      (abs_sub _ _).trans (by linarith [hcm_bd π₁ h1 m, hcm_bd π₀ h0 m])
    have hsq : (centeredMoment π₁ (1 / 2) m - centeredMoment π₀ (1 / 2) m) ^ 2 ≤
        4 * (δ ^ 2) ^ m := by
      calc (centeredMoment π₁ (1 / 2) m - centeredMoment π₀ (1 / 2) m) ^ 2
          = |centeredMoment π₁ (1 / 2) m - centeredMoment π₀ (1 / 2) m| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * δ ^ m) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        _ = 4 * (δ ^ 2) ^ m := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2]; norm_num
    rw [hmu, show (1 / 4 : ℝ) ^ m = ((4 : ℝ) ^ m)⁻¹ by rw [one_div, inv_pow], div_inv_eq_mul]
    calc (t.choose m : ℝ) * (centeredMoment π₁ (1 / 2) m - centeredMoment π₀ (1 / 2) m) ^ 2 *
          (4 : ℝ) ^ m
        ≤ (t.choose m : ℝ) * (4 * (δ ^ 2) ^ m) * (4 : ℝ) ^ m := by gcongr
      _ = 4 * ((t.choose m : ℝ) * (4 * δ ^ 2) ^ m) := by rw [mul_pow]; ring
  have hsplit : momentDist t (1 / 2) π₁ π₀ ≤
      ∑ m ∈ Finset.Icc (L + 1) t, 4 * ((t.choose m : ℝ) * (4 * δ ^ 2) ^ m) := by
    rw [momentDist_def]
    calc ∑ m ∈ Finset.Icc 1 t,
          (t.choose m : ℝ) * (centeredMoment π₁ (1 / 2) m - centeredMoment π₀ (1 / 2) m) ^ 2 /
            muVal (1 / 2) ^ m
        = ∑ m ∈ (Finset.Icc 1 t).filter (L + 1 ≤ ·),
            (t.choose m : ℝ) * (centeredMoment π₁ (1 / 2) m - centeredMoment π₀ (1 / 2) m) ^ 2 /
              muVal (1 / 2) ^ m := by
          symm; refine Finset.sum_filter_of_ne fun m hm hnot ↦ ?_
          by_contra hm_lt
          have hmL : m ≤ L := by omega
          apply hnot
          rw [hzero m hm hmL, sub_self]; simp
      _ ≤ ∑ m ∈ Finset.Icc (L + 1) t,
            (t.choose m : ℝ) * (centeredMoment π₁ (1 / 2) m - centeredMoment π₀ (1 / 2) m) ^ 2 /
              muVal (1 / 2) ^ m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by positivity)
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact ⟨hm.2, hm.1.2⟩
      _ ≤ ∑ m ∈ Finset.Icc (L + 1) t, 4 * ((t.choose m : ℝ) * (4 * δ ^ 2) ^ m) :=
          Finset.sum_le_sum fun m _ ↦ hterm_le m
  rw [← Finset.mul_sum] at hsplit
  have hsum := sum_choose_mul_r_pow_le (t := t) (L := L) (r := 4 * δ ^ 2) (by positivity) hstep
  exact hsplit.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring_nf))

/-- Medium-$t$ global minimax lower bound `c / √(t log n) ≤ ε_*(n, t)` valid for all
`n ≥ 2` and `3 log n ≤ t` (`\label{lemma:global_minimax_rates}`, eqs. 1249–1271). -/
theorem globalCriticalSeparation_medium_t_lb {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαβ : α + β < 1) :
    ∃ c > 0, ∀ (n t : ℕ), 2 ≤ n → 3 * Real.log n ≤ (t : ℝ) →
      c / Real.sqrt ((t : ℝ) * Real.log n) ≤ globalCriticalSeparation n t α β := by
  let C_α : ℝ := 1 - (α + β)
  have hC_pos : 0 < C_α := sub_pos.mpr hαβ
  have hC_le1 : C_α ≤ 1 := by dsimp only [C_α]; linarith
  let c : ℝ := Real.sqrt C_α / (36 * Real.sqrt 6 * Real.pi * Real.exp 1)
  have hc_pos : 0 < c := by positivity [Real.pi_pos]
  refine ⟨c, hc_pos, fun n t hn ht ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2_lt_3log2 : (2 : ℝ) < 3 * Real.log 2 := by
    have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul, mul_one]
      calc Real.exp 1 ^ 2 < 2.7182818286 ^ 2 :=
            pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
        _ < (2 : ℝ) ^ 3 := by norm_num
    rw [← Real.exp_lt_exp, show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 3) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
    exact hexp2
  have h2_lt_3logn : (2 : ℝ) < 3 * Real.log n :=
    lt_of_lt_of_le h2_lt_3log2 (by linarith [Real.log_le_log (by norm_num) hn2])
  have hlog_pos : 0 < Real.log n := by linarith
  have ht_pos : (0 : ℝ) < t := by linarith
  let L : ℕ := Nat.ceil (3 * Real.log n)
  have hL_ge3 : 3 ≤ L := by exact_mod_cast h2_lt_3logn.trans_le (Nat.le_ceil _)
  have hL1_ge4 : 4 ≤ L + 1 := by omega
  have hL1_le_2t : (L : ℝ) + 1 ≤ 2 * (t : ℝ) := by
    have h1 : (L : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.ceil_le.mpr ht
    linarith [show (1 : ℝ) ≤ t by linarith]
  have hL1_lt_6logn : (L : ℝ) + 1 < 6 * Real.log n := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * Real.log n)]
  let δ : ℝ := (Real.sqrt C_α / (4 * Real.exp 1)) * Real.sqrt (((L : ℝ) + 1) / (t : ℝ))
  have hδ0 : 0 ≤ δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    have hsr_le2 : Real.sqrt (((L : ℝ) + 1) / (t : ℝ)) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ ht_pos).mpr (by linarith))
    have hC1 : Real.sqrt C_α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hC_le1
    have hcoef : Real.sqrt C_α / (4 * Real.exp 1) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith [Real.exp_one_gt_two]
    calc δ ≤ (1 / 8) * 2 := mul_le_mul hcoef hsr_le2 (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hδ_sq : δ ^ 2 = C_α * ((L : ℝ) + 1) / (16 * (Real.exp 1) ^ 2 * (t : ℝ)) := by
    dsimp only [δ]
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hC_pos.le,
      Real.sq_sqrt (div_nonneg (by positivity) ht_pos.le), show (4 : ℝ) ^ 2 = 16 by norm_num]
    ring
  have hL1_ne : (L : ℝ) + 1 ≠ 0 := by positivity
  have hq_eq : 4 * Real.exp 1 * (t : ℝ) * δ ^ 2 / ((L : ℝ) + 1) = C_α / (4 * Real.exp 1) := by
    rw [hδ_sq]; field_simp [(Real.exp_pos 1).ne', ht_pos.ne', hL1_ne]; ring
  have hstep : (t : ℝ) * (4 * δ ^ 2) / ((L : ℝ) + 1) ≤ 1 / 2 := by
    have heq : (t : ℝ) * (4 * δ ^ 2) / ((L : ℝ) + 1) = C_α / (4 * (Real.exp 1) ^ 2) := by
      rw [hδ_sq]; field_simp [(Real.exp_pos 1).ne', ht_pos.ne', hL1_ne]; ring
    rw [heq, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_one_gt_two]
  obtain ⟨π₁, π₀, h1, h0, hmom, hw⟩ := w1_max_distance hδ0 hδhalf L
  have hmd : momentDist t (1 / 2) π₁ π₀ ≤ 8 * (C_α / (4 * Real.exp 1)) ^ (L + 1) := by
    simpa [hq_eq] using momentDist_half_le_of_support_Icc h1 h0 hmom hstep
  have htv_sq : probTvDist (marginalMeasure t π₀) (marginalMeasure t π₁) ^ 2 ≤
      2 * (C_α / (4 * Real.exp 1)) ^ (L + 1) := by
    rw [probTvDist_comm]
    have hsq := pow_le_pow_left₀ (probTvDist_nonneg _ _)
      (tvbound (p := 1 / 2) (by norm_num) (by norm_num) t π₁ π₀) 2
    rw [div_pow, Real.sq_sqrt (momentDist_nonneg t (by norm_num) (by norm_num) π₁ π₀)] at hsq
    linarith
  have hC4_pow : (C_α / 4) ^ (L + 1) ≤ C_α ^ 2 / 256 := by
    have hpow : (C_α / 4) ^ (L + 1) ≤ (C_α / 4) ^ 4 :=
      pow_le_pow_of_le_one (by positivity) (by linarith) hL1_ge4
    have hsq : C_α ^ 2 ≤ 1 := pow_le_one₀ hC_pos.le hC_le1
    have hc4 : C_α ^ 4 ≤ C_α ^ 2 := by nlinarith [sq_nonneg C_α]
    calc (C_α / 4) ^ (L + 1) ≤ (C_α / 4) ^ 4 := hpow
      _ = C_α ^ 4 / 256 := by ring
      _ ≤ C_α ^ 2 / 256 := by gcongr
  have hexp_pow : (Real.exp 1)⁻¹ ^ (L + 1) ≤ 1 / (n : ℝ) ^ 2 := by
    have hL1_ge : 3 * Real.log n ≤ (L : ℝ) + 1 := by linarith [Nat.le_ceil (3 * Real.log n)]
    have hpow_eq : (Real.exp 1)⁻¹ ^ (L + 1) = Real.exp (-((L + 1 : ℕ) : ℝ)) := by
      rw [← Real.exp_neg 1, ← Real.exp_nat_mul, mul_neg_one]
    have hexp_le : Real.exp (-((L + 1 : ℕ) : ℝ)) ≤ Real.exp (-(3 * Real.log n)) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    have hn3 : Real.exp (-(3 * Real.log n)) = 1 / (n : ℝ) ^ 3 := by
      rw [show -(3 * Real.log n) = (-3 : ℝ) * Real.log n by ring, mul_comm,
        ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < n), Real.rpow_neg (by positivity),
        one_div]
      norm_cast
    calc (Real.exp 1)⁻¹ ^ (L + 1) = Real.exp (-((L + 1 : ℕ) : ℝ)) := hpow_eq
      _ ≤ Real.exp (-(3 * Real.log n)) := hexp_le
      _ = 1 / (n : ℝ) ^ 3 := hn3
      _ ≤ 1 / (n : ℝ) ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htv_sq_lt : probTvDist (marginalMeasure t π₀) (marginalMeasure t π₁) ^ 2 <
      (C_α / (2 * (n : ℝ))) ^ 2 := by
    have hsplit : (C_α / (4 * Real.exp 1)) ^ (L + 1) =
        (C_α / 4) ^ (L + 1) * (Real.exp 1)⁻¹ ^ (L + 1) := by rw [← mul_pow]; congr 1; ring
    have hmul : 2 * (C_α / (4 * Real.exp 1)) ^ (L + 1) ≤ C_α ^ 2 / (128 * (n : ℝ) ^ 2) := by
      rw [hsplit]
      calc 2 * ((C_α / 4) ^ (L + 1) * (Real.exp 1)⁻¹ ^ (L + 1))
          ≤ 2 * ((C_α ^ 2 / 256) * (1 / (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hC4_pow hexp_pow (by positivity) (by positivity))
              (by norm_num)
        _ = C_α ^ 2 / (128 * (n : ℝ) ^ 2) := by ring
    have hlt_sq : C_α ^ 2 / (128 * (n : ℝ) ^ 2) < (C_α / (2 * (n : ℝ))) ^ 2 := by
      rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact div_lt_div_of_pos_left (sq_pos_of_pos hC_pos) (by positivity) (by nlinarith)
    exact (htv_sq.trans hmul).trans_lt hlt_sq
  have htv_lt : probTvDist (marginalMeasure t π₀) (marginalMeasure t π₁) <
      (1 - (α + β)) / (2 * (n : ℝ)) := by
    have h := lt_of_pow_lt_pow_left₀ 2 (by positivity) htv_sq_lt
    simpa [C_α] using h
  have hw_lb : c / Real.sqrt ((t : ℝ) * Real.log n) ≤ w1Dist π₁ π₀ := by
    have h1 : δ / (9 * Real.pi * ((L : ℝ) + 1)) =
        (Real.sqrt C_α / (36 * Real.pi * Real.exp 1)) / Real.sqrt ((t : ℝ) * ((L : ℝ) + 1)) := by
      have hsr_L : Real.sqrt ((L : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsr_t : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hdiv : Real.sqrt ((L : ℝ) + 1) / ((L : ℝ) + 1) = 1 / Real.sqrt ((L : ℝ) + 1) := by
        rw [div_eq_div_iff hL1_ne hsr_L, one_mul]
        exact Real.mul_self_sqrt (by positivity)
      dsimp only [δ]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul ht_pos.le]
      calc (Real.sqrt C_α / (4 * Real.exp 1) * (Real.sqrt ((L : ℝ) + 1) / Real.sqrt t)) /
              (9 * Real.pi * ((L : ℝ) + 1))
          = (Real.sqrt C_α / (36 * Real.pi * Real.exp 1 * Real.sqrt t)) *
              (Real.sqrt ((L : ℝ) + 1) / ((L : ℝ) + 1)) := by
            field_simp [hsr_t, hL1_ne, Real.pi_pos.ne', (Real.exp_pos 1).ne']; ring
        _ = (Real.sqrt C_α / (36 * Real.pi * Real.exp 1 * Real.sqrt t)) *
              (1 / Real.sqrt ((L : ℝ) + 1)) := by rw [hdiv]
        _ = (Real.sqrt C_α / (36 * Real.pi * Real.exp 1)) /
              (Real.sqrt t * Real.sqrt ((L : ℝ) + 1)) := by
            field_simp [hsr_L, hsr_t, Real.pi_pos.ne', (Real.exp_pos 1).ne']
    have h2 : Real.sqrt ((t : ℝ) * ((L : ℝ) + 1)) ≤
        Real.sqrt 6 * Real.sqrt ((t : ℝ) * Real.log n) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith [hL1_lt_6logn, ht_pos])
    have h3 : c / Real.sqrt ((t : ℝ) * Real.log n) ≤
        (Real.sqrt C_α / (36 * Real.pi * Real.exp 1)) / Real.sqrt ((t : ℝ) * ((L : ℝ) + 1)) := by
      calc c / Real.sqrt ((t : ℝ) * Real.log n)
          = (Real.sqrt C_α / (36 * Real.pi * Real.exp 1)) /
              (Real.sqrt 6 * Real.sqrt ((t : ℝ) * Real.log n)) := by dsimp only [c]; ring
        _ ≤ (Real.sqrt C_α / (36 * Real.pi * Real.exp 1)) /
              Real.sqrt ((t : ℝ) * ((L : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by positivity [Real.pi_pos]) (by positivity) h2
    exact h3.trans (h1.symm.trans_le hw)
  exact hw_lb.trans (lecam_lb hα hβ hαβ htv_lt).2

/-- Global minimax lower bound (`\label{lemma:global_minimax_rates}`, eq. 386): for all `n ≥ 2`
and `t ≥ 1`,
`c * max (1 / t) (max (1 / √(t log n)) (1 / √n)) ≤ globalCriticalSeparation n t α β`. -/
theorem global_minimax_rates {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β < 1) :
    ∃ c > 0, ∀ (n t : ℕ), 2 ≤ n → 1 ≤ t →
      c * max (1 / (t : ℝ)) (max (1 / Real.sqrt ((t : ℝ) * Real.log n)) (1 / Real.sqrt n)) ≤
        globalCriticalSeparation n t α β := by
  obtain ⟨c_L, hcL, hL⟩ := globalCriticalSeparation_large_t_lb hα hβ hαβ
  obtain ⟨c_S, hcS, hS⟩ := globalCriticalSeparation_small_t_lb hα hβ hαβ
  obtain ⟨c_M, hcM, hM⟩ := globalCriticalSeparation_medium_t_lb hα hβ hαβ
  let c : ℝ := min c_L (min (c_S / 2) (min (c_S / (2 * Real.sqrt 3)) c_M))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun n t hn ht ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hb_t : c * (1 / (t : ℝ)) ≤ globalCriticalSeparation n t α β := by
    have hc1 : c ≤ c_S / 2 := (min_le_right _ _).trans (min_le_left _ _)
    calc c * (1 / (t : ℝ)) ≤ (c_S / 2) * (1 / (t : ℝ)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = c_S / (2 * (t : ℝ)) := by ring
      _ ≤ c_S / ((t : ℝ) + 1) := div_le_div_of_nonneg_left hcS.le (by linarith) (by linarith)
      _ ≤ globalCriticalSeparation n t α β := hS n t hn1
  have hb_n : c * (1 / Real.sqrt n) ≤ globalCriticalSeparation n t α β := by
    calc c * (1 / Real.sqrt n) ≤ c_L * (1 / Real.sqrt n) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = c_L / Real.sqrt n := by ring
      _ ≤ globalCriticalSeparation n t α β := hL n t hn1 ht
  have hb_med : c * (1 / Real.sqrt ((t : ℝ) * Real.log n)) ≤
      globalCriticalSeparation n t α β := by
    by_cases hreg : 3 * Real.log n ≤ (t : ℝ)
    · have hc3 : c ≤ c_M := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc c * (1 / Real.sqrt ((t : ℝ) * Real.log n))
          ≤ c_M * (1 / Real.sqrt ((t : ℝ) * Real.log n)) :=
            mul_le_mul_of_nonneg_right hc3 (by positivity)
        _ = c_M / Real.sqrt ((t : ℝ) * Real.log n) := by ring
        _ ≤ globalCriticalSeparation n t α β := hM n t hn hreg
    · push Not at hreg
      have hdom : 1 / Real.sqrt ((t : ℝ) * Real.log n) ≤ Real.sqrt 3 / (t : ℝ) := by
        have h1 : (t : ℝ) ^ 2 / 3 ≤ (t : ℝ) * Real.log n := by nlinarith
        have h2 : (t : ℝ) / Real.sqrt 3 ≤ Real.sqrt ((t : ℝ) * Real.log n) := by
          calc (t : ℝ) / Real.sqrt 3 = Real.sqrt ((t : ℝ) ^ 2) / Real.sqrt 3 := by
                rw [Real.sqrt_sq (by linarith)]
            _ = Real.sqrt ((t : ℝ) ^ 2 / 3) := (Real.sqrt_div (by positivity) 3).symm
            _ ≤ Real.sqrt ((t : ℝ) * Real.log n) := Real.sqrt_le_sqrt h1
        exact (one_div_le_one_div_of_le (by positivity) h2).trans_eq (by rw [one_div_div])
      have hc2 : c ≤ c_S / (2 * Real.sqrt 3) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hsr3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
      calc c * (1 / Real.sqrt ((t : ℝ) * Real.log n))
          ≤ (c_S / (2 * Real.sqrt 3)) * (Real.sqrt 3 / (t : ℝ)) :=
            mul_le_mul hc2 hdom (by positivity) (by positivity)
        _ = c_S / (2 * (t : ℝ)) := by field_simp [hsr3]
        _ ≤ c_S / ((t : ℝ) + 1) := div_le_div_of_nonneg_left hcS.le (by linarith) (by linarith)
        _ ≤ globalCriticalSeparation n t α β := hS n t hn1
  rw [mul_max_of_nonneg _ _ hc_pos.le, mul_max_of_nonneg _ _ hc_pos.le]
  exact max_le hb_t (max_le hb_med hb_n)

end GlobalMinimaxLowerBounds

end

end Papers.arxiv_2504_13977
