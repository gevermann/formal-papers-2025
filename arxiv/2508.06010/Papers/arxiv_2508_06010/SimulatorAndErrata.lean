module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, Angel Piotrowski, Ian
   Anderson, "Valuation Measure of the Stock Market using Stochastic Volatility and Stock
   Earnings", arXiv:2508.06010 (v1), https://arxiv.org/abs/2508.06010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_06010.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Valuation Measure OLS Equivalence, Financial Simulator Formulas, and Source Discrepancies

Algebraic equivalence between the first-order autoregressive dynamics of the detrended valuation
measure $H(t)$ and its ordinary least squares regression form (`eq:bubble-ar`–`eq:bubble-result`),
positivity and normalization of the multivariate product Gaussian kernel density estimator
(`eq:sigma-KDE`), closed-form geometric summation for sub-annual contributions and withdrawals,
and explicit counterexamples for two algebraic slips in `simulator.tex` (`eq:w-e` and `eq:AS`).

## Main declarations

* `Papers.arxiv_2508_06010.bubbleArParamsOfOls`: transformation $(b, c, h) = (1 - \gamma,
  \beta / \gamma, (\alpha - \beta / \gamma) / \gamma)$ recovering the AR(1) and linear trend
  parameters from OLS regression coefficients.
* `Papers.arxiv_2508_06010.bubble_ar_iff_ols_regression`,
  `Papers.arxiv_2508_06010.bubble_ols_regression_of_ar_def`: algebraic equivalence between the
  mean-reverting AR(1) equation for $H(t)$ and the OLS regression equation for
  $Q(t) - \overline{G}(t)$.
* `Papers.arxiv_2508_06010.sum_avgEarningsGrowth_eq`,
  `Papers.arxiv_2508_06010.valuationMeasure_eq_sum_sub_sub_log_zero`: exact telescoping identity
  for $\overline{G}(s)$ and representation of $H(t)$ via cumulative $Q(s) - \overline{G}(s)$.
* `Papers.arxiv_2508_06010.silvermanBandwidth_pos`,
  `Papers.arxiv_2508_06010.multivariateProductGaussianKDE_nonneg`,
  `Papers.arxiv_2508_06010.integral_multivariateProductGaussianKDE_eq_one`: positivity and
  unit-integral density property of the multivariate product Gaussian KDE.
* `Papers.arxiv_2508_06010.frequentContributionValue_eq_closed_form`,
  `Papers.arxiv_2508_06010.frequentContributionValue_zero_return`: closed-form exponential
  compounding formula for regular sub-annual contributions or withdrawals.
* `Papers.arxiv_2508_06010.erratum_eq_AS_counterexample`,
  `Papers.arxiv_2508_06010.erratum_eq_w_e_counterexample`: explicit counterexamples for
  equations `(6.13)` and `(5.3)` in `simulator.tex` (with the valid bound
  `abs_avgEarningsGrowth_le_sum` proved in `LogMoment.lean`).

## Source correspondence

* Section 5.1 (`eq:w-e`, `simulator.tex:334-336`): `sum_avgEarningsGrowth_eq`,
  `valuationMeasure_eq_sum_sub_sub_log_zero`, `erratum_eq_w_e_counterexample`
* Section 5.1 (`eq:bubble-ar`–`eq:bubble-result`, `simulator.tex:344-380`):
  `bubbleArParamsOfOls`, `bubble_ar_iff_ols_regression`, `bubble_ols_regression_of_ar_def`
* Section 6.5 (`eq:AS`, `simulator.tex:739-743`): `erratum_eq_AS_counterexample`
* Section 7.2 (`eq:sigma-KDE`, `simulator.tex:850-860`): `silvermanBandwidth_pos`,
  `multivariateProductGaussianKDE_nonneg`, `integral_multivariateProductGaussianKDE_eq_one`
* Section 7.4 (`simulator.tex:896-901`): `frequentContributionValue_eq_closed_form`,
  `frequentContributionValue_zero_return`

## Formalization Notes

* Equation `(5.3)` (`eq:w-e`, `simulator.tex:335`) subtracts $\ln E(0)$ instead of
  $\ln \overline{E}(0)$; disproved at $L = 2, t = 1$ by `erratum_eq_w_e_counterexample`.
* Equation `(6.13)` (`eq:AS`, `simulator.tex:742`) includes a spurious factor $1/L$ in
  $|\overline{G}(t)| \le \frac{1}{L} \sum_{k=0}^{L-1} |G(t-k)|$; disproved at $L = 2, t = 0$ by
  `erratum_eq_AS_counterexample`, with the valid bound proved in
  `LogMoment.abs_avgEarningsGrowth_le_sum`.
-/

@[expose] public section

open MeasureTheory Filter Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2508_06010

/-! ### OLS-to-AR(1) equivalence for the valuation measure (Section 5.1) -/

/-- Parameter map $(b, c, h) = (1 - \gamma, \beta / \gamma, (\alpha - \beta / \gamma) / \gamma)$
recovering the autoregressive slope $b$, linear trend $c$, and long-run mean $h$ of the valuation
measure from the OLS regression coefficients $(\alpha, \beta, \gamma)$. -/
noncomputable def bubbleArParamsOfOls (α β γ : ℝ) : ℝ × ℝ × ℝ :=
  (1 - γ, β / γ, (α - β / γ) / γ)

/-- Definitional unfolding of `bubbleArParamsOfOls`. -/
lemma bubbleArParamsOfOls_def :
    bubbleArParamsOfOls = fun α β γ ↦ (1 - γ, β / γ, (α - β / γ) / γ) := rfl

/-- Evaluation of `bubbleArParamsOfOls`. -/
@[simp, grind =]
lemma bubbleArParamsOfOls_apply (α β γ : ℝ) :
    bubbleArParamsOfOls α β γ = (1 - γ, β / γ, (α - β / γ) / γ) := rfl

/-- Telescoping sum of trailing averaged log-earnings growth over $s = 1, \dots, t$:
$\sum_{s=1}^t \overline{G}(s) = \ln \overline{E}(t) - \ln \overline{E}(0)$. -/
theorem sum_avgEarningsGrowth_eq (L : ℕ) (E : ℤ → ℝ) (t : ℕ) :
    (∑ s ∈ Finset.range t, avgEarningsGrowth L E ((s : ℤ) + 1)) =
      Real.log (trailingAvgEarnings L E (t : ℤ)) - Real.log (trailingAvgEarnings L E 0) := by
  have hterm : ∀ s : ℕ,
      avgEarningsGrowth L E ((s : ℤ) + 1) =
        Real.log (trailingAvgEarnings L E (((s + 1 : ℕ) : ℤ))) -
          Real.log (trailingAvgEarnings L E (s : ℤ)) := by
    intro s
    rw [avgEarningsGrowth_apply]
    push_cast
    ring_nf
  simp_rw [hterm]
  rw [Finset.sum_range_sub (fun s : ℕ ↦ Real.log (trailingAvgEarnings L E (s : ℤ)))]
  simp

/-- Representation of the detrended valuation measure $H(t)$ in terms of cumulative increments
$Q(s) - \overline{G}(s)$ and the initial log trailing average earnings $\ln \overline{E}(0)$:
$H(t) = \sum_{s=1}^t (Q(s) - \overline{G}(s)) - c t - \ln \overline{E}(0)$. -/
theorem valuationMeasure_eq_sum_sub_sub_log_zero (L : ℕ) (c : ℝ) (Q E : ℤ → ℝ) (t : ℕ) :
    valuationMeasure L c Q E t =
      (∑ s ∈ Finset.range t, (Q ((s : ℤ) + 1) - avgEarningsGrowth L E ((s : ℤ) + 1))) -
        c * (t : ℝ) - Real.log (trailingAvgEarnings L E 0) := by
  rw [valuationMeasure_apply, Finset.sum_sub_distrib, sum_avgEarningsGrowth_eq]
  ring

/-- Algebraic equivalence between the AR(1) recursion $H(t) - h = b(H(t-1) - h) + U(t)$ for the
detrended partial-sum process $H(k) = \sum_{s=1}^k (Q(s) - \overline{G}(s)) - c k$ and the
ordinary linear regression equation
$Q(t) - \overline{G}(t) = \alpha + \beta(t - 1) - \gamma \sum_{s=1}^{t-1}(Q(s) - \overline{G}(s))
+ U(t)$ under $(b, c, h) = (1 - \gamma, \beta / \gamma, (\alpha - \beta / \gamma) / \gamma)$
for $\gamma \ne 0$ and $t \ge 1$. -/
theorem bubble_ar_iff_ols_regression {α β γ : ℝ} (hγ : γ ≠ 0)
    (Q GBar : ℤ → ℝ) {t : ℕ} (ht : 1 ≤ t) (U : ℝ) :
    let b := (bubbleArParamsOfOls α β γ).1
    let c := (bubbleArParamsOfOls α β γ).2.1
    let h := (bubbleArParamsOfOls α β γ).2.2
    let H : ℕ → ℝ := fun k ↦
      (∑ s ∈ Finset.range k, (Q ((s : ℤ) + 1) - GBar ((s : ℤ) + 1))) - c * (k : ℝ)
    H t - h = b * (H (t - 1) - h) + U ↔
      Q (t : ℤ) - GBar (t : ℤ) =
        α + β * ((t : ℝ) - 1) -
          γ * (∑ s ∈ Finset.range (t - 1), (Q ((s : ℤ) + 1) - GBar ((s : ℤ) + 1))) + U := by
  dsimp only [bubbleArParamsOfOls_apply]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm_sub, Finset.sum_range_succ]
  set S : ℝ := ∑ s ∈ Finset.range m, (Q ((s : ℤ) + 1) - GBar ((s : ℤ) + 1))
  set d : ℝ := Q ((m + 1 : ℕ) : ℤ) - GBar ((m + 1 : ℕ) : ℤ)
  have hd : Q ((m : ℤ) + 1) - GBar ((m : ℤ) + 1) = d := by
    dsimp [d]
  rw [hd]
  have hcast : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by
    push_cast
    ring
  rw [hcast]
  have hident :
      (S + d - (β / γ) * ((m + 1 : ℕ) : ℝ) - (α - β / γ) / γ) -
          (1 - γ) * (S - (β / γ) * (m : ℝ) - (α - β / γ) / γ) =
        d + γ * S - α - β * (m : ℝ) := by
    push_cast
    field_simp [hγ]
    ring
  constructor
  · intro hAR
    have h1 :
        (S + d - (β / γ) * ((m + 1 : ℕ) : ℝ) - (α - β / γ) / γ) -
          (1 - γ) * (S - (β / γ) * (m : ℝ) - (α - β / γ) / γ) = U := by
      linarith
    rw [hident] at h1
    linarith
  · intro hOLS
    have h1 : d + γ * S - α - β * (m : ℝ) = U := by linarith
    rw [← hident] at h1
    linarith

/-- Direct form of the OLS regression identity when the innovation $U(t)$ is defined as the
AR(1) residual $(H(t) - h) - b(H(t - 1) - h)$. -/
theorem bubble_ols_regression_of_ar_def {α β γ : ℝ} (hγ : γ ≠ 0)
    (Q GBar : ℤ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let b := (bubbleArParamsOfOls α β γ).1
    let c := (bubbleArParamsOfOls α β γ).2.1
    let h := (bubbleArParamsOfOls α β γ).2.2
    let H : ℕ → ℝ := fun k ↦
      (∑ s ∈ Finset.range k, (Q ((s : ℤ) + 1) - GBar ((s : ℤ) + 1))) - c * (k : ℝ)
    let U := (H t - h) - b * (H (t - 1) - h)
    Q (t : ℤ) - GBar (t : ℤ) =
      α + β * ((t : ℝ) - 1) -
        γ * (∑ s ∈ Finset.range (t - 1), (Q ((s : ℤ) + 1) - GBar ((s : ℤ) + 1))) + U := by
  dsimp only
  refine (bubble_ar_iff_ols_regression hγ Q GBar ht _).mp ?_
  ring

/-! ### Multivariate product Gaussian kernel density estimation (Section 7.2) -/

/-- The modified Silverman rule-of-thumb bandwidth is strictly positive whenever the sample size
$N$, standard deviation $s$, and interquartile range $r$ are strictly positive. -/
theorem silvermanBandwidth_pos {d N : ℕ} (hN : 0 < N) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    0 < silvermanBandwidth d N s r := by
  rw [silvermanBandwidth_apply]
  refine mul_pos (mul_pos ?_ ?_) ?_
  · exact Real.rpow_pos_of_pos (by positivity) _
  · exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  · exact lt_min hs (div_pos hr (by norm_num))

/-- The multivariate diagonal-covariance product Gaussian kernel density estimator is everywhere
nonnegative. -/
theorem multivariateProductGaussianKDE_nonneg {N d : ℕ}
    (z : Fin N → Fin d → ℝ) (σ : Fin d → ℝ) (x : Fin d → ℝ) :
    0 ≤ multivariateProductGaussianKDE z σ x := by
  rw [multivariateProductGaussianKDE_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun k _ ↦ ?_)
  refine Finset.prod_nonneg fun i _ ↦ ?_
  exact ProbabilityTheory.gaussianPDFReal_nonneg _ _ _

/-- For positive sample size $N > 0$ and strictly positive coordinate bandwidths $\sigma_i > 0$,
the multivariate product Gaussian kernel density estimator integrates to $1$ over $\mathbb{R}^d$. -/
theorem integral_multivariateProductGaussianKDE_eq_one {N d : ℕ} (hN : 0 < N)
    (z : Fin N → Fin d → ℝ) {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i) :
    ∫ x : Fin d → ℝ, multivariateProductGaussianKDE z σ x = 1 := by
  simp_rw [multivariateProductGaussianKDE_apply]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
  · have hprod : ∀ k : Fin N,
        (∫ x : Fin d → ℝ, ∏ i : Fin d,
          ProbabilityTheory.gaussianPDFReal (z k i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ (x i)) = 1 := by
      intro k
      rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hv : (⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ : ℝ≥0) ≠ 0 := by
        intro hzero
        have hsq : (σ i) ^ 2 = 0 := congrArg NNReal.toReal hzero
        exact (ne_of_gt (sq_pos_of_pos (hσ i))) hsq
      exact ProbabilityTheory.integral_gaussianPDFReal_eq_one (z k i) hv
    simp_rw [hprod]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))
  · intro k _
    exact Integrable.fintype_prod fun i ↦
      ProbabilityTheory.integrable_gaussianPDFReal (z k i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩

/-! ### Sub-annual contributions and withdrawals geometric sum (Section 7.4) -/

/-- At zero annual return $r = 0$, the cumulative year-end value of $T \ge 1$ equal sub-annual
contributions or withdrawals totaling $w$ equals $w$. -/
theorem frequentContributionValue_zero_return (w : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    frequentContributionValue w 0 T = w := by
  rw [frequentContributionValue_apply]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      (1 + (0 : ℝ)) ^ ((1 : ℝ) - (t : ℝ) / (T : ℝ)) = 1 := by
    intro t _
    rw [add_zero, Real.one_rpow]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hcard : ((T + 1 - 1 : ℕ) : ℝ) = (T : ℝ) := by
    simp only [Nat.add_sub_cancel]
  rw [hcard]
  exact div_mul_cancel₀ w hT_ne

/-- Closed-form geometric summation identity for $T \ge 1$ equal sub-annual contributions or
withdrawals of total annual amount $w$ under constant exponential intra-year compounding at
annual arithmetic return $r > -1$, $r \ne 0$:
$\frac{w}{T} \sum_{t=1}^T (1 + r)^{1 - t/T} = \frac{w r}{T((1 + r)^{1/T} - 1)}$. -/
theorem frequentContributionValue_eq_closed_form {w r : ℝ} (hr_gt : -1 < r) (hr_ne : r ≠ 0)
    {T : ℕ} (hT : 1 ≤ T) :
    frequentContributionValue w r T =
      w * r / ((T : ℝ) * ((1 + r) ^ ((1 : ℝ) / (T : ℝ)) - 1)) := by
  rw [frequentContributionValue_apply]
  have h1r_pos : 0 < 1 + r := by linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_ne : (T : ℝ) ≠ 0 := ne_of_gt hT_pos
  set b : ℝ := (1 + r) ^ ((1 : ℝ) / (T : ℝ))
  have hb_pow : b ^ T = 1 + r := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1r_pos)]
    have hexp : (1 : ℝ) / (T : ℝ) * (T : ℝ) = 1 := one_div_mul_cancel hT_ne
    rw [hexp, Real.rpow_one]
  have hb_ne_one : b ≠ 1 := by
    intro hb1
    have hpow1 : b ^ T = 1 := by rw [hb1, one_pow]
    rw [hb_pow] at hpow1
    norm_num at hpow1
    exact hr_ne hpow1
  have hsum :
      (∑ t ∈ Finset.Icc 1 T, (1 + r) ^ ((1 : ℝ) - (t : ℝ) / (T : ℝ))) =
        ∑ s ∈ Finset.range T, b ^ s := by
    symm
    refine Finset.sum_bij (fun s _ ↦ T - s) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_range] at hs
      rw [Finset.mem_Icc]
      omega
    · intro s₁ hs₁ s₂ hs₂ h_eq
      rw [Finset.mem_range] at hs₁ hs₂
      omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      refine ⟨T - t, Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro s hs
      rw [Finset.mem_range] at hs
      have hcast : ((T - s : ℕ) : ℝ) = (T : ℝ) - (s : ℝ) := Nat.cast_sub (le_of_lt hs)
      rw [hcast]
      have hexp : (1 : ℝ) - ((T : ℝ) - (s : ℝ)) / (T : ℝ) = ((1 : ℝ) / (T : ℝ)) * (s : ℝ) := by
        field_simp [hT_ne]
        ring
      rw [hexp, Real.rpow_mul (le_of_lt h1r_pos), Real.rpow_natCast]
  rw [hsum]
  have hgeom : (∑ s ∈ Finset.range T, b ^ s) = r / (b - 1) := by
    have hmul := geom_sum_mul b T
    rw [hb_pow] at hmul
    have hb_sub_ne : b - 1 ≠ 0 := sub_ne_zero.mpr hb_ne_one
    apply mul_right_cancel₀ hb_sub_ne
    calc
      (∑ s ∈ Finset.range T, b ^ s) * (b - 1) = (1 + r) - 1 := hmul
      _ = r := by ring
      _ = r / (b - 1) * (b - 1) := (div_mul_cancel₀ r hb_sub_ne).symm
  rw [hgeom, div_mul_div_comm]

/-! ### Counterexamples for source discrepancies -/

/-- Counterexample refuting the spurious $1/L$ factor in the claimed inequality
$|\overline{G}(t)| \le \frac{1}{L} \sum_{k=0}^{L-1} |G(t - k)|$ for $L = 2$ and positive
earnings $E(s) = \exp(1)$ for $s \ge 0$, $E(s) = 1$ for $s < 0$. -/
theorem erratum_eq_AS_counterexample :
    let E : ℤ → ℝ := fun s ↦ if 0 ≤ s then Real.exp 1 else 1
    (∀ s, 0 < E s) ∧
      (2 : ℝ)⁻¹ * (|earningsGrowth E 0| + |earningsGrowth E (-1)|) <
        |avgEarningsGrowth 2 E 0| := by
  dsimp only
  refine ⟨fun s ↦ ?_, ?_⟩
  · split_ifs
    · exact Real.exp_pos 1
    · exact zero_lt_one
  · have hE0 : (if (0 : ℤ) ≤ 0 then Real.exp 1 else 1) = Real.exp 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h
    have hEm1 : (if (0 : ℤ) ≤ -1 then Real.exp 1 else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hEm2 : (if (0 : ℤ) ≤ -2 then Real.exp 1 else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hG0 : earningsGrowth (fun s ↦ if 0 ≤ s then Real.exp 1 else 1) 0 = 1 := by
      rw [earningsGrowth_apply]
      norm_num [hE0, hEm1]
    have hGm1 : earningsGrowth (fun s ↦ if 0 ≤ s then Real.exp 1 else 1) (-1) = 0 := by
      rw [earningsGrowth_apply]
      norm_num [hEm1, hEm2]
    have hEbar0 :
        trailingAvgEarnings 2 (fun s ↦ if 0 ≤ s then Real.exp 1 else 1) 0 =
          (Real.exp 1 + 1) / 2 := by
      rw [trailingAvgEarnings_apply, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [hE0, hEm1]
      ring
    have hEbarm1 :
        trailingAvgEarnings 2 (fun s ↦ if 0 ≤ s then Real.exp 1 else 1) (-1) = 1 := by
      rw [trailingAvgEarnings_apply, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [hEm1, hEm2]
    have hGbar0 :
        avgEarningsGrowth 2 (fun s ↦ if 0 ≤ s then Real.exp 1 else 1) 0 =
          Real.log ((Real.exp 1 + 1) / 2) := by
      rw [avgEarningsGrowth_apply]
      norm_num only [zero_sub]
      rw [hEbar0, hEbarm1, Real.log_one, sub_zero]
    rw [hG0, hGm1, hGbar0]
    norm_num
    have hexp_half_ne : Real.exp ((1 : ℝ) / 2) ≠ 1 := by
      rw [ne_eq, Real.exp_eq_one_iff]
      norm_num
    have hsq : 0 < (Real.exp ((1 : ℝ) / 2) - 1) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr hexp_half_ne)
    have hsq_expand :
        (Real.exp ((1 : ℝ) / 2) - 1) ^ 2 = Real.exp 1 - 2 * Real.exp ((1 : ℝ) / 2) + 1 := by
      have hmul : Real.exp ((1 : ℝ) / 2) * Real.exp ((1 : ℝ) / 2) = Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      linarith [sq (Real.exp ((1 : ℝ) / 2) - 1)]
    have hlt : Real.exp ((1 : ℝ) / 2) < (Real.exp 1 + 1) / 2 := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at hlog
    exact hlog.trans_le (le_abs_self _)

/-- Counterexample refuting the boundary term $-\ln E(0)$ in
$\ln W(t) - \ln \overline{E}(t) = \sum_{s=1}^t (Q(s) - \overline{G}(s)) - \ln E(0)$ at $L = 2$,
$t = 1$, $Q \equiv 0$, and positive earnings $E(-1) = 1$, $E(0) = 3$, $E(1) = 3$ (whereas the
corrected boundary term $-\ln \overline{E}(0)$ holds identically). -/
theorem erratum_eq_w_e_counterexample :
    let Q : ℤ → ℝ := fun _ ↦ 0
    let E : ℤ → ℝ := fun s ↦ if s = 0 ∨ s = 1 then 3 else 1
    (∀ s, 0 < E s) ∧
      Real.log (wealthProcess Q 1) - Real.log (trailingAvgEarnings 2 E 1) ≠
        Q 1 - avgEarningsGrowth 2 E 1 - Real.log (E 0) := by
  dsimp only
  refine ⟨fun s ↦ ?_, ?_⟩
  · split_ifs <;> norm_num
  · have hEm1 : (if (-1 : ℤ) = 0 ∨ (-1 : ℤ) = 1 then (3 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have hE0 : (if (0 : ℤ) = 0 ∨ (0 : ℤ) = 1 then (3 : ℝ) else 1) = 3 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h
    have hE1 : (if (1 : ℤ) = 0 ∨ (1 : ℤ) = 1 then (3 : ℝ) else 1) = 3 :=
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h
    have hW1 : wealthProcess (fun _ : ℤ ↦ (0 : ℝ)) 1 = 1 := by
      rw [wealthProcess_apply, Finset.sum_range_one]
      simp
    have hEbar0 :
        trailingAvgEarnings 2 (fun s ↦ if s = 0 ∨ s = 1 then (3 : ℝ) else 1) 0 = 2 := by
      rw [trailingAvgEarnings_apply, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [hE0, hEm1]
    have hEbar1 :
        trailingAvgEarnings 2 (fun s ↦ if s = 0 ∨ s = 1 then (3 : ℝ) else 1) 1 = 3 := by
      rw [trailingAvgEarnings_apply, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [hE1, hE0]
    have hGbar1 :
        avgEarningsGrowth 2 (fun s ↦ if s = 0 ∨ s = 1 then (3 : ℝ) else 1) 1 =
          Real.log 3 - Real.log 2 := by
      rw [avgEarningsGrowth_apply]
      norm_num only [sub_self]
      rw [hEbar1, hEbar0]
    rw [hW1, hEbar1, hGbar1, hE0]
    simp only [Real.log_one, zero_sub]
    intro heq
    have hlog_eq : Real.log 2 = Real.log 3 := by linarith
    have hinj := Real.log_injOn_pos (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : (3 : ℝ) ∈ Set.Ioi 0) hlog_eq
    norm_num at hinj

end Papers.arxiv_2508_06010
