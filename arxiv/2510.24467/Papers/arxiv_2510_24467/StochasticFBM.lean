module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "The
   Omniscient, yet Lazy, Investor", arXiv:2510.24467 (v1), https://arxiv.org/abs/2510.24467.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2510_24467.DiscreteGrid

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Stochastic Extension via Fractional Brownian Motion

This module formalizes Section 6 (`\label{sec:stochastic}`) and Appendices A.2–A.3 of
Stanisław M. S. Halkiewicz, *The Omniscient, yet Lazy, Investor* (`arXiv:2510.24467v1`):

1. **Fractional Brownian motion scaling and half-normal increment expectation**:
   using the canonical fractional Brownian motion predicate
   `ProbabilityTheory.IsFractionalBrownianMotion H B P`, we prove that for `0 < H`, `0 ≤ σ`, and
   `s ≤ t` with `t - s = Δ`, the expected absolute increment satisfies
   `𝔼[σ |B^H_t - B^H_s|] = κ(H, σ) Δ ^ H` with `κ(H, σ) = σ √(2 / π)`.
2. **Expected profit and unique optimal rebalancing interval**:
   for `R(Δ) = κ T Δ ^ (H - 1) - T s̄ / Δ - L` with `0 < H < 1`, `0 < T`, `0 < s̄`, and `0 < κ`,
   we prove `R'(Δ^*) = 0`, the strict second-order optimality condition
   `R''(Δ^*) = κ T (Δ^*) ^ (H - 3) H (H - 1) < 0`, and global uniqueness of the maximizer
   `Δ^* = (s̄ / (κ (1 - H))) ^ (1 / H)` on `(0, ∞)`.
3. **Comparative statics and Hausdorff dimension**:
   we compute `∂ Δ^* / ∂ s̄ = Δ^* / (H s̄) > 0`, `∂ Δ^* / ∂ κ = - Δ^* / (H κ) < 0`, and the
   corrected Hurst derivative
   `∂ Δ^* / ∂ H = Δ^* (- H⁻² ln(s̄ / (κ (1 - H))) + (H (1 - H))⁻¹)`,
   showing that for `D = 2 - H`, `∂ Δ^* / ∂ D < 0` holds if and only if
   `s̄ / κ < (1 - H) exp(H / (1 - H))` (in particular whenever `s̄ ≤ κ (1 - H)`), alongside a
   counterexample at `(H, κ, s̄) = (1/2, 1, 10)` where `∂ Δ^* / ∂ D > 0`.
4. **Power-law latency / computational costs**:
   for `R_lat(Δ) = κ T Δ ^ (H - 1) - T s̄ / Δ - λ T ^ α Δ ^ (-α)` (`λ > 0`, `α ≥ 1`), we derive
   the exact first-order condition `κ (1 - H) Δ ^ H = s̄ + λ α T ^ (α - 1) Δ ^ (1 - α)`,
   the `α = 1` closed form `Δ^* = ((s̄ + λ) / (κ (1 - H))) ^ (1 / H)`, and existence and
   uniqueness of the global maximizer on `(0, ∞)` for all `α ≥ 1`.

## Main declarations

* `Papers.arxiv_2510_24467.fbmKappa`, `Papers.arxiv_2510_24467.logPrice`,
  `Papers.arxiv_2510_24467.expected_abs_fbm_increment_eq`,
  `Papers.arxiv_2510_24467.expected_abs_logPrice_increment_eq_of_zero_drift`.
* `Papers.arxiv_2510_24467.fbmExpectedProfit`,
  `Papers.arxiv_2510_24467.fbmExpectedProfit_eq_dyadic`,
  `Papers.arxiv_2510_24467.integral_realizedProfit_logPrice_eq_fbmExpectedProfit`.
* `Papers.arxiv_2510_24467.optTradingInterval`,
  `Papers.arxiv_2510_24467.optTradeCount`,
  `Papers.arxiv_2510_24467.hasDerivAt_fbmExpectedProfit`,
  `Papers.arxiv_2510_24467.deriv_fbmExpectedProfit_optTradingInterval_eq_zero`,
  `Papers.arxiv_2510_24467.secondDeriv_fbmExpectedProfit_optTradingInterval_neg`,
  `Papers.arxiv_2510_24467.existsUnique_globalMax_fbmExpectedProfit`.
* `Papers.arxiv_2510_24467.hausdorffDimFBM`,
  `Papers.arxiv_2510_24467.hasDerivAt_optTradingInterval_sBar`,
  `Papers.arxiv_2510_24467.deriv_optTradingInterval_sBar_pos`,
  `Papers.arxiv_2510_24467.hasDerivAt_optTradingInterval_kappa`,
  `Papers.arxiv_2510_24467.deriv_optTradingInterval_kappa_neg`,
  `Papers.arxiv_2510_24467.hasDerivAt_optTradingInterval_H`,
  `Papers.arxiv_2510_24467.deriv_optTradingInterval_H_pos_iff`,
  `Papers.arxiv_2510_24467.deriv_optTradingInterval_hausdorffDim_neg_of_le`,
  `Papers.arxiv_2510_24467.counterexample_cor_fbmstatics_large_spread`.
* `Papers.arxiv_2510_24467.fbmLatencyProfit`,
  `Papers.arxiv_2510_24467.fbmLatencyProfit_foc_iff`,
  `Papers.arxiv_2510_24467.fbmLatencyProfit_opt_alpha_one`,
  `Papers.arxiv_2510_24467.existsUnique_globalMax_fbmLatencyProfit`,
  `Papers.arxiv_2510_24467.exists_canonical_fbm_optimal_trading_model`.

## Source correspondence

* `for_arxiv.tex` (Section 6 `\label{sec:stochastic}` and Appendix A `\label{app:proofs}`):
  * `\label{eq:EH}`: `fbmKappa`, `logPrice`, `expected_abs_fbm_increment_eq`,
    `expected_abs_logPrice_increment_eq_of_zero_drift`.
  * Proposition 6.1 (`\label{prop:fBM}`, `\label{eq:R_fbm}`): `fbmExpectedProfit`,
    `fbmExpectedProfit_eq_dyadic`, `integral_realizedProfit_logPrice_eq_fbmExpectedProfit`.
  * Theorem 6.2 (`\label{thm:opt}`, `\label{eq:Delta_star}`): `optTradingInterval`,
    `optTradeCount`, `hasDerivAt_fbmExpectedProfit`,
    `deriv_fbmExpectedProfit_optTradingInterval_eq_zero`,
    `secondDeriv_fbmExpectedProfit_optTradingInterval_neg`,
    `existsUnique_globalMax_fbmExpectedProfit`.
  * Corollary 6.3 (`\label{cor:fbmstatics}`) and Appendix A.3: `hausdorffDimFBM`,
    `hasDerivAt_optTradingInterval_sBar`, `deriv_optTradingInterval_sBar_pos`,
    `hasDerivAt_optTradingInterval_kappa`, `deriv_optTradingInterval_kappa_neg`,
    `hasDerivAt_optTradingInterval_H`, `deriv_optTradingInterval_H_pos_iff`,
    `deriv_optTradingInterval_hausdorffDim_neg_of_le`,
    `counterexample_cor_fbmstatics_large_spread` (see `README.md#formalization-notes`).
  * `\label{eq:Lpower}` (Section 6.5): `fbmLatencyProfit`, `fbmLatencyProfit_foc_iff`,
    `fbmLatencyProfit_opt_alpha_one`, `existsUnique_globalMax_fbmLatencyProfit`
    (see `README.md#formalization-notes` for the `T ^ (α - 1)` horizon factor in the
    first-order condition).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_24467

/-! ### 1. Fractional Brownian Motion Increment Expectation -/

section FBMIncrements

/-- Half-normal return scaling coefficient `κ(H, σ) = σ * √(2 / π)` (independent of `H` when
`B^H_1 ∼ 𝒩(0, 1)`). -/
noncomputable def fbmKappa (_H sigma : ℝ) : ℝ :=
  sigma * √(2 / Real.pi)

/-- Definitional expansion of `fbmKappa`. -/
theorem fbmKappa_def (H sigma : ℝ) : fbmKappa H sigma = sigma * √(2 / Real.pi) :=
  rfl

/-- Log-price process `X_t(ω) = μ * t + σ * B^H_t(ω)` driven by a real process `B`. -/
def logPrice {Ω : Type*} (mu sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  mu * (t : ℝ) + sigma * B t ω

/-- Definitional expansion of `logPrice`. -/
theorem logPrice_def {Ω : Type*} (mu sigma : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    logPrice mu sigma B t ω = mu * (t : ℝ) + sigma * B t ω :=
  rfl

/-- **Expected absolute fBM increment**: if `B` is a fractional Brownian motion with Hurst
exponent `0 < H` and `s ≤ t` with `(t : ℝ) - (s : ℝ) = Δ`, then for any `σ : ℝ`,
`𝔼[σ |B_t - B_s|] = κ(H, σ) Δ ^ H`. -/
theorem expected_abs_fbm_increment_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P)
    {s t : ℝ≥0} (hst : s ≤ t) {Δ : ℝ} (hΔ : (t : ℝ) - (s : ℝ) = Δ) {sigma : ℝ} :
    ∫ ω, sigma * |B t ω - B s ω| ∂P = fbmKappa H sigma * Δ ^ H := by
  have hΔ_nonneg : 0 ≤ Δ := by
    rw [← hΔ]
    exact sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)
  have hlaw := hB.hasLaw_sub hH.ne' s t
  have hcomp : ∫ ω, |B t ω - B s ω| ∂P =
      ∫ x, |x| ∂gaussianReal 0 ((|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal) :=
    hlaw.integral_comp (f := fun x : ℝ ↦ |x|) (by fun_prop)
  have hv_coe : (((|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal : ℝ≥0) : ℝ) = Δ ^ (2 * H) := by
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _), hΔ, abs_of_nonneg hΔ_nonneg]
  have habs_int : ∫ ω, |B t ω - B s ω| ∂P = √(2 / Real.pi) * Δ ^ H := by
    rw [hcomp, TauCeti.Probability.integral_abs_gaussianReal, hv_coe]
    have hmul : 2 * Δ ^ (2 * H) / Real.pi = (2 / Real.pi) * Δ ^ (2 * H) := by ring
    rw [hmul, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (Δ ^ (2 * H)),
      ← Real.rpow_mul hΔ_nonneg, show 2 * H * (1 / 2) = H by ring]
  rw [integral_const_mul, habs_int, fbmKappa_def]
  ring

/-- For a driftless log-price process `X_t = σ B^H_t` (`μ = 0`, `0 ≤ σ`), the expected absolute
increment over `[s, t]` of length `Δ = t - s` equals `κ(H, σ) Δ ^ H`. -/
theorem expected_abs_logPrice_increment_eq_of_zero_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H : ℝ} (hH : 0 < H) {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) {s t : ℝ≥0} (hst : s ≤ t) {Δ : ℝ}
    (hΔ : (t : ℝ) - (s : ℝ) = Δ) {sigma : ℝ} (hsigma : 0 ≤ sigma) :
    ∫ ω, |logPrice 0 sigma B t ω - logPrice 0 sigma B s ω| ∂P = fbmKappa H sigma * Δ ^ H := by
  have heq : (fun ω ↦ |logPrice 0 sigma B t ω - logPrice 0 sigma B s ω|) =
      fun ω ↦ sigma * |B t ω - B s ω| := by
    ext ω
    simp only [logPrice_def, zero_mul, zero_add, ← mul_sub, abs_mul, abs_of_nonneg hsigma]
  rw [heq]
  exact expected_abs_fbm_increment_eq hH hB hst hΔ

end FBMIncrements

/-! ### 2. Expected Profit and Unique Optimal Rebalancing Interval -/

section FBMOptimalInterval

/-- Expected profit under fBM scaling as a function of the rebalancing interval `Δ > 0`:
`R(Δ) = κ T Δ ^ (H - 1) - T s̄ / Δ - L`. -/
noncomputable def fbmExpectedProfit (H kappa T sBar L Delta : ℝ) : ℝ :=
  kappa * T * Delta ^ (H - 1) - T * sBar / Delta - L

/-- Definitional expansion of `fbmExpectedProfit`. -/
theorem fbmExpectedProfit_def (H kappa T sBar L Delta : ℝ) :
    fbmExpectedProfit H kappa T sBar L Delta =
      kappa * T * Delta ^ (H - 1) - T * sBar / Delta - L :=
  rfl

/-- **Expected profit under fBM scaling at dyadic grid step `Δ = T / 2 ^ m`**:
for `0 < T`, evaluating the dyadic profit with `r̄_k = κ (T / 2 ^ k) ^ H` and constant
laziness cost `L` gives `R(Δ) = κ T Δ ^ (H - 1) - T s̄ / Δ - L`. -/
theorem fbmExpectedProfit_eq_dyadic (H kappa : ℝ) {T : ℝ} (hT : 0 < T) (sBar L : ℝ) (m : ℕ) :
    dyadicProfit m (fun k ↦ kappa * gridStep T k ^ H) sBar (fun _ ↦ L) =
      fbmExpectedProfit H kappa T sBar L (gridStep T m) := by
  set Delta := gridStep T m
  have hDelta : 0 < Delta := gridStep_pos hT m
  have h2Delta : (2 : ℝ) ^ m * Delta = T := by
    simp only [Delta, gridStep_def]
    field_simp
  have hpow : Delta ^ H = Delta * Delta ^ (H - 1) := by
    have hsplit : H = 1 + (H - 1) := by ring
    conv_lhs => rw [hsplit, Real.rpow_add hDelta, Real.rpow_one]
  simp only [dyadicProfit_def, fbmExpectedProfit_def]
  calc (2 : ℝ) ^ m * (kappa * Delta ^ H - sBar) - L
      = kappa * ((2 : ℝ) ^ m * Delta) * Delta ^ (H - 1) -
          ((2 : ℝ) ^ m * Delta) * sBar / Delta - L := by
          rw [hpow]
          field_simp [hDelta.ne']
    _ = kappa * T * Delta ^ (H - 1) - T * sBar / Delta - L := by
          rw [h2Delta]

/-- **Expected realized profit under driftless fBM**: for `0 < H`, `0 ≤ σ`, and `0 < T`, the
expected realized profit `𝔼[∑_{i < 2^m} (|X_{t_{i+1}} - X_{t_i}| - s̄ - l_i)]` of the driftless
fBM log-price process `X_t = σ B^H_t` on the dyadic grid `t_i = i * (T / 2 ^ m)` equals
`fbmExpectedProfit H (fbmKappa H sigma) T sBar (totalLazinessCost (2 ^ m) l) (gridStep T m)`. -/
theorem integral_realizedProfit_logPrice_eq_fbmExpectedProfit {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : ℝ} (hH : 0 < H)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFractionalBrownianMotion H B P)
    {sigma : ℝ} (hsigma : 0 ≤ sigma) {T : ℝ} (hT : 0 < T)
    (sBar : ℝ) (l : ℕ → ℝ) (m : ℕ) :
    ∫ ω, realizedProfit (2 ^ m)
      (priceIncrement (fun i ↦ logPrice 0 sigma B
        ⟨gridTime T m i, mul_nonneg (Nat.cast_nonneg i) (gridStep_pos hT m).le⟩ ω))
      sBar l ∂P =
      fbmExpectedProfit H (fbmKappa H sigma) T sBar
        (totalLazinessCost (2 ^ m) l) (gridStep T m) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let t : ℕ → ℝ≥0 := fun i ↦
    ⟨gridTime T m i, mul_nonneg (Nat.cast_nonneg i) (gridStep_pos hT m).le⟩
  have habs_int : ∀ i : ℕ,
      Integrable (fun ω ↦ |logPrice 0 sigma B (t (i + 1)) ω - logPrice 0 sigma B (t i) ω|) P := by
    intro i
    have hsub : Integrable (fun ω ↦ B (t (i + 1)) ω - B (t i) ω) P :=
      (hB.integrable_eval (t (i + 1))).sub (hB.integrable_eval (t i))
    have heq : (fun ω ↦ |logPrice 0 sigma B (t (i + 1)) ω - logPrice 0 sigma B (t i) ω|) =
        fun ω ↦ sigma * |B (t (i + 1)) ω - B (t i) ω| := by
      ext ω
      simp only [logPrice_def, zero_mul, zero_add, ← mul_sub, abs_mul, abs_of_nonneg hsigma]
    rw [heq]
    exact hsub.abs.const_mul sigma
  have hterm_int : ∀ i : ℕ,
      Integrable (fun ω ↦
        |logPrice 0 sigma B (t (i + 1)) ω - logPrice 0 sigma B (t i) ω| - sBar - l i) P :=
    fun i ↦ ((habs_int i).sub (integrable_const sBar)).sub (integrable_const (l i))
  have hterm_eq : ∀ i : ℕ,
      (∫ ω, (|logPrice 0 sigma B (t (i + 1)) ω - logPrice 0 sigma B (t i) ω| - sBar - l i) ∂P) =
        fbmKappa H sigma * gridStep T m ^ H - sBar - l i := by
    intro i
    have hsub_int : Integrable
        (fun ω ↦ |logPrice 0 sigma B (t (i + 1)) ω - logPrice 0 sigma B (t i) ω| - sBar) P :=
      (habs_int i).sub (integrable_const sBar)
    rw [integral_sub hsub_int (integrable_const (l i)),
      integral_sub (habs_int i) (integrable_const sBar)]
    have hΔ : (t (i + 1) : ℝ) - (t i : ℝ) = gridStep T m := gridTime_succ_sub T m i
    have hti : t i ≤ t (i + 1) := by
      rw [← NNReal.coe_le_coe, ← sub_nonneg, hΔ]
      exact (gridStep_pos hT m).le
    rw [expected_abs_logPrice_increment_eq_of_zero_drift hH hB hti hΔ hsigma]
    simp only [integral_const, probReal_univ, one_smul]
  simp only [realizedProfit_def, priceIncrement_def]
  change (∫ ω, ∑ i ∈ Finset.range (2 ^ m),
    (|logPrice 0 sigma B (t (i + 1)) ω - logPrice 0 sigma B (t i) ω| - sBar - l i) ∂P) = _
  rw [integral_finsetSum (Finset.range (2 ^ m)) fun i _ ↦ hterm_int i]
  simp_rw [hterm_eq]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [← totalLazinessCost_def (2 ^ m) l, ← mul_sub,
    ← dyadicProfit_def m (fun k ↦ fbmKappa H sigma * gridStep T k ^ H) sBar
      (fun _ ↦ totalLazinessCost (2 ^ m) l)]
  exact fbmExpectedProfit_eq_dyadic H (fbmKappa H sigma) hT sBar
    (totalLazinessCost (2 ^ m) l) m

/-- Optimal rebalancing interval `Δ^* = (s̄ / (κ (1 - H))) ^ (1 / H)`. -/
noncomputable def optTradingInterval (H kappa sBar : ℝ) : ℝ :=
  (sBar / (kappa * (1 - H))) ^ (1 / H)

/-- Definitional expansion of `optTradingInterval`. -/
theorem optTradingInterval_def (H kappa sBar : ℝ) :
    optTradingInterval H kappa sBar = (sBar / (kappa * (1 - H))) ^ (1 / H) :=
  rfl

/-- Optimal number of trades `n^* = T / Δ^*`. -/
noncomputable def optTradeCount (H kappa T sBar : ℝ) : ℝ :=
  T / optTradingInterval H kappa sBar

/-- Definitional expansion of `optTradeCount`. -/
theorem optTradeCount_def (H kappa T sBar : ℝ) :
    optTradeCount H kappa T sBar = T / optTradingInterval H kappa sBar :=
  rfl

/-- Positivity of `optTradingInterval H kappa sBar` when `0 < H < 1`, `0 < sBar`, `0 < kappa`. -/
theorem optTradingInterval_pos {H : ℝ} (_hH0 : 0 < H) (hH1 : H < 1) {kappa sBar : ℝ}
    (hkappa : 0 < kappa) (hsBar : 0 < sBar) :
    0 < optTradingInterval H kappa sBar := by
  rw [optTradingInterval_def]
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  exact Real.rpow_pos_of_pos (div_pos hsBar (mul_pos hkappa h1H)) _

/-- Key algebraic identity: `(Δ^*) ^ H = s̄ / (κ (1 - H))` for `0 < H < 1`, `0 < sBar`,
`0 < kappa`. -/
theorem optTradingInterval_rpow_H {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) {kappa sBar : ℝ}
    (hkappa : 0 < kappa) (hsBar : 0 < sBar) :
    optTradingInterval H kappa sBar ^ H = sBar / (kappa * (1 - H)) := by
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  have hbase : 0 ≤ sBar / (kappa * (1 - H)) :=
    div_nonneg hsBar.le (mul_pos hkappa h1H).le
  rw [optTradingInterval_def, ← Real.rpow_mul hbase, one_div_mul_cancel hH0.ne', Real.rpow_one]

/-- First derivative of `R(Δ)` on `(0, ∞)`:
`R'(Δ) = κ T (H - 1) Δ ^ (H - 2) + T s̄ Δ ^ (-2)`. -/
theorem hasDerivAt_fbmExpectedProfit (H kappa T sBar L : ℝ) {Delta : ℝ} (hDelta : 0 < Delta) :
    HasDerivAt (fbmExpectedProfit H kappa T sBar L)
      (kappa * T * (H - 1) * Delta ^ (H - 2) + T * sBar * Delta ^ (-2 : ℝ)) Delta := by
  have h1 : HasDerivAt (fun x : ℝ ↦ kappa * T * x ^ (H - 1))
      (kappa * T * ((H - 1) * Delta ^ (H - 1 - 1))) Delta :=
    (Real.hasDerivAt_rpow_const (Or.inl hDelta.ne')).const_mul (kappa * T)
  have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(Delta ^ 2)⁻¹) Delta :=
    hasDerivAt_inv hDelta.ne'
  have h2 : HasDerivAt (fun x : ℝ ↦ T * sBar / x) (-(T * sBar * Delta ^ (-2 : ℝ))) Delta := by
    have hmul : HasDerivAt (fun x : ℝ ↦ (T * sBar) * x⁻¹) ((T * sBar) * (-(Delta ^ 2)⁻¹)) Delta :=
      hinv.const_mul (T * sBar)
    convert hmul using 1
    · ext x
      rw [div_eq_mul_inv]
    · rw [Real.rpow_neg hDelta.le, Real.rpow_two]
      ring
  convert (h1.sub h2).sub_const L using 1
  · ext x
    rfl
  · have hexp : H - 1 - 1 = H - 2 := by ring
    rw [hexp]
    ring

/-- Factored first derivative of `R(Δ)` on `(0, ∞)`:
`R'(Δ) = T * Delta ^ (-2) * (sBar - kappa * (1 - H) * Delta ^ H)`. -/
theorem deriv_fbmExpectedProfit_eq_factored (H kappa T sBar L : ℝ) {Delta : ℝ}
    (hDelta : 0 < Delta) :
    deriv (fbmExpectedProfit H kappa T sBar L) Delta =
      T * Delta ^ (-2 : ℝ) * (sBar - kappa * (1 - H) * Delta ^ H) := by
  rw [(hasDerivAt_fbmExpectedProfit H kappa T sBar L hDelta).deriv]
  have hpow : Delta ^ H * Delta ^ (-2 : ℝ) = Delta ^ (H - 2) := by
    rw [← Real.rpow_add hDelta]
    congr 1
  calc kappa * T * (H - 1) * Delta ^ (H - 2) + T * sBar * Delta ^ (-2 : ℝ)
      = T * sBar * Delta ^ (-2 : ℝ) - kappa * T * (1 - H) * (Delta ^ H * Delta ^ (-2 : ℝ)) := by
          rw [hpow]
          ring
    _ = T * Delta ^ (-2 : ℝ) * (sBar - kappa * (1 - H) * Delta ^ H) := by
          ring

/-- At `Δ^* = optTradingInterval H kappa sBar`, the first derivative `R'(Δ^*)` vanishes. -/
theorem deriv_fbmExpectedProfit_optTradingInterval_eq_zero {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa T sBar : ℝ} (hkappa : 0 < kappa) (hsBar : 0 < sBar) (L : ℝ) :
    deriv (fbmExpectedProfit H kappa T sBar L) (optTradingInterval H kappa sBar) = 0 := by
  have hpos := optTradingInterval_pos hH0 hH1 hkappa hsBar
  rw [deriv_fbmExpectedProfit_eq_factored H kappa T sBar L hpos,
    optTradingInterval_rpow_H hH0 hH1 hkappa hsBar]
  have h1H : 1 - H ≠ 0 := (sub_pos.mpr hH1).ne'
  field_simp [hkappa.ne', h1H]
  ring

/-- Second derivative of `R(Δ)` on `(0, ∞)`:
`R''(Δ) = κ T (H - 1) (H - 2) Δ ^ (H - 3) - 2 T s̄ Δ ^ (-3)`. -/
theorem hasDerivAt_deriv_fbmExpectedProfit (H kappa T sBar L : ℝ) {Delta : ℝ}
    (hDelta : 0 < Delta) :
    HasDerivAt (deriv (fbmExpectedProfit H kappa T sBar L))
      (kappa * T * (H - 1) * (H - 2) * Delta ^ (H - 3) - 2 * T * sBar * Delta ^ (-3 : ℝ))
      Delta := by
  have hcongr : Set.EqOn (deriv (fbmExpectedProfit H kappa T sBar L))
      (fun x : ℝ ↦ kappa * T * (H - 1) * x ^ (H - 2) + T * sBar * x ^ (-2 : ℝ))
      (Set.Ioi 0) :=
    fun x hx ↦ (hasDerivAt_fbmExpectedProfit H kappa T sBar L hx).deriv
  have h1 : HasDerivAt (fun x : ℝ ↦ kappa * T * (H - 1) * x ^ (H - 2))
      (kappa * T * (H - 1) * ((H - 2) * Delta ^ (H - 2 - 1))) Delta :=
    (Real.hasDerivAt_rpow_const (Or.inl hDelta.ne')).const_mul (kappa * T * (H - 1))
  have h2 : HasDerivAt (fun x : ℝ ↦ T * sBar * x ^ (-2 : ℝ))
      (T * sBar * ((-2 : ℝ) * Delta ^ ((-2 : ℝ) - 1))) Delta :=
    (Real.hasDerivAt_rpow_const (Or.inl hDelta.ne')).const_mul (T * sBar)
  have hsum : HasDerivAt
      (fun x : ℝ ↦ kappa * T * (H - 1) * x ^ (H - 2) + T * sBar * x ^ (-2 : ℝ))
      (kappa * T * (H - 1) * (H - 2) * Delta ^ (H - 3) - 2 * T * sBar * Delta ^ (-3 : ℝ))
      Delta := by
    convert h1.add h2 using 1
    have he1 : H - 2 - 1 = H - 3 := by ring
    have he2 : (-2 : ℝ) - 1 = (-3 : ℝ) := by norm_num
    rw [he1, he2]
    ring
  exact hsum.congr_of_eventuallyEq (hcongr.eventuallyEq_of_mem (Ioi_mem_nhds hDelta))

/-- **Second-order optimality condition at `Δ^*`**: for `0 < H < 1`, `0 < T`, `0 < s̄`, `0 < κ`,
`R''(Δ^*) = κ T (Δ^*) ^ (H - 3) H (H - 1) < 0`. -/
theorem secondDeriv_fbmExpectedProfit_optTradingInterval_neg {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa T sBar : ℝ} (hkappa : 0 < kappa) (hT : 0 < T) (hsBar : 0 < sBar) (L : ℝ) :
    let DeltaStar := optTradingInterval H kappa sBar
    deriv (deriv (fbmExpectedProfit H kappa T sBar L)) DeltaStar =
      kappa * T * DeltaStar ^ (H - 3) * H * (H - 1) ∧
    deriv (deriv (fbmExpectedProfit H kappa T sBar L)) DeltaStar < 0 := by
  dsimp only
  set DeltaStar := optTradingInterval H kappa sBar
  have hpos : 0 < DeltaStar := optTradingInterval_pos hH0 hH1 hkappa hsBar
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  have hs_eq : sBar = kappa * (1 - H) * DeltaStar ^ H := by
    dsimp only [DeltaStar]
    rw [optTradingInterval_rpow_H hH0 hH1 hkappa hsBar]
    field_simp [hkappa.ne', h1H.ne']
  have hpow : DeltaStar ^ H * DeltaStar ^ (-3 : ℝ) = DeltaStar ^ (H - 3) := by
    rw [← Real.rpow_add hpos]
    congr 1
  have heq : deriv (deriv (fbmExpectedProfit H kappa T sBar L)) DeltaStar =
      kappa * T * DeltaStar ^ (H - 3) * H * (H - 1) := by
    rw [(hasDerivAt_deriv_fbmExpectedProfit H kappa T sBar L hpos).deriv, hs_eq]
    calc kappa * T * (H - 1) * (H - 2) * DeltaStar ^ (H - 3) -
          2 * T * (kappa * (1 - H) * DeltaStar ^ H) * DeltaStar ^ (-3 : ℝ)
        = kappa * T * (H - 1) * (H - 2) * DeltaStar ^ (H - 3) -
            2 * T * kappa * (1 - H) * (DeltaStar ^ H * DeltaStar ^ (-3 : ℝ)) := by ring
      _ = kappa * T * DeltaStar ^ (H - 3) * H * (H - 1) := by
          rw [hpow]
          ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpow_pos : 0 < DeltaStar ^ (H - 3) := Real.rpow_pos_of_pos hpos _
  have hneg : H - 1 < 0 := sub_neg.mpr hH1
  nlinarith [mul_pos (mul_pos (mul_pos hkappa hT) hpow_pos) hH0]

/-- **Global existence and uniqueness of the optimal trading interval**: for `0 < H < 1`,
`0 < T`, `0 < s̄`, and `0 < κ`, `Δ^* = (s̄ / (κ (1 - H))) ^ (1 / H)` is the unique global
maximizer of `R(Δ)` on `(0, ∞)`. -/
theorem existsUnique_globalMax_fbmExpectedProfit {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa T sBar : ℝ} (hkappa : 0 < kappa) (hT : 0 < T) (hsBar : 0 < sBar) (L : ℝ) :
    ∃! DeltaStar ∈ Set.Ioi (0 : ℝ),
      ∀ Delta ∈ Set.Ioi (0 : ℝ),
        fbmExpectedProfit H kappa T sBar L Delta ≤
          fbmExpectedProfit H kappa T sBar L DeltaStar := by
  set DeltaStar := optTradingInterval H kappa sBar
  have hpos : 0 < DeltaStar := optTradingInterval_pos hH0 hH1 hkappa hsBar
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  have hrpowStar : DeltaStar ^ H = sBar / (kappa * (1 - H)) :=
    optTradingInterval_rpow_H hH0 hH1 hkappa hsBar
  have hdiff : DifferentiableOn ℝ (fbmExpectedProfit H kappa T sBar L) (Set.Ioi 0) :=
    fun x hx ↦
      (hasDerivAt_fbmExpectedProfit H kappa T sBar L hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (fbmExpectedProfit H kappa T sBar L) (Set.Ioi 0) := hdiff.continuousOn
  have hsmono : StrictMonoOn (fbmExpectedProfit H kappa T sBar L) (Set.Ioc 0 DeltaStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 DeltaStar)
      (hcont.mono Set.Ioc_subset_Ioi_self) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [deriv_fbmExpectedProfit_eq_factored H kappa T sBar L hx.1]
    have hxpow : x ^ H < DeltaStar ^ H := Real.rpow_lt_rpow hx.1.le hx.2 hH0
    rw [hrpowStar, lt_div_iff₀ (mul_pos hkappa h1H)] at hxpow
    have hfac1 : 0 < T * x ^ (-2 : ℝ) := mul_pos hT (Real.rpow_pos_of_pos hx.1 _)
    have hfac2 : 0 < sBar - kappa * (1 - H) * x ^ H := by linarith
    exact mul_pos hfac1 hfac2
  have hsanti : StrictAntiOn (fbmExpectedProfit H kappa T sBar L) (Set.Ici DeltaStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici DeltaStar)
      (hcont.mono (Set.Ici_subset_Ioi.mpr hpos)) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hxpos : 0 < x := hpos.trans hx
    rw [deriv_fbmExpectedProfit_eq_factored H kappa T sBar L hxpos]
    have hxpow : DeltaStar ^ H < x ^ H := Real.rpow_lt_rpow hpos.le hx hH0
    rw [hrpowStar, div_lt_iff₀ (mul_pos hkappa h1H)] at hxpow
    have hfac1 : 0 < T * x ^ (-2 : ℝ) := mul_pos hT (Real.rpow_pos_of_pos hxpos _)
    have hfac2 : sBar - kappa * (1 - H) * x ^ H < 0 := by linarith
    exact mul_neg_of_pos_of_neg hfac1 hfac2
  have hstrict_max : ∀ Delta ∈ Set.Ioi (0 : ℝ), Delta ≠ DeltaStar →
      fbmExpectedProfit H kappa T sBar L Delta <
        fbmExpectedProfit H kappa T sBar L DeltaStar := by
    intro Delta hDelta hne
    rcases lt_trichotomy Delta DeltaStar with hlt | rfl | hgt
    · exact hsmono ⟨hDelta, hlt.le⟩ ⟨hpos, le_rfl⟩ hlt
    · exact (hne rfl).elim
    · exact hsanti le_rfl hgt.le hgt
  refine ⟨DeltaStar, ⟨hpos, fun Delta hDelta ↦ ?_⟩, fun Delta ⟨hDelta, hmax⟩ ↦ ?_⟩
  · by_cases heq : Delta = DeltaStar
    · subst heq
      exact le_rfl
    · exact (hstrict_max Delta hDelta heq).le
  · by_contra hne
    exact not_lt_of_ge (hmax DeltaStar hpos) (hstrict_max Delta hDelta hne)

end FBMOptimalInterval

/-! ### 3. Fractal Comparative Statics and Hausdorff Dimension -/

section FractalComparativeStatics

/-- Hausdorff (fractal) dimension `D = 2 - H` of fractional Brownian motion sample paths. -/
def hausdorffDimFBM (H : ℝ) : ℝ :=
  2 - H

/-- Definitional expansion of `hausdorffDimFBM`. -/
theorem hausdorffDimFBM_def (H : ℝ) : hausdorffDimFBM H = 2 - H :=
  rfl

private lemma optTradingInterval_rpow_split {H kappa sBar : ℝ}
    (hpos_arg : 0 < sBar / (kappa * (1 - H))) :
    (sBar / (kappa * (1 - H))) ^ (1 / H) =
      (sBar / (kappa * (1 - H))) ^ (1 / H - 1) * (sBar / (kappa * (1 - H))) := by
  conv_lhs =>
    rw [show (1 / H : ℝ) = (1 / H - 1) + 1 by ring, Real.rpow_add hpos_arg, Real.rpow_one]

/-- Derivative of `Δ^*` with respect to the per-trade execution spread `s̄`:
`∂ Δ^* / ∂ s̄ = Δ^* / (H s̄)`. -/
theorem hasDerivAt_optTradingInterval_sBar {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa sBar : ℝ} (hkappa : 0 < kappa) (hsBar : 0 < sBar) :
    HasDerivAt (fun s : ℝ ↦ optTradingInterval H kappa s)
      (optTradingInterval H kappa sBar / (H * sBar)) sBar := by
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  have hpos_arg : 0 < sBar / (kappa * (1 - H)) := div_pos hsBar (mul_pos hkappa h1H)
  have hlin : HasDerivAt (fun s : ℝ ↦ s / (kappa * (1 - H))) (1 / (kappa * (1 - H))) sBar := by
    simpa using (hasDerivAt_id sBar).div_const (kappa * (1 - H))
  have hrpow : HasDerivAt (fun s : ℝ ↦ (s / (kappa * (1 - H))) ^ (1 / H))
      ((1 / H) * (sBar / (kappa * (1 - H))) ^ (1 / H - 1) * (1 / (kappa * (1 - H)))) sBar :=
    HasDerivAt.comp (h₂ := fun y : ℝ ↦ y ^ (1 / H)) sBar
      (Real.hasDerivAt_rpow_const (Or.inl hpos_arg.ne')) hlin
  convert hrpow using 1
  · ext s
    simp [optTradingInterval_def]
  · rw [optTradingInterval_def, optTradingInterval_rpow_split hpos_arg]
    field_simp [hH0.ne', hsBar.ne', hkappa.ne', h1H.ne']

/-- Unconditional positivity `∂ Δ^* / ∂ s̄ > 0` for `0 < H < 1`, `0 < κ`, `0 < s̄`. -/
theorem deriv_optTradingInterval_sBar_pos {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa sBar : ℝ} (hkappa : 0 < kappa) (hsBar : 0 < sBar) :
    0 < deriv (fun s : ℝ ↦ optTradingInterval H kappa s) sBar := by
  rw [(hasDerivAt_optTradingInterval_sBar hH0 hH1 hkappa hsBar).deriv]
  exact div_pos (optTradingInterval_pos hH0 hH1 hkappa hsBar) (mul_pos hH0 hsBar)

/-- Derivative of `Δ^*` with respect to the return scale `κ`:
`∂ Δ^* / ∂ κ = - Δ^* / (H κ)`. -/
theorem hasDerivAt_optTradingInterval_kappa {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa sBar : ℝ} (hkappa : 0 < kappa) (hsBar : 0 < sBar) :
    HasDerivAt (fun k : ℝ ↦ optTradingInterval H k sBar)
      (-optTradingInterval H kappa sBar / (H * kappa)) kappa := by
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  have hpos_arg : 0 < sBar / (kappa * (1 - H)) := div_pos hsBar (mul_pos hkappa h1H)
  have hinv : HasDerivAt (fun k : ℝ ↦ k⁻¹) (-(kappa ^ 2)⁻¹) kappa :=
    hasDerivAt_inv hkappa.ne'
  have harg : HasDerivAt (fun k : ℝ ↦ sBar / (k * (1 - H)))
      (-(sBar / (1 - H)) * (kappa ^ 2)⁻¹) kappa := by
    have hmul : HasDerivAt (fun k : ℝ ↦ (sBar / (1 - H)) * k⁻¹)
        ((sBar / (1 - H)) * (-(kappa ^ 2)⁻¹)) kappa :=
      hinv.const_mul (sBar / (1 - H))
    convert hmul using 1
    · ext k
      simp [div_eq_mul_inv, mul_inv_rev, mul_assoc]
    · ring
  have hrpow : HasDerivAt (fun k : ℝ ↦ (sBar / (k * (1 - H))) ^ (1 / H))
      ((1 / H) * (sBar / (kappa * (1 - H))) ^ (1 / H - 1) *
        (-(sBar / (1 - H)) * (kappa ^ 2)⁻¹)) kappa :=
    HasDerivAt.comp (h₂ := fun y : ℝ ↦ y ^ (1 / H)) kappa
      (Real.hasDerivAt_rpow_const (Or.inl hpos_arg.ne')) harg
  convert hrpow using 1
  · ext k
    simp [optTradingInterval_def]
  · rw [optTradingInterval_def, optTradingInterval_rpow_split hpos_arg]
    field_simp [hH0.ne', hkappa.ne', h1H.ne']

/-- Unconditional negativity `∂ Δ^* / ∂ κ < 0` for `0 < H < 1`, `0 < κ`, `0 < s̄`. -/
theorem deriv_optTradingInterval_kappa_neg {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa sBar : ℝ} (hkappa : 0 < kappa) (hsBar : 0 < sBar) :
    deriv (fun k : ℝ ↦ optTradingInterval H k sBar) kappa < 0 := by
  rw [(hasDerivAt_optTradingInterval_kappa hH0 hH1 hkappa hsBar).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (optTradingInterval_pos hH0 hH1 hkappa hsBar))
    (mul_pos hH0 hkappa)

/-- **Exact Hurst-exponent derivative of `Δ^*`**: for `0 < H < 1`, `0 < κ`, `0 < s̄`,
`∂ Δ^* / ∂ H = Δ^* * (- (1 / H ^ 2) * ln(s̄ / (κ (1 - H))) + 1 / (H * (1 - H)))`. -/
theorem hasDerivAt_optTradingInterval_H {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa sBar : ℝ} (hkappa : 0 < kappa) (hsBar : 0 < sBar) :
    HasDerivAt (fun h : ℝ ↦ optTradingInterval h kappa sBar)
      (optTradingInterval H kappa sBar *
        (-(1 / H ^ 2) * Real.log (sBar / (kappa * (1 - H))) + 1 / (H * (1 - H)))) H := by
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  have hpos_arg : 0 < sBar / (kappa * (1 - H)) := div_pos hsBar (mul_pos hkappa h1H)
  have hf : HasDerivAt (fun h : ℝ ↦ sBar / (kappa * (1 - h)))
      (sBar / (kappa * (1 - H) ^ 2)) H := by
    have hdenom : HasDerivAt (fun h : ℝ ↦ kappa * (1 - h)) (-kappa) H := by
      simpa using ((hasDerivAt_id H).const_sub 1).const_mul kappa
    have hinv : HasDerivAt (fun h : ℝ ↦ (kappa * (1 - h))⁻¹)
        (-(-kappa) / (kappa * (1 - H)) ^ 2) H :=
      hdenom.inv (mul_pos hkappa h1H).ne'
    convert hinv.const_mul sBar using 1
    · ext h
      rw [div_eq_mul_inv]
    · field_simp [hkappa.ne', h1H.ne']
  have hg : HasDerivAt (fun h : ℝ ↦ (1 : ℝ) / h) (-1 / H ^ 2) H := by
    convert hasDerivAt_inv hH0.ne' using 1
    · ext h
      exact one_div h
    · ring
  have hrpow := hf.rpow hg hpos_arg
  convert hrpow using 1
  · ext h
    simp [optTradingInterval_def]
  · rw [optTradingInterval_def, optTradingInterval_rpow_split hpos_arg]
    field_simp [hH0.ne', hsBar.ne', hkappa.ne', h1H.ne']
    ring

/-- **Sharp characterization of Hurst / Hausdorff-dimension comparative statics**:
for `0 < H < 1`, `0 < κ`, `0 < s̄`, `∂ Δ^* / ∂ H > 0` (equivalently, `∂ Δ^* / ∂ D < 0` for
`D = 2 - H`) holds if and only if `s̄ / κ < (1 - H) * exp(H / (1 - H))`. -/
theorem deriv_optTradingInterval_H_pos_iff {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa sBar : ℝ} (hkappa : 0 < kappa) (hsBar : 0 < sBar) :
    0 < deriv (fun h : ℝ ↦ optTradingInterval h kappa sBar) H ↔
      sBar / kappa < (1 - H) * Real.exp (H / (1 - H)) := by
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  have hpos_arg : 0 < sBar / (kappa * (1 - H)) := div_pos hsBar (mul_pos hkappa h1H)
  have hDelta_pos : 0 < optTradingInterval H kappa sBar :=
    optTradingInterval_pos hH0 hH1 hkappa hsBar
  rw [(hasDerivAt_optTradingInterval_H hH0 hH1 hkappa hsBar).deriv,
    mul_pos_iff_of_pos_left hDelta_pos]
  have hrewrite :
      -(1 / H ^ 2) * Real.log (sBar / (kappa * (1 - H))) + 1 / (H * (1 - H)) =
        (H / (1 - H) - Real.log (sBar / (kappa * (1 - H)))) / H ^ 2 := by
    field_simp [hH0.ne', h1H.ne']
    ring
  rw [hrewrite, div_pos_iff_of_pos_right (sq_pos_of_pos hH0), sub_pos,
    Real.log_lt_iff_lt_exp hpos_arg, ← div_div, div_lt_iff₀ h1H, mul_comm]

/-- Sufficient condition for Corollary 6.3: whenever `s̄ ≤ κ * (1 - H)`
(i.e. `Δ^* ≤ 1`), `∂ Δ^* / ∂ D < 0` with respect to the Hausdorff dimension `D = 2 - H`. -/
theorem deriv_optTradingInterval_hausdorffDim_neg_of_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa sBar : ℝ} (hkappa : 0 < kappa) (hsBar : 0 < sBar)
    (hregime : sBar ≤ kappa * (1 - H)) :
    deriv (fun D : ℝ ↦ optTradingInterval (2 - D) kappa sBar) (hausdorffDimFBM H) < 0 := by
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  have hH_sub : 2 - hausdorffDimFBM H = H := by
    simp [hausdorffDimFBM]
  have hchain : HasDerivAt (fun D : ℝ ↦ optTradingInterval (2 - D) kappa sBar)
      (-deriv (fun h : ℝ ↦ optTradingInterval h kappa sBar) H) (hausdorffDimFBM H) := by
    have hinner : HasDerivAt (fun D : ℝ ↦ (2 : ℝ) - D) (-1) (hausdorffDimFBM H) := by
      simpa using (hasDerivAt_id (hausdorffDimFBM H)).const_sub 2
    have houter : HasDerivAt (fun h : ℝ ↦ optTradingInterval h kappa sBar)
        (deriv (fun h : ℝ ↦ optTradingInterval h kappa sBar) H) (2 - hausdorffDimFBM H) := by
      rw [hH_sub]
      exact (hasDerivAt_optTradingInterval_H hH0 hH1 hkappa hsBar).differentiableAt.hasDerivAt
    convert HasDerivAt.comp (h₂ := fun h : ℝ ↦ optTradingInterval h kappa sBar)
      (hausdorffDimFBM H) houter hinner using 1
    · ext D
      rfl
    · ring
  rw [hchain.deriv, neg_lt_zero, deriv_optTradingInterval_H_pos_iff hH0 hH1 hkappa hsBar]
  have hexp : 1 < Real.exp (H / (1 - H)) := Real.one_lt_exp_iff.mpr (div_pos hH0 h1H)
  have hdiv : sBar / kappa ≤ 1 - H := (div_le_iff₀ hkappa).mpr (by linarith)
  nlinarith

/-- **Counterexample to the unrestricted sign `∂ Δ^* / ∂ D < 0` in
Corollary 6.3**: at `(H, κ, s̄) = (1 / 2, 1, 10)`, `s̄ / κ = 10 > (1 / 2) e`,
so `∂ Δ^* / ∂ H < 0` and `∂ Δ^* / ∂ D > 0`. -/
theorem counterexample_cor_fbmstatics_large_spread :
    0 < deriv (fun D : ℝ ↦ optTradingInterval (2 - D) 1 10) (hausdorffDimFBM (1 / 2)) := by
  have hH0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hH1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hkappa : (0 : ℝ) < 1 := by norm_num
  have hsBar : (0 : ℝ) < 10 := by norm_num
  have hH_sub : 2 - hausdorffDimFBM (1 / 2) = 1 / 2 := by
    simp [hausdorffDimFBM]
  have hchain : HasDerivAt (fun D : ℝ ↦ optTradingInterval (2 - D) 1 10)
      (-deriv (fun h : ℝ ↦ optTradingInterval h 1 10) (1 / 2)) (hausdorffDimFBM (1 / 2)) := by
    have hinner : HasDerivAt (fun D : ℝ ↦ (2 : ℝ) - D) (-1) (hausdorffDimFBM (1 / 2)) := by
      simpa using (hasDerivAt_id (hausdorffDimFBM (1 / 2))).const_sub 2
    have houter : HasDerivAt (fun h : ℝ ↦ optTradingInterval h 1 10)
        (deriv (fun h : ℝ ↦ optTradingInterval h 1 10) (1 / 2)) (2 - hausdorffDimFBM (1 / 2)) := by
      rw [hH_sub]
      exact (hasDerivAt_optTradingInterval_H hH0 hH1 hkappa hsBar).differentiableAt.hasDerivAt
    convert HasDerivAt.comp (h₂ := fun h : ℝ ↦ optTradingInterval h 1 10)
      (hausdorffDimFBM (1 / 2)) houter hinner using 1
    · ext D
      rfl
    · ring
  rw [hchain.deriv, neg_pos, ← not_le]
  intro hge
  have hpos : 0 < deriv (fun h : ℝ ↦ optTradingInterval h 1 10) (1 / 2) := by
    by_contra hle
    have hlt : deriv (fun h : ℝ ↦ optTradingInterval h 1 10) (1 / 2) < 0 :=
      lt_of_le_of_ne (not_lt.mp hle) fun heq0 ↦ by
        rw [(hasDerivAt_optTradingInterval_H hH0 hH1 hkappa hsBar).deriv] at heq0
        have hDelta_ne : optTradingInterval (1 / 2) 1 10 ≠ 0 :=
          (optTradingInterval_pos hH0 hH1 hkappa hsBar).ne'
        rcases mul_eq_zero.mp heq0 with h0 | h0
        · exact hDelta_ne h0
        · have hlog20 : (1 : ℝ) < Real.log 20 := by
            rw [Real.lt_log_iff_exp_lt (by norm_num)]
            linarith [Real.exp_one_lt_d9]
          have harg : (10 : ℝ) / (1 * (1 - 1 / 2)) = 20 := by norm_num
          rw [harg] at h0
          linarith
    exact not_lt_of_ge hge hlt
  rw [deriv_optTradingInterval_H_pos_iff hH0 hH1 hkappa hsBar] at hpos
  norm_num at hpos
  linarith [Real.exp_one_lt_d9]

end FractalComparativeStatics

/-! ### 4. Power-Law Latency Costs and Canonical fBM Non-Vacuity Witness -/

section PowerLawLatencyAndWitness

/-- Expected profit under fBM scaling with power-law latency cost `L(n) = λ (T / Δ) ^ α`:
`R_lat(Δ) = κ T Δ ^ (H - 1) - T s̄ / Δ - λ T ^ α Δ ^ (-α)`. -/
noncomputable def fbmLatencyProfit (H kappa T sBar lam alpha Delta : ℝ) : ℝ :=
  kappa * T * Delta ^ (H - 1) - T * sBar / Delta - lam * T ^ alpha * Delta ^ (-alpha)

/-- Definitional expansion of `fbmLatencyProfit`. -/
theorem fbmLatencyProfit_def (H kappa T sBar lam alpha Delta : ℝ) :
    fbmLatencyProfit H kappa T sBar lam alpha Delta =
      kappa * T * Delta ^ (H - 1) - T * sBar / Delta - lam * T ^ alpha * Delta ^ (-alpha) :=
  rfl

/-- Derivative of `fbmLatencyProfit` on `(0, ∞)`:
`R_lat'(Δ) = κ T (H - 1) Δ ^ (H - 2) + T s̄ Δ ^ (-2) + λ α T ^ α Δ ^ (-α - 1)`. -/
theorem hasDerivAt_fbmLatencyProfit (H kappa T sBar lam alpha : ℝ) {Delta : ℝ}
    (hDelta : 0 < Delta) :
    HasDerivAt (fbmLatencyProfit H kappa T sBar lam alpha)
      (kappa * T * (H - 1) * Delta ^ (H - 2) + T * sBar * Delta ^ (-2 : ℝ) +
        lam * alpha * T ^ alpha * Delta ^ (-alpha - 1)) Delta := by
  have hbase : HasDerivAt (fbmExpectedProfit H kappa T sBar 0)
      (kappa * T * (H - 1) * Delta ^ (H - 2) + T * sBar * Delta ^ (-2 : ℝ)) Delta :=
    hasDerivAt_fbmExpectedProfit H kappa T sBar 0 hDelta
  have hlat : HasDerivAt (fun x : ℝ ↦ lam * T ^ alpha * x ^ (-alpha))
      (lam * T ^ alpha * ((-alpha) * Delta ^ (-alpha - 1))) Delta :=
    (Real.hasDerivAt_rpow_const (Or.inl hDelta.ne')).const_mul (lam * T ^ alpha)
  convert hbase.sub hlat using 1
  · ext x
    change kappa * T * x ^ (H - 1) - T * sBar / x - lam * T ^ alpha * x ^ (-alpha) =
      (kappa * T * x ^ (H - 1) - T * sBar / x - 0) - lam * T ^ alpha * x ^ (-alpha)
    ring
  · ring

/-- **First-order condition for power-law latency costs**: for `0 < T` and `0 < Δ`,
`R_lat'(Δ) = 0 ↔ κ (1 - H) Δ ^ H = s̄ + λ α T ^ (α - 1) Δ ^ (1 - α)`. -/
theorem fbmLatencyProfit_foc_iff (H kappa : ℝ) {T : ℝ} (hT : 0 < T) (sBar lam alpha : ℝ)
    {Delta : ℝ} (hDelta : 0 < Delta) :
    deriv (fbmLatencyProfit H kappa T sBar lam alpha) Delta = 0 ↔
      kappa * (1 - H) * Delta ^ H =
        sBar + lam * alpha * T ^ (alpha - 1) * Delta ^ (1 - alpha) := by
  rw [(hasDerivAt_fbmLatencyProfit H kappa T sBar lam alpha hDelta).deriv]
  have hT_pow : T ^ alpha = T * T ^ (alpha - 1) := by
    conv_lhs => rw [show alpha = 1 + (alpha - 1) by ring, Real.rpow_add hT, Real.rpow_one]
  have hD1 : Delta ^ (H - 2) = Delta ^ H * Delta ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hDelta]
    congr 1
  have hD2 : Delta ^ (-alpha - 1) = Delta ^ (1 - alpha) * Delta ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hDelta]
    congr 1
    ring
  have hfac :
      kappa * T * (H - 1) * Delta ^ (H - 2) + T * sBar * Delta ^ (-2 : ℝ) +
          lam * alpha * T ^ alpha * Delta ^ (-alpha - 1) =
        (T * Delta ^ (-2 : ℝ)) *
          ((sBar + lam * alpha * T ^ (alpha - 1) * Delta ^ (1 - alpha)) -
            kappa * (1 - H) * Delta ^ H) := by
    rw [hT_pow, hD1, hD2]
    ring
  rw [hfac, mul_eq_zero]
  have hpos : T * Delta ^ (-2 : ℝ) ≠ 0 :=
    mul_ne_zero hT.ne' (Real.rpow_pos_of_pos hDelta _).ne'
  simp only [hpos, false_or, sub_eq_zero]
  exact eq_comm

/-- Linear latency closed form (`α = 1`): when `α = 1`, `fbmLatencyProfit` reduces to
`fbmExpectedProfit` with effective spread `s̄ + λ`, so `Δ^* = ((s̄ + λ) / (κ (1 - H))) ^ (1 / H)`
is the unique global maximizer on `(0, ∞)`. -/
theorem fbmLatencyProfit_opt_alpha_one {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa T sBar lam : ℝ} (hkappa : 0 < kappa) (hT : 0 < T) (hsBar : 0 ≤ sBar)
    (hlam : 0 < lam) :
    ∃! DeltaStar ∈ Set.Ioi (0 : ℝ),
      ∀ Delta ∈ Set.Ioi (0 : ℝ),
        fbmLatencyProfit H kappa T sBar lam 1 Delta ≤
          fbmLatencyProfit H kappa T sBar lam 1 DeltaStar := by
  have heq : fbmLatencyProfit H kappa T sBar lam 1 =
      fbmExpectedProfit H kappa T (sBar + lam) 0 := by
    ext Delta
    simp only [fbmLatencyProfit_def, fbmExpectedProfit_def, Real.rpow_one, Real.rpow_neg_one,
      sub_zero]
    ring
  rw [heq]
  exact existsUnique_globalMax_fbmExpectedProfit hH0 hH1 hkappa hT (by linarith) 0

/-- **Existence and uniqueness of the optimal trading interval under general power-law latency
costs**: for `0 < H < 1`, `0 < T`, `0 ≤ s̄`, `0 < κ`, `0 < λ`, and `1 ≤ α`, there exists a
unique `Δ^* > 0` maximizing `R_lat(Δ)` on `(0, ∞)`. -/
theorem existsUnique_globalMax_fbmLatencyProfit {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {kappa T sBar lam alpha : ℝ} (hkappa : 0 < kappa) (hT : 0 < T) (hsBar : 0 ≤ sBar)
    (hlam : 0 < lam) (halpha : 1 ≤ alpha) :
    ∃! DeltaStar ∈ Set.Ioi (0 : ℝ),
      ∀ Delta ∈ Set.Ioi (0 : ℝ),
        fbmLatencyProfit H kappa T sBar lam alpha Delta ≤
          fbmLatencyProfit H kappa T sBar lam alpha DeltaStar := by
  have h1H : 0 < 1 - H := sub_pos.mpr hH1
  have halpha_pos : 0 < alpha := by linarith
  let g : ℝ → ℝ := fun x ↦
    kappa * (1 - H) * x ^ H - (sBar + lam * alpha * T ^ (alpha - 1) * x ^ (1 - alpha))
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    refine (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hH0.le)).sub ?_
    exact continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)))
  have hg_smono : StrictMonoOn g (Set.Ioi 0) := by
    intro x hx y hy hxy
    dsimp only [g]
    have hxpow : x ^ H < y ^ H := Real.rpow_lt_rpow hx.le hxy hH0
    have hypow : y ^ (1 - alpha) ≤ x ^ (1 - alpha) := by
      rcases halpha.eq_or_lt with rfl | hgt
      · simp
      · rw [show 1 - alpha = -(alpha - 1) by ring, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _)).mpr
          (Real.rpow_le_rpow hx.le hxy.le (sub_pos.mpr hgt).le)
    have hcoeff1 : 0 < kappa * (1 - H) := mul_pos hkappa h1H
    have hcoeff2 : 0 ≤ lam * alpha * T ^ (alpha - 1) := by positivity
    nlinarith
  have hex_lo : ∃ a ∈ Set.Ioi (0 : ℝ), g a < 0 := by
    have h1 : 0 < (sBar + lam * alpha * T ^ (alpha - 1)) / (kappa * (1 - H)) :=
      div_pos (by positivity) (mul_pos hkappa h1H)
    let a :=
      min (1 / 2) (((sBar + lam * alpha * T ^ (alpha - 1)) / (kappa * (1 - H))) ^ (1 / H) / 2)
    have ha_pos : 0 < a := lt_min (by norm_num) (half_pos (Real.rpow_pos_of_pos h1 _))
    have ha_le1 : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have ha_lt_rpow : a < ((sBar + lam * alpha * T ^ (alpha - 1)) / (kappa * (1 - H))) ^ (1 / H) :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self (Real.rpow_pos_of_pos h1 _))
    refine ⟨a, ha_pos, ?_⟩
    dsimp only [g]
    have haH : a ^ H < (sBar + lam * alpha * T ^ (alpha - 1)) / (kappa * (1 - H)) := by
      calc a ^ H
          < (((sBar + lam * alpha * T ^ (alpha - 1)) / (kappa * (1 - H))) ^ (1 / H)) ^ H :=
            Real.rpow_lt_rpow ha_pos.le ha_lt_rpow hH0
        _ = (sBar + lam * alpha * T ^ (alpha - 1)) / (kappa * (1 - H)) := by
            rw [← Real.rpow_mul h1.le, one_div_mul_cancel hH0.ne', Real.rpow_one]
    rw [lt_div_iff₀ (mul_pos hkappa h1H)] at haH
    have ha1alpha : 1 ≤ a ^ (1 - alpha) := by
      rcases halpha.eq_or_lt with rfl | hgt
      · simp
      · rw [show 1 - alpha = -(alpha - 1) by ring, Real.rpow_neg ha_pos.le]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos ha_pos _)).mpr
          (Real.rpow_le_one ha_pos.le ha_le1 (sub_pos.mpr hgt).le)
    have hcoeff2 : 0 ≤ lam * alpha * T ^ (alpha - 1) := by positivity
    nlinarith
  have hex_hi : ∃ b ∈ Set.Ioi (0 : ℝ), 0 < g b := by
    have h1 : 0 < (sBar + lam * alpha * T ^ (alpha - 1) + 1) / (kappa * (1 - H)) :=
      div_pos (by positivity) (mul_pos hkappa h1H)
    let b := max 2 (((sBar + lam * alpha * T ^ (alpha - 1) + 1) / (kappa * (1 - H))) ^ (1 / H))
    have hb_pos : 0 < b := lt_of_lt_of_le two_pos (le_max_left _ _)
    have hb_ge1 : 1 ≤ b := le_trans one_le_two (le_max_left _ _)
    have hb_ge_rpow :
        ((sBar + lam * alpha * T ^ (alpha - 1) + 1) / (kappa * (1 - H))) ^ (1 / H) ≤ b :=
      le_max_right _ _
    refine ⟨b, hb_pos, ?_⟩
    dsimp only [g]
    have hbH : (sBar + lam * alpha * T ^ (alpha - 1) + 1) / (kappa * (1 - H)) ≤ b ^ H := by
      calc (sBar + lam * alpha * T ^ (alpha - 1) + 1) / (kappa * (1 - H))
          = (((sBar + lam * alpha * T ^ (alpha - 1) + 1) / (kappa * (1 - H))) ^ (1 / H)) ^ H := by
            rw [← Real.rpow_mul h1.le, one_div_mul_cancel hH0.ne', Real.rpow_one]
        _ ≤ b ^ H := Real.rpow_le_rpow (Real.rpow_nonneg h1.le _) hb_ge_rpow hH0.le
    rw [div_le_iff₀ (mul_pos hkappa h1H)] at hbH
    have hb1alpha : b ^ (1 - alpha) ≤ 1 := by
      rcases halpha.eq_or_lt with rfl | hgt
      · simp
      · rw [show 1 - alpha = -(alpha - 1) by ring, Real.rpow_neg hb_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hb_ge1 (sub_pos.mpr hgt).le)
    have hcoeff2 : 0 ≤ lam * alpha * T ^ (alpha - 1) := by positivity
    nlinarith
  obtain ⟨a, ha, hga⟩ := hex_lo
  obtain ⟨b, hb, hgb⟩ := hex_hi
  have hab : a ≤ b := by
    by_contra hlt
    exact not_lt_of_ge (hg_smono.monotoneOn hb ha (not_le.mp hlt).le) (hga.trans hgb)
  have hsub_Ioi : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g a) (g b) := ⟨hga.le, hgb.le⟩
  obtain ⟨DeltaStar, hDeltaStar_mem, hg_zero⟩ :=
    intermediate_value_Icc hab (hg_cont.mono hsub_Ioi) h0_mem
  have hDeltaStar_pos : 0 < DeltaStar := lt_of_lt_of_le ha hDeltaStar_mem.1
  have hdiff : DifferentiableOn ℝ (fbmLatencyProfit H kappa T sBar lam alpha) (Set.Ioi 0) :=
    fun x hx ↦
      (hasDerivAt_fbmLatencyProfit H kappa T sBar lam alpha hx)
        |>.differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (fbmLatencyProfit H kappa T sBar lam alpha) (Set.Ioi 0) :=
    hdiff.continuousOn
  have hderiv_eq : ∀ x : ℝ, 0 < x →
      deriv (fbmLatencyProfit H kappa T sBar lam alpha) x = -(T * x ^ (-2 : ℝ)) * g x := by
    intro x hx
    rw [(hasDerivAt_fbmLatencyProfit H kappa T sBar lam alpha hx).deriv]
    have hT_pow : T ^ alpha = T * T ^ (alpha - 1) := by
      conv_lhs => rw [show alpha = 1 + (alpha - 1) by ring, Real.rpow_add hT, Real.rpow_one]
    have hD1 : x ^ (H - 2) = x ^ H * x ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hx]
      congr 1
    have hD2 : x ^ (-alpha - 1) = x ^ (1 - alpha) * x ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hx]
      congr 1
      ring
    dsimp only [g]
    rw [hT_pow, hD1, hD2]
    ring
  have hsmono : StrictMonoOn (fbmLatencyProfit H kappa T sBar lam alpha)
      (Set.Ioc 0 DeltaStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 DeltaStar)
      (hcont.mono Set.Ioc_subset_Ioi_self) fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    rw [hderiv_eq x hx.1]
    have hgx : g x < 0 := by
      rw [← hg_zero]
      exact hg_smono hx.1 hDeltaStar_pos hx.2
    have hfac : 0 < T * x ^ (-2 : ℝ) := mul_pos hT (Real.rpow_pos_of_pos hx.1 _)
    nlinarith
  have hsanti : StrictAntiOn (fbmLatencyProfit H kappa T sBar lam alpha)
      (Set.Ici DeltaStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici DeltaStar)
      (hcont.mono (Set.Ici_subset_Ioi.mpr hDeltaStar_pos)) fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hxpos : 0 < x := hDeltaStar_pos.trans hx
    rw [hderiv_eq x hxpos]
    have hgx : 0 < g x := by
      rw [← hg_zero]
      exact hg_smono hDeltaStar_pos hxpos hx
    have hfac : 0 < T * x ^ (-2 : ℝ) := mul_pos hT (Real.rpow_pos_of_pos hxpos _)
    nlinarith
  have hstrict_max : ∀ Delta ∈ Set.Ioi (0 : ℝ), Delta ≠ DeltaStar →
      fbmLatencyProfit H kappa T sBar lam alpha Delta <
        fbmLatencyProfit H kappa T sBar lam alpha DeltaStar := by
    intro Delta hDelta hne
    rcases lt_trichotomy Delta DeltaStar with hlt | rfl | hgt
    · exact hsmono ⟨hDelta, hlt.le⟩ ⟨hDeltaStar_pos, le_rfl⟩ hlt
    · exact (hne rfl).elim
    · exact hsanti le_rfl hgt.le hgt
  refine ⟨DeltaStar, ⟨hDeltaStar_pos, fun Delta hDelta ↦ ?_⟩, fun Delta ⟨hDelta, hmax⟩ ↦ ?_⟩
  · by_cases heq : Delta = DeltaStar
    · subst heq
      exact le_rfl
    · exact (hstrict_max Delta hDelta heq).le
  · by_contra hne
    exact not_lt_of_ge (hmax DeltaStar hDeltaStar_pos) (hstrict_max Delta hDelta hne)

/-- **Intended-domain canonical stochastic witness**: on the canonical path space `ℝ≥0 → ℝ`,
there exists a continuous fractional Brownian motion `B` with Hurst exponent `H = 2 / 5`
satisfying the half-normal expected increment law and possessing a unique global optimal
trading interval `Δ^* = ((1 / 500) / ((1 / 2) * (3 / 5))) ^ (5 / 2)` for `T = 1`, `κ = 1 / 2`,
and `s̄ = 1 / 500`. -/
theorem exists_canonical_fbm_optimal_trading_model :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsFractionalBrownianMotion (2 / 5) B P ∧
      (∀ (s t : ℝ≥0) (Δ : ℝ), s ≤ t → (t : ℝ) - (s : ℝ) = Δ →
        ∫ ω, (1 / 2 * √(Real.pi / 2)) * |B t ω - B s ω| ∂P = (1 / 2) * Δ ^ (2 / 5 : ℝ)) ∧
      ∃! DeltaStar ∈ Set.Ioi (0 : ℝ),
        ∀ Delta ∈ Set.Ioi (0 : ℝ),
          fbmExpectedProfit (2 / 5) (1 / 2) 1 (1 / 500) 0 Delta ≤
            fbmExpectedProfit (2 / 5) (1 / 2) 1 (1 / 500) 0 DeltaStar := by
  obtain ⟨P, hP, B, hB, _, _, _⟩ :=
    exists_continuous_isFractionalBrownianMotion (H := 2 / 5) (by norm_num) (by norm_num)
  let sigma : ℝ := 1 / 2 * √(Real.pi / 2)
  have hkappa_eq : fbmKappa (2 / 5) sigma = 1 / 2 := by
    simp only [fbmKappa_def, sigma]
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hpi : Real.pi / 2 * (2 / Real.pi) = 1 := by
      field_simp [Real.pi_ne_zero]
    rw [hpi, Real.sqrt_one, mul_one]
  refine ⟨P, hP, B, hB, fun s t Δ hst hΔ ↦ ?_,
    existsUnique_globalMax_fbmExpectedProfit (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) 0⟩
  rw [expected_abs_fbm_increment_eq (by norm_num) hB hst hΔ, hkappa_eq]

end PowerLawLatencyAndWitness

end Papers.arxiv_2510_24467
