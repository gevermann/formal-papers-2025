module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moustapha Pemy, Na Zhang, "Minimal
   Shortfall Strategies for Liquidation of a Basket of Stocks using Reinforcement Learning",
   arXiv:2502.07868 (v1), https://arxiv.org/abs/2502.07868v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07868.ShortfallExecution

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Compiling Counterexamples for Source Statement Discrepancies

This module records concrete counterexamples on genuine carriers from `TradingModel` and
`ShortfallExecution` verifying the five minor statement and typographical discrepancies in
compiled `LiquidationBasketofStocks.tex` (`arXiv:2502.07868v1`),
documented in `README.md#formalization-notes`:

1. **Double sum in price dynamics** (`\label{dynamics}`, line 185): summing the diffusion term
   over both `i` and `j` instead of `j` alone produces the wrong next-step price even for a
   diagonal volatility matrix.
2. **Omitted time-step factor `τ` in tracking-error drift** (`\label{error dynamics}`, line 432):
   omitting `τ` in `τ * sBar i * (f_i(a_{i,k}) + μ_i)` violates `x_{i,k+1} = S_{i,k+1} - sBar i`
   whenever `τ ≠ 1`.
3. **Final-time index `x_{i,k}` vs summand index `x_{i,j}` in expected shortfall**
   (`\label{shortfalli_trackingerror}`, line 440): evaluating `x_{i,k}` instead of `x_{i,j}` inside
   `∑_{j=1}^k E[a_{i,j} x_{i,j}]` disagrees with `\label{shortfalli}` when `x_{i,k}` changes after
   execution.
4. **Cumulative shortfall `F_n = F_K` vs `F_n = 0` after liquidation** (proof of Theorem 3.2,
   line 594): once `a_{i,j} = 0` for `j > K`, the cumulative shortfall `F_n` stabilizes at `F_K`
   rather than resetting to `0`, while its one-period increment `F_n - F_{n-1}` vanishes.
5. **Asymmetry in printed 6-stock covariance matrix** (Section 5, lines 653–659): entry `(2, 5)`
   (`-0.012 × 10⁻⁸`) differs by a factor of `10` from entry `(5, 2)` (`-0.12 × 10⁻⁸`).

## Main declarations

- `erratum_double_sum_priceStep_ne`: counterexample to the double-sum diffusion index in
  `\label{dynamics}`.
- `erratum_omitted_tau_trackingError_ne`: counterexample to the omitted `τ` factor in
  `\label{error dynamics}`.
- `erratum_shortfall_index_ne`: counterexample to the `x_{i,k}` index typo in
  `\label{shortfalli_trackingerror}`.
- `erratum_cumulative_shortfall_nonzero_after_horizon`: counterexample showing `F_n = F_K ≠ 0`
  (while `F_n - F_{n-1} = 0`) after liquidation completes.
- `erratum_sixStockCov_not_symmetric`: verification that `sixStockCov 1 4 ≠ sixStockCov 4 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07868

/-- **Discrepancy 1** (`\label{dynamics}`, line 185): for a diagonal volatility matrix
`σ = diag(1, 2)` on `n = 2` stocks with `τ = 1`, `μ = 0`, `λ = 0`, `s₀ = (1, 1)`, `a = 0`, and
`ξ = (1, 1)`, the single-sum transition `priceStep` gives `S_{0,1} = 2`, whereas summing over
both `i` and `j` gives `1 + (1 + 2) = 4 ≠ 2`. -/
theorem erratum_double_sum_priceStep_ne :
    let p : BasketPriceParams 2 :=
      { τ := 1
        hτ := zero_lt_one
        mu := 0
        sigma := !![1, 0; 0, 2]
        lam := 0
        hlam := fun _ ↦ ⟨by norm_num, by norm_num⟩ }
    let s₀ : Fin 2 → ℝ := ![1, 1]
    let a : Fin 2 → ℝ := 0
    let xi : Fin 2 → ℝ := ![1, 1]
    let doubleSumStep : ℝ :=
      s₀ 0 + p.τ * (linearImpact (p.lam 0) (a 0) + p.mu 0) * s₀ 0 +
        Real.sqrt p.τ * (∑ i : Fin 2, ∑ j : Fin 2, p.sigma i j * xi j) * s₀ 0
    priceStep p s₀ a xi 0 = 2 ∧ doubleSumStep = 4 ∧ priceStep p s₀ a xi 0 ≠ doubleSumStep := by
  intro p s₀ a xi doubleSumStep
  have h1 : priceStep p s₀ a xi 0 = 2 := by
    simp [priceStep_apply, p, s₀, a, xi, Fin.sum_univ_two]
    norm_num
  have h2 : doubleSumStep = 4 := by
    simp [doubleSumStep, p, s₀, a, xi, Fin.sum_univ_two]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-- **Discrepancy 2** (`\label{error dynamics}`, line 432): for `n = 1` stock with `τ = 1 / 2`,
`μ₀ = 1`, `σ = 0`, `λ₀ = 0`, arrival price `sBar 0 = 1`, initial price `s₀ 0 = 1` (so
`x_{0,0} = 0`), `a_0 = 0`, and `ξ_0 = 0`, the true next tracking error is `1 / 2`, whereas omitting
`τ` from the constant drift term yields `1 ≠ 1 / 2`. -/
theorem erratum_omitted_tau_trackingError_ne :
    let p : BasketPriceParams 1 :=
      { τ := 1 / 2
        hτ := by norm_num
        mu := fun _ ↦ 1
        sigma := 0
        lam := 0
        hlam := fun _ ↦ ⟨by norm_num, by norm_num⟩ }
    let s₀ : Fin 1 → ℝ := fun _ ↦ 1
    let sBar : Fin 1 → ℝ := fun _ ↦ 1
    let a : ℕ → Fin 1 → ℝ := 0
    let xi : ℕ → Fin 1 → ℝ := 0
    let x₀ : ℝ := trackingError (priceTrajectory p s₀ a xi) sBar 0 0
    let omittedTauStep : ℝ :=
      x₀ + p.τ * (linearImpact (p.lam 0) (a 0 0) + p.mu 0) * x₀ +
        Real.sqrt p.τ * (∑ j : Fin 1, p.sigma 0 j * xi 0 j) * x₀ +
        sBar 0 * (linearImpact (p.lam 0) (a 0 0) + p.mu 0) +
        sBar 0 * Real.sqrt p.τ * (∑ j : Fin 1, p.sigma 0 j * xi 0 j)
    trackingError (priceTrajectory p s₀ a xi) sBar 1 0 = 1 / 2 ∧
      omittedTauStep = 1 ∧
      trackingError (priceTrajectory p s₀ a xi) sBar 1 0 ≠ omittedTauStep := by
  intro p s₀ sBar a xi x₀ omittedTauStep
  have hx0 : x₀ = 0 := by simp [x₀, trackingError_apply, s₀, sBar]
  have h1 : trackingError (priceTrajectory p s₀ a xi) sBar 1 0 = 1 / 2 := by
    rw [(trackingError_recurrence p s₀ sBar a xi).2 0 0]
    simp [trackingErrorStep_apply, p, sBar, a, xi]
    norm_num
  have h2 : omittedTauStep = 1 := by
    simp [omittedTauStep, hx0, p, sBar, a, xi]
  exact ⟨h1, h2, by linarith⟩

/-- **Discrepancy 3** (`\label{shortfalli_trackingerror}`, line 440): for `n = 1` stock and a
deterministic trajectory with `a_{0,1} = 1`, `a_{0,2} = 0`, `S_{0,1} = 2`, `S_{0,2} = 1`, and
`sBar 0 = 1` (so `x_{0,1} = 1` and `x_{0,2} = 0`), the expected shortfall at `k = 2` is `1`,
whereas replacing `x_{0,j}` by `x_{0,2}` gives `0 ≠ 1`. -/
theorem erratum_shortfall_index_ne :
    let P : MeasureTheory.Measure Unit := MeasureTheory.Measure.dirac ()
    let a : Unit → ℕ → Fin 1 → ℝ := fun _ j _ ↦ if j = 1 then 1 else 0
    let S : Unit → ℕ → Fin 1 → ℝ := fun _ j _ ↦ if j = 1 then 2 else 1
    let sBar : Fin 1 → ℝ := fun _ ↦ 1
    let printedFormula : ℝ :=
      ∑ j ∈ Finset.Icc 1 2, ∫ ω, a ω j 0 * trackingError (S ω) sBar 2 0 ∂P
    stockExpectedShortfall P a S sBar 0 2 = 1 ∧
      printedFormula = 0 ∧
      stockExpectedShortfall P a S sBar 0 2 ≠ printedFormula := by
  intro P a S sBar printedFormula
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have h1 : stockExpectedShortfall P a S sBar 0 2 = 1 := by
    simp [stockExpectedShortfall_apply, hIcc, P, a, S, sBar]
    norm_num
  have h2 : printedFormula = 0 := by
    simp [printedFormula, trackingError_apply, hIcc, P, a, S, sBar]
  exact ⟨h1, h2, by linarith⟩

/-- **Discrepancy 4** (Proof of Theorem 3.2, line 594): when trading stops after `K = 1`
(`a_{0,1} = 1`, `a_{0,j} = 0` for `j > 1`) with `x_{0,1} = 1`, the cumulative shortfall at
`n = 2 > 1` remains `F_2 = 1 ≠ 0` while the one-period increment `F_2 - F_1 = 0`. -/
theorem erratum_cumulative_shortfall_nonzero_after_horizon :
    let P : MeasureTheory.Measure Unit := MeasureTheory.Measure.dirac ()
    let a : Unit → ℕ → Fin 1 → ℝ := fun _ j _ ↦ if j = 1 then 1 else 0
    let S : Unit → ℕ → Fin 1 → ℝ := fun _ j _ ↦ if j = 1 then 2 else 1
    let sBar : Fin 1 → ℝ := fun _ ↦ 1
    basketExpectedShortfall P a S sBar 2 = 1 ∧
      basketExpectedShortfall P a S sBar 2 - basketExpectedShortfall P a S sBar 1 = 0 ∧
      basketExpectedShortfall P a S sBar 2 ≠ 0 := by
  intro P a S sBar
  have hIcc2 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  have hF1 : basketExpectedShortfall P a S sBar 1 = 1 := by
    simp [basketExpectedShortfall_apply, stockExpectedShortfall_apply, P, a, S, sBar]
    norm_num
  have hF2 : basketExpectedShortfall P a S sBar 2 = 1 := by
    simp [basketExpectedShortfall_apply, stockExpectedShortfall_apply, hIcc2, P, a, S, sBar]
    norm_num
  exact ⟨hF2, by linarith, by linarith⟩

/-- **Discrepancy 5** (Section 5, lines 653–659): in the printed `6 × 6` covariance matrix
`sixStockCov`, entry `(1, 4)` (`-0.012 × 10⁻⁸`) differs from entry `(4, 1)` (`-0.12 × 10⁻⁸`). -/
theorem erratum_sixStockCov_not_symmetric :
    sixStockCov 1 4 = -0.012 * (10 : ℝ) ^ (-8 : ℤ) ∧
      sixStockCov 4 1 = -0.12 * (10 : ℝ) ^ (-8 : ℤ) ∧
      sixStockCov 1 4 ≠ sixStockCov 4 1 := by
  have h14 : sixStockCov 1 4 = -0.012 * (10 : ℝ) ^ (-8 : ℤ) := by
    simp
    norm_num
  have h41 : sixStockCov 4 1 = -0.12 * (10 : ℝ) ^ (-8 : ℤ) := by
    simp
    norm_num
  refine ⟨h14, h41, ?_⟩
  rw [h14, h41]
  norm_num

end Papers.arxiv_2502_07868
