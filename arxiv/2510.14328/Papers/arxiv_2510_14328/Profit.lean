/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Boubacar Bangoura, Saverio
   Bolognani, Nicolas Lanzetti, Florian Dörfler, "Hedging against Black Swans in Day-Ahead
   Energy Markets", arXiv:2510.14328 (v1), https://arxiv.org/abs/2510.14328, DOI:
   https://doi.org/10.1016/j.epsr.2026.113788. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14328.Defs

/-!
# Day-Ahead Profit Identities, Imbalance Bounds, and Lifted Equivalence

Properties of the hourly day-ahead wind producer profit function `\pi(n, x)` (`arXiv:2510.14328v1`,
Sections 2 and 4.4):

1. **Mean-forecast expectation identity**: `meanForecast f` equals the expectation under the
   uniform ensemble measure `MeasureTheory.uniformProbMeasure f`.
2. **Piecewise-linear profit rewriting**: under `x.rMinus ≤ x.rPlus`,
   `dayAheadProfit n x = n * x.s - max ((n - x.g) * x.rPlus) ((n - x.g) * x.rMinus)`, with a
   sharpness counterexample showing equality fails when `x.rPlus < x.rMinus`.
3. **Perfect-foresight benchmark and imbalance decomposition**: under `x.rMinus ≤ x.s ≤ x.rPlus`,
   hourly profit satisfies `dayAheadProfit n x ≤ x.g * x.s` (attained at `n = x.g`), with exact
   imbalance shortfall `(max (x.g - n) 0) * (x.s - x.rMinus) + (max (n - x.g) 0) * (x.rPlus - x.s)`.
4. **6D lifted equivalence and Lipschitz continuity**: `liftedProfit n (marketLiftVec x)` matches
   `dayAheadProfit n x` whenever `x.rMinus ≤ x.rPlus`, and `liftedLoss n ∘ WithLp.ofLp` is globally
   Lipschitz on `PiLp p (fun _ : Fin 6 ↦ ℝ)` for every `1 ≤ p`.
5. **Spike drawdown benchmark**: Finnish-scale numerical crash witness (`g = 10`, `n = 20`,
   `s = 40`, `r^- = -10`, `r^+ = 3000`) illustrating severe imbalance losses.

## Main declarations

- `Papers.arxiv_2510_14328.meanForecast_eq_integral_uniformProbMeasure`.
- `Papers.arxiv_2510_14328.dayAheadProfit_self`,
  `Papers.arxiv_2510_14328.dayAheadProfit_eq_sub_max`,
  `Papers.arxiv_2510_14328.exists_dayAheadProfit_ne_sub_max_of_lt`,
  `Papers.arxiv_2510_14328.dayAheadProfit_add_imbalance_eq`,
  `Papers.arxiv_2510_14328.dayAheadProfit_le_g_mul_s`.
- `Papers.arxiv_2510_14328.nominationLossVec₁_dot_marketLiftVec`,
  `Papers.arxiv_2510_14328.nominationLossVec₂_dot_marketLiftVec`,
  `Papers.arxiv_2510_14328.liftedProfit_marketLiftVec_eq`,
  `Papers.arxiv_2510_14328.lipschitzWith_liftedLoss`,
  `Papers.arxiv_2510_14328.lipschitzWith_liftedProfit`.
- `Papers.arxiv_2510_14328.finnishCrashProfit_witness`.

## Source correspondence

Source: `arXiv:2510.14328v1` (*Hedging against Black Swans in Day-Ahead Energy Markets*):

- Eq. `\eqref{eq:profit}` (`main.tex:120`):
  `dayAheadProfit_self`, `dayAheadProfit_add_imbalance_eq`.
- Price relationship `r^- < s < r^+` (`main.tex:125`): `dayAheadProfit_le_g_mul_s`.
- Ensemble mean forecast (`main.tex:136-140`): `meanForecast_eq_integral_uniformProbMeasure`.
- Piecewise-linear rewrite (`main.tex:329`): `dayAheadProfit_eq_sub_max`,
  `exists_dayAheadProfit_ne_sub_max_of_lt`.
- 6D piecewise-linear reformulation (`main.tex:362-365`):
  `nominationLossVec₁_dot_marketLiftVec`, `nominationLossVec₂_dot_marketLiftVec`,
  `liftedProfit_marketLiftVec_eq`, `lipschitzWith_liftedLoss`, `lipschitzWith_liftedProfit`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_14328

open MeasureTheory
open scoped ENNReal

/-! ### 1. Ensemble mean forecast and hourly imbalance structure -/

/-- The mean forecast over a finite ensemble `f : M → ℝ` coincides with the expectation of the
identity under the uniform ensemble measure `MeasureTheory.uniformProbMeasure f`. -/
theorem meanForecast_eq_integral_uniformProbMeasure {M : Type*} [Fintype M] (f : M → ℝ) :
    meanForecast f = ∫ y, y ∂uniformProbMeasure f := by
  rw [meanForecast_apply, integral_uniformProbMeasure]
  simp [smul_eq_mul]

/-- With exact generation foresight `n = x.g`, imbalance vanishes and profit equals `x.g * x.s`. -/
theorem dayAheadProfit_self (x : MarketOutcome) :
    dayAheadProfit x.g x = x.g * x.s := by
  simp [dayAheadProfit_apply]

/-- Piecewise-linear max representation of hourly profit (`main.tex:329`): whenever
`x.rMinus ≤ x.rPlus`, `π(n, x) = n * s - max ((n - g) * r^+) ((n - g) * r^-)`. -/
theorem dayAheadProfit_eq_sub_max (n : ℝ) {x : MarketOutcome} (hx : x.rMinus ≤ x.rPlus) :
    dayAheadProfit n x = n * x.s - max ((n - x.g) * x.rPlus) ((n - x.g) * x.rMinus) := by
  rw [dayAheadProfit_apply]
  rcases le_total n x.g with hng | hgn
  · have hsub1 : max (x.g - n) 0 = x.g - n := max_eq_left (sub_nonneg.mpr hng)
    have hsub2 : max (n - x.g) 0 = 0 := max_eq_right (sub_nonpos.mpr hng)
    have hmul : (n - x.g) * x.rPlus ≤ (n - x.g) * x.rMinus :=
      mul_le_mul_of_nonpos_left hx (sub_nonpos.mpr hng)
    rw [hsub1, hsub2, max_eq_right hmul]
    ring
  · have hsub1 : max (x.g - n) 0 = 0 := max_eq_right (sub_nonpos.mpr hgn)
    have hsub2 : max (n - x.g) 0 = n - x.g := max_eq_left (sub_nonneg.mpr hgn)
    have hmul : (n - x.g) * x.rMinus ≤ (n - x.g) * x.rPlus :=
      mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hgn)
    rw [hsub1, hsub2, max_eq_left hmul]
    ring

/-- Sharpness of `x.rMinus ≤ x.rPlus`: if `x.rPlus < x.rMinus` and `n ≠ x.g`, the signed piecewise
formula `n * x.s - max ((n - x.g) * x.rPlus) ((n - x.g) * x.rMinus)` strictly differs from
`dayAheadProfit n x`. -/
theorem exists_dayAheadProfit_ne_sub_max_of_lt {n : ℝ} {x : MarketOutcome}
    (hx : x.rPlus < x.rMinus) (hn : n ≠ x.g) :
    dayAheadProfit n x ≠ n * x.s - max ((n - x.g) * x.rPlus) ((n - x.g) * x.rMinus) := by
  rw [dayAheadProfit_apply]
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have hng_neg : n - x.g < 0 := sub_neg.mpr hlt
    have hsub1 : max (x.g - n) 0 = x.g - n := max_eq_left (sub_nonneg.mpr hlt.le)
    have hsub2 : max (n - x.g) 0 = 0 := max_eq_right hng_neg.le
    have hlt_mul : (n - x.g) * x.rMinus < (n - x.g) * x.rPlus :=
      mul_lt_mul_of_neg_left hx hng_neg
    rw [hsub1, hsub2, max_eq_left hlt_mul.le]
    intro heq
    have hzero : (n - x.g) * (x.rMinus - x.rPlus) = 0 := by linarith
    have hmul_neg : (n - x.g) * (x.rMinus - x.rPlus) < 0 :=
      mul_neg_of_neg_of_pos hng_neg (sub_pos.mpr hx)
    linarith
  · have hgn_pos : 0 < n - x.g := sub_pos.mpr hgt
    have hsub1 : max (x.g - n) 0 = 0 := max_eq_right (sub_nonpos.mpr hgt.le)
    have hsub2 : max (n - x.g) 0 = n - x.g := max_eq_left hgn_pos.le
    have hlt_mul : (n - x.g) * x.rPlus < (n - x.g) * x.rMinus :=
      mul_lt_mul_of_pos_left hx hgn_pos
    rw [hsub1, hsub2, max_eq_right hlt_mul.le]
    intro heq
    have hzero : (n - x.g) * (x.rMinus - x.rPlus) = 0 := by linarith
    have hmul_pos : 0 < (n - x.g) * (x.rMinus - x.rPlus) :=
      mul_pos hgn_pos (sub_pos.mpr hx)
    linarith

/-- Exact decomposition relative to perfect-foresight dispatch revenue `x.g * x.s`:
`dayAheadProfit n x` plus imbalance penalty equals `x.g * x.s`. -/
theorem dayAheadProfit_add_imbalance_eq (n : ℝ) (x : MarketOutcome) :
    dayAheadProfit n x +
        (max (x.g - n) 0 * (x.s - x.rMinus) + max (n - x.g) 0 * (x.rPlus - x.s)) =
      x.g * x.s := by
  rw [dayAheadProfit_apply]
  rcases le_total n x.g with hng | hgn
  · rw [max_eq_left (sub_nonneg.mpr hng), max_eq_right (sub_nonpos.mpr hng)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hgn), max_eq_left (sub_nonneg.mpr hgn)]
    ring

/-- Under the day-ahead price ordering `x.rMinus ≤ x.s ≤ x.rPlus`, profit never exceeds the
perfect-foresight revenue `x.g * x.s` for any nomination `n : ℝ`. -/
theorem dayAheadProfit_le_g_mul_s (n : ℝ) {x : MarketOutcome}
    (h1 : x.rMinus ≤ x.s) (h2 : x.s ≤ x.rPlus) :
    dayAheadProfit n x ≤ x.g * x.s := by
  have himb : 0 ≤ max (x.g - n) 0 * (x.s - x.rMinus) + max (n - x.g) 0 * (x.rPlus - x.s) :=
    add_nonneg (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr h1))
      (mul_nonneg (le_max_right _ _) (sub_nonneg.mpr h2))
  linarith [dayAheadProfit_add_imbalance_eq n x]

/-! ### 2. Six-dimensional lifted inner products and Lipschitz continuity -/

private lemma fin6_dotProduct (u v : Fin 6 → ℝ) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 := by
  simp [dotProduct, Fin.sum_univ_succ, Fin.isValue]
  ring

/-- Exact inner product of `nominationLossVec₁ n` with the lifted vector `marketLiftVec x`. -/
@[simp]
theorem nominationLossVec₁_dot_marketLiftVec (n : ℝ) (x : MarketOutcome) :
    nominationLossVec₁ n ⬝ᵥ marketLiftVec x = (n - x.g) * x.rPlus - n * x.s := by
  rw [fin6_dotProduct]
  simp only [nominationLossVec₁_zero, nominationLossVec₁_one, nominationLossVec₁_two,
    nominationLossVec₁_three, nominationLossVec₁_four, nominationLossVec₁_five,
    marketLiftVec_zero, marketLiftVec_one, marketLiftVec_two, marketLiftVec_three,
    marketLiftVec_four, marketLiftVec_five]
  ring

/-- Exact inner product of `nominationLossVec₂ n` with the lifted vector `marketLiftVec x`. -/
@[simp]
theorem nominationLossVec₂_dot_marketLiftVec (n : ℝ) (x : MarketOutcome) :
    nominationLossVec₂ n ⬝ᵥ marketLiftVec x = (n - x.g) * x.rMinus - n * x.s := by
  rw [fin6_dotProduct]
  simp only [nominationLossVec₂_zero, nominationLossVec₂_one, nominationLossVec₂_two,
    nominationLossVec₂_three, nominationLossVec₂_four, nominationLossVec₂_five,
    marketLiftVec_zero, marketLiftVec_one, marketLiftVec_two, marketLiftVec_three,
    marketLiftVec_four, marketLiftVec_five]
  ring

/-- Exact identity between 6D lifted profit at `marketLiftVec x` and 4D day-ahead profit
whenever `x.rMinus ≤ x.rPlus` (`main.tex:362-365`). -/
theorem liftedProfit_marketLiftVec_eq (n : ℝ) {x : MarketOutcome} (hx : x.rMinus ≤ x.rPlus) :
    liftedProfit n (marketLiftVec x) = dayAheadProfit n x := by
  rw [liftedProfit_eq_neg_max, nominationLossVec₁_dot_marketLiftVec,
    nominationLossVec₂_dot_marketLiftVec, dayAheadProfit_eq_sub_max n hx]
  have hmax : max ((n - x.g) * x.rPlus - n * x.s) ((n - x.g) * x.rMinus - n * x.s) =
      max ((n - x.g) * x.rPlus) ((n - x.g) * x.rMinus) - n * x.s :=
    max_sub_sub_right ((n - x.g) * x.rPlus) ((n - x.g) * x.rMinus) (n * x.s)
  rw [hmax]
  ring

/-- Global Lipschitz continuity of `liftedLoss n ∘ WithLp.ofLp` on `PiLp p (fun _ : Fin 6 ↦ ℝ)`.
-/
theorem lipschitzWith_liftedLoss (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℝ) :
    LipschitzWith
      (Finset.univ.sup fun j : Fin 2 ↦
        ‖Optimization.piLpDotFunctional p (nominationLossFamily n j)‖₊)
      (fun v : PiLp p (fun _ : Fin 6 ↦ ℝ) ↦ liftedLoss n (WithLp.ofLp v)) := by
  simpa only [liftedLoss_def, Pi.zero_apply, add_zero] using
    Optimization.lipschitzWith_finsetSup_dotProduct Finset.univ_nonempty p
      (nominationLossFamily n) 0

/-- Global Lipschitz continuity of `liftedProfit n ∘ WithLp.ofLp` on
`PiLp p (fun _ : Fin 6 ↦ ℝ)`. -/
theorem lipschitzWith_liftedProfit (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℝ) :
    LipschitzWith
      (Finset.univ.sup fun j : Fin 2 ↦
        ‖Optimization.piLpDotFunctional p (nominationLossFamily n j)‖₊)
      (fun v : PiLp p (fun _ : Fin 6 ↦ ℝ) ↦ liftedProfit n (WithLp.ofLp v)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [liftedProfit_def, liftedProfit_def, dist_neg_neg]
  exact (lipschitzWith_liftedLoss p n).dist_le_mul u v

/-! ### 3. Spike drawdown benchmark witness -/

/-- Non-vacuous Finnish-scale imbalance crash witness (`g = 10`, `n = 20`, `s = 40`, `r^- = -10`,
`r^+ = 3000`): exact generation yields profit `+400`, whereas over-nominating `20` produces a
drawdown of `-29200`, matched identically by `liftedProfit 20 (marketLiftVec x)`. -/
theorem finnishCrashProfit_witness :
    let x : MarketOutcome := ⟨10, 40, -10, 3000⟩
    dayAheadProfit 10 x = 400 ∧
      dayAheadProfit 20 x = -29200 ∧
      liftedProfit 20 (marketLiftVec x) = -29200 := by
  intro x
  have h1 : dayAheadProfit 10 x = 400 := by simp [x, dayAheadProfit_apply]; norm_num
  have h2 : dayAheadProfit 20 x = -29200 := by simp [x, dayAheadProfit_apply]; norm_num
  have h3 : liftedProfit 20 (marketLiftVec x) = -29200 := by
    rw [liftedProfit_marketLiftVec_eq 20 (by norm_num [x]), h2]
  exact ⟨h1, h2, h3⟩

end Papers.arxiv_2510_14328
