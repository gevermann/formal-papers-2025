module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriel Barretto, Zachary Lubberts,
   "Limiting distributions of ratios of Binomial random variables", arXiv:2506.13071,
   https://arxiv.org/abs/2506.13071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Order.Filter.Prod
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2506_13071.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Parameter-Regime Filters and Compiled-Source Erratum Counterexample

Parameter-regime filters on `ℕ × ℕ` and a formal counterexample to the literal
exponent-transposed display in the main theorem of Barretto and Lubberts (*Limiting distributions
of ratios of Binomial random variables*, `arXiv:2506.13071`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_13071.bivariateRatioFilter_i`,
  `Papers.arxiv_2506_13071.bivariateRatioFilter_i_def`,
  `Papers.arxiv_2506_13071.bivariateRatioFilter_ii`,
  `Papers.arxiv_2506_13071.bivariateRatioFilter_ii_def`,
  `Papers.arxiv_2506_13071.bivariateRatioFilter_iii`,
  `Papers.arxiv_2506_13071.bivariateRatioFilter_iii_def`: restricted bivariate filters on `ℕ × ℕ`
  capturing the three asymptotic regimes `(n, m) → (∞, ∞)` with `m / n → ∞` (and
  `m * log m * n ^ (-3 / 2) → 0`), `m / n → α`, and `m / n → 0`.
- `Papers.arxiv_2506_13071.tendsto_fst_bivariateRatioFilter_i`,
  `Papers.arxiv_2506_13071.tendsto_snd_bivariateRatioFilter_i`,
  `Papers.arxiv_2506_13071.tendsto_div_bivariateRatioFilter_i`,
  `Papers.arxiv_2506_13071.tendsto_log_bivariateRatioFilter_i`,
  `Papers.arxiv_2506_13071.tendsto_fst_bivariateRatioFilter_ii`,
  `Papers.arxiv_2506_13071.tendsto_snd_bivariateRatioFilter_ii`,
  `Papers.arxiv_2506_13071.tendsto_div_bivariateRatioFilter_ii`,
  `Papers.arxiv_2506_13071.tendsto_fst_bivariateRatioFilter_iii`,
  `Papers.arxiv_2506_13071.tendsto_snd_bivariateRatioFilter_iii`,
  `Papers.arxiv_2506_13071.tendsto_div_bivariateRatioFilter_iii`: projection and ratio limit
  lemmas along the three filters.
- `Papers.arxiv_2506_13071.instIsCountablyGeneratedBivariateRatioFilter_i`,
  `Papers.arxiv_2506_13071.instIsCountablyGeneratedBivariateRatioFilter_ii`,
  `Papers.arxiv_2506_13071.instIsCountablyGeneratedBivariateRatioFilter_iii`,
  `Papers.arxiv_2506_13071.instNeBotBivariateRatioFilter_i`,
  `Papers.arxiv_2506_13071.neBot_bivariateRatioFilter_ii`,
  `Papers.arxiv_2506_13071.instNeBotBivariateRatioFilter_iii`: countable-generation and
  non-triviality (`Filter.NeBot`) instances for all three parameter-regime filters.
- `Papers.arxiv_2506_13071.binomialRatioLiteral_one_two_le_one`,
  `Papers.arxiv_2506_13071.not_tendstoInDistribution_binomialRatioLiteral`,
  `Papers.arxiv_2506_13071.exists_counterexample_literal_exponent_swap`,
  `Papers.arxiv_2506_13071.thm_main_literal_exponent_swap_counterexample`: deterministic bound,
  non-convergence in distribution to any Gaussian law, concrete product-space witness, and
  refutation of the literal exponent-transposed display `R = X ^ r / (X + Y) ^ s`.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{thm:main}`, regimes (i)--(iii)): `bivariateRatioFilter_i`,
    `bivariateRatioFilter_ii`, `bivariateRatioFilter_iii` and their projection and `Filter.NeBot`
    lemmas.
  - Section 2 (`\label{thm:main}`, literal display `R = X ^ r / (X + Y) ^ s`):
    `binomialRatioLiteral_one_two_le_one`, `not_tendstoInDistribution_binomialRatioLiteral`,
    `exists_counterexample_literal_exponent_swap`, `thm_main_literal_exponent_swap_counterexample`.

## Formalization Notes

- In `main.tex`, the displayed definition writes
  `R = X ^ r / (X + Y) ^ s` instead of `R = X ^ s / (X + Y) ^ r` (which appears in the Abstract,
  Section 1, Section 2 prose, Section 3, and the conclusions of
  `\label{thm:main}`). For `r = 1`, `s = 2`, `p = 1 / 2`, `α = 1`, and independent
  `Binomial(k + 1, 1 / 2)` variables `X k, Y k`, we have `X k / (X k + Y k) ^ 2 ≤ 1` pointwise,
  so the literal scaled statistic `(k + 1) ^ (-1 / 2) * (X k / (X k + Y k) ^ 2 - (k + 1) / 4)`
  diverges uniformly to `-∞` and cannot converge in distribution to any Gaussian law.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_13071

/-! ### Bivariate Restricted Filters on `ℕ × ℕ` -/

/-- Bivariate parameter-regime filter on `ℕ × ℕ` for the regime where `n → ∞`, `m → ∞`,
`m / n → ∞`, and `m * log m * n ^ (-(3 : ℝ) / 2) → 0`. -/
def bivariateRatioFilter_i : Filter (ℕ × ℕ) :=
  Filter.atTop ×ˢ Filter.atTop ⊓
    Filter.comap (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) / (nm.1 : ℝ)) Filter.atTop ⊓
    Filter.comap
      (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) * Real.log (nm.2 : ℝ) * (nm.1 : ℝ) ^ (-(3 : ℝ) / 2))
      (𝓝 0)

/-- Definitional unfolding of `bivariateRatioFilter_i`. -/
theorem bivariateRatioFilter_i_def :
    bivariateRatioFilter_i =
      Filter.atTop ×ˢ Filter.atTop ⊓
        Filter.comap (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) / (nm.1 : ℝ)) Filter.atTop ⊓
        Filter.comap
          (fun nm : ℕ × ℕ ↦
            (nm.2 : ℝ) * Real.log (nm.2 : ℝ) * (nm.1 : ℝ) ^ (-(3 : ℝ) / 2))
          (𝓝 0) :=
  rfl

/-- Bivariate parameter-regime filter on `ℕ × ℕ` for the proportional regime where `n → ∞`,
`m → ∞`, and `m / n → α`. -/
def bivariateRatioFilter_ii (α : ℝ) : Filter (ℕ × ℕ) :=
  Filter.atTop ×ˢ Filter.atTop ⊓
    Filter.comap (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) / (nm.1 : ℝ)) (𝓝 α)

/-- Definitional unfolding of `bivariateRatioFilter_ii`. -/
theorem bivariateRatioFilter_ii_def (α : ℝ) :
    bivariateRatioFilter_ii α =
      Filter.atTop ×ˢ Filter.atTop ⊓
        Filter.comap (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) / (nm.1 : ℝ)) (𝓝 α) :=
  rfl

/-- Bivariate parameter-regime filter on `ℕ × ℕ` for the regime where `n → ∞`, `m → ∞`, and
`m / n → 0`. -/
def bivariateRatioFilter_iii : Filter (ℕ × ℕ) :=
  Filter.atTop ×ˢ Filter.atTop ⊓
    Filter.comap (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) / (nm.1 : ℝ)) (𝓝 0)

/-- Definitional unfolding of `bivariateRatioFilter_iii`. -/
theorem bivariateRatioFilter_iii_def :
    bivariateRatioFilter_iii =
      Filter.atTop ×ˢ Filter.atTop ⊓
        Filter.comap (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) / (nm.1 : ℝ)) (𝓝 0) :=
  rfl

/-- First coordinate `n` tends to `Filter.atTop` along `bivariateRatioFilter_i`. -/
theorem tendsto_fst_bivariateRatioFilter_i :
    Filter.Tendsto Prod.fst bivariateRatioFilter_i Filter.atTop :=
  Filter.tendsto_fst.mono_left (inf_le_left.trans inf_le_left)

/-- Second coordinate `m` tends to `Filter.atTop` along `bivariateRatioFilter_i`. -/
theorem tendsto_snd_bivariateRatioFilter_i :
    Filter.Tendsto Prod.snd bivariateRatioFilter_i Filter.atTop :=
  Filter.tendsto_snd.mono_left (inf_le_left.trans inf_le_left)

/-- Ratio `m / n` tends to `Filter.atTop` along `bivariateRatioFilter_i`. -/
theorem tendsto_div_bivariateRatioFilter_i :
    Filter.Tendsto (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) / (nm.1 : ℝ))
      bivariateRatioFilter_i Filter.atTop :=
  Filter.tendsto_comap.mono_left (inf_le_left.trans inf_le_right)

/-- Logarithmic remainder scale `m * log m * n ^ (-(3 : ℝ) / 2)` tends to `0` along
`bivariateRatioFilter_i`. -/
theorem tendsto_log_bivariateRatioFilter_i :
    Filter.Tendsto
      (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) * Real.log (nm.2 : ℝ) * (nm.1 : ℝ) ^ (-(3 : ℝ) / 2))
      bivariateRatioFilter_i (𝓝 0) :=
  Filter.tendsto_comap.mono_left inf_le_right

/-- First coordinate `n` tends to `Filter.atTop` along `bivariateRatioFilter_ii α`. -/
theorem tendsto_fst_bivariateRatioFilter_ii (α : ℝ) :
    Filter.Tendsto Prod.fst (bivariateRatioFilter_ii α) Filter.atTop :=
  Filter.tendsto_fst.mono_left inf_le_left

/-- Second coordinate `m` tends to `Filter.atTop` along `bivariateRatioFilter_ii α`. -/
theorem tendsto_snd_bivariateRatioFilter_ii (α : ℝ) :
    Filter.Tendsto Prod.snd (bivariateRatioFilter_ii α) Filter.atTop :=
  Filter.tendsto_snd.mono_left inf_le_left

/-- Ratio `m / n` tends to `α` along `bivariateRatioFilter_ii α`. -/
theorem tendsto_div_bivariateRatioFilter_ii (α : ℝ) :
    Filter.Tendsto (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) / (nm.1 : ℝ))
      (bivariateRatioFilter_ii α) (𝓝 α) :=
  Filter.tendsto_comap.mono_left inf_le_right

/-- First coordinate `n` tends to `Filter.atTop` along `bivariateRatioFilter_iii`. -/
theorem tendsto_fst_bivariateRatioFilter_iii :
    Filter.Tendsto Prod.fst bivariateRatioFilter_iii Filter.atTop :=
  Filter.tendsto_fst.mono_left inf_le_left

/-- Second coordinate `m` tends to `Filter.atTop` along `bivariateRatioFilter_iii`. -/
theorem tendsto_snd_bivariateRatioFilter_iii :
    Filter.Tendsto Prod.snd bivariateRatioFilter_iii Filter.atTop :=
  Filter.tendsto_snd.mono_left inf_le_left

/-- Ratio `m / n` tends to `0` along `bivariateRatioFilter_iii`. -/
theorem tendsto_div_bivariateRatioFilter_iii :
    Filter.Tendsto (fun nm : ℕ × ℕ ↦ (nm.2 : ℝ) / (nm.1 : ℝ))
      bivariateRatioFilter_iii (𝓝 0) :=
  Filter.tendsto_comap.mono_left inf_le_right

/-- Countably generated filter instance for `bivariateRatioFilter_i`. -/
instance instIsCountablyGeneratedBivariateRatioFilter_i :
    Filter.IsCountablyGenerated bivariateRatioFilter_i := by
  rw [bivariateRatioFilter_i_def]
  infer_instance

/-- Countably generated filter instance for `bivariateRatioFilter_ii α`. -/
instance instIsCountablyGeneratedBivariateRatioFilter_ii (α : ℝ) :
    Filter.IsCountablyGenerated (bivariateRatioFilter_ii α) := by
  rw [bivariateRatioFilter_ii_def]
  infer_instance

/-- Countably generated filter instance for `bivariateRatioFilter_iii`. -/
instance instIsCountablyGeneratedBivariateRatioFilter_iii :
    Filter.IsCountablyGenerated bivariateRatioFilter_iii := by
  rw [bivariateRatioFilter_iii_def]
  infer_instance

/-- Non-triviality (`Filter.NeBot`) of `bivariateRatioFilter_i`, witnessed by
`k ↦ (k ^ 4 + 1, k ^ 5 + 1)`. -/
instance instNeBotBivariateRatioFilter_i : Filter.NeBot bivariateRatioFilter_i := by
  let u : ℕ → ℕ × ℕ := fun k ↦ (k ^ 4 + 1, k ^ 5 + 1)
  have hfst : Filter.Tendsto (fun k : ℕ ↦ k ^ 4 + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ 1) (tendsto_pow_atTop (by norm_num))
  have hsnd : Filter.Tendsto (fun k : ℕ ↦ k ^ 5 + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ 1) (tendsto_pow_atTop (by norm_num))
  have hdiv :
      Filter.Tendsto (fun k : ℕ ↦ ((k ^ 5 + 1 : ℕ) : ℝ) / ((k ^ 4 + 1 : ℕ) : ℝ))
        Filter.atTop Filter.atTop := by
    have hhalf : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / 2) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' Filter.atTop ?_ hhalf
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (Nat.one_le_cast.mpr hk)
    push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pow_pos hk_pos 4]
  have hlog :
      Filter.Tendsto
        (fun k : ℕ ↦
          ((k ^ 5 + 1 : ℕ) : ℝ) * Real.log ((k ^ 5 + 1 : ℕ) : ℝ) *
            ((k ^ 4 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2))
        Filter.atTop (𝓝 0) := by
    have hpow_neg :
        Filter.Tendsto (fun k : ℕ ↦ (20 * (2 : ℝ) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 : ℝ) / 2))
          Filter.atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, neg_div] using h0.const_mul (20 * (2 : ℝ) ^ (1 / 2 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow_neg ?_ ?_
    · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hy1 : (1 : ℝ) ≤ ((k ^ 5 + 1 : ℕ) : ℝ) := by
        push_cast
        linarith [pow_pos hk_pos 5]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hy1))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      have hk_pos : (0 : ℝ) < k := by linarith
      set y : ℝ := ((k ^ 5 + 1 : ℕ) : ℝ)
      have hy_eq : y = (k : ℝ) ^ 5 + 1 := by
        dsimp [y]
        push_cast
        ring
      have hy_pos : 0 < y := by positivity
      have hy_le : y ≤ 2 * (k : ℝ) ^ 5 := by
        rw [hy_eq]
        linarith [one_le_pow₀ hk1 (n := 5)]
      have hy_le2 : y ≤ (2 * (k : ℝ)) ^ 5 := by
        calc y ≤ 2 * (k : ℝ) ^ 5 := hy_le
          _ ≤ 32 * (k : ℝ) ^ 5 := by nlinarith [pow_pos hk_pos 5]
          _ = (2 * (k : ℝ)) ^ 5 := by ring
      have hy_rpow_pos : 0 < y ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hy_pos _
      have hlog_y : Real.log y ≤ 10 * (2 * (k : ℝ)) ^ (1 / 2 : ℝ) := by
        have h1 : Real.log (y ^ (1 / 10 : ℝ)) = (1 / 10 : ℝ) * Real.log y :=
          Real.log_rpow hy_pos (1 / 10)
        have h2 : Real.log (y ^ (1 / 10 : ℝ)) ≤ y ^ (1 / 10 : ℝ) :=
          (Real.log_le_sub_one_of_pos hy_rpow_pos).trans (sub_le_self _ zero_le_one)
        have h5 : (2 * (k : ℝ)) ^ (5 : ℕ) = (2 * (k : ℝ)) ^ (5 : ℝ) :=
          (Real.rpow_natCast (2 * (k : ℝ)) 5).symm
        have h3 : y ^ (1 / 10 : ℝ) ≤ (2 * (k : ℝ)) ^ (1 / 2 : ℝ) := by
          calc y ^ (1 / 10 : ℝ)
              ≤ ((2 * (k : ℝ)) ^ (5 : ℕ)) ^ (1 / 10 : ℝ) :=
                Real.rpow_le_rpow hy_pos.le hy_le2 (by norm_num)
            _ = ((2 * (k : ℝ)) ^ (5 : ℝ)) ^ (1 / 10 : ℝ) := by rw [h5]
            _ = (2 * (k : ℝ)) ^ ((5 : ℝ) * (1 / 10 : ℝ)) := by
                rw [← Real.rpow_mul (by positivity)]
            _ = (2 * (k : ℝ)) ^ (1 / 2 : ℝ) := by norm_num
        linarith
      have hx_rpow :
          ((k ^ 4 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤ (k : ℝ) ^ (-6 : ℝ) := by
        have hx_le : (k : ℝ) ^ 4 ≤ ((k ^ 4 + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        have h4 : (k : ℝ) ^ (4 : ℕ) = (k : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast (k : ℝ) 4).symm
        calc ((k ^ 4 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)
            ≤ ((k : ℝ) ^ (4 : ℕ)) ^ (-(3 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (pow_pos hk_pos 4) hx_le (by norm_num)
          _ = ((k : ℝ) ^ (4 : ℝ)) ^ (-(3 : ℝ) / 2) := by rw [h4]
          _ = (k : ℝ) ^ ((4 : ℝ) * (-(3 : ℝ) / 2)) := by
              rw [← Real.rpow_mul hk_pos.le]
          _ = (k : ℝ) ^ (-6 : ℝ) := by norm_num
      have hy_ge1 : 1 ≤ y := by
        rw [hy_eq]
        linarith [one_le_pow₀ hk1 (n := 5)]
      have hprod1 :
          y * Real.log y ≤ (2 * (k : ℝ) ^ 5) * (10 * (2 * (k : ℝ)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul hy_le hlog_y (Real.log_nonneg hy_ge1) (by positivity)
      have hprod2 :
          y * Real.log y * ((k ^ 4 + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤
            (2 * (k : ℝ) ^ 5) * (10 * (2 * (k : ℝ)) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (-6 : ℝ) :=
        mul_le_mul hprod1 hx_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      refine hprod2.trans_eq ?_
      have h2k : (2 * (k : ℝ)) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by norm_num) hk_pos.le
      have hk5 : (k : ℝ) ^ 5 = (k : ℝ) ^ (5 : ℝ) := (Real.rpow_natCast (k : ℝ) 5).symm
      rw [h2k, hk5]
      calc (2 * (k : ℝ) ^ (5 : ℝ)) * (10 * ((2 : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ))) *
            (k : ℝ) ^ (-6 : ℝ)
          = (20 * (2 : ℝ) ^ (1 / 2 : ℝ)) *
              ((k : ℝ) ^ (5 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-6 : ℝ)) := by ring
        _ = (20 * (2 : ℝ) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 : ℝ) / 2) := by
            congr 1
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
            norm_num
  have hu : Filter.Tendsto u Filter.atTop bivariateRatioFilter_i := by
    rw [bivariateRatioFilter_i_def, Filter.tendsto_inf, Filter.tendsto_inf,
      Filter.tendsto_prod_iff', Filter.tendsto_comap_iff, Filter.tendsto_comap_iff]
    exact ⟨⟨⟨hfst, hsnd⟩, hdiv⟩, hlog⟩
  exact hu.neBot

/-- Non-triviality (`Filter.NeBot`) of `bivariateRatioFilter_ii α` for `0 < α`, witnessed by
`k ↦ (k + 1, Nat.ceil (α * (k + 1)))`. -/
theorem neBot_bivariateRatioFilter_ii {α : ℝ} (hα : 0 < α) :
    Filter.NeBot (bivariateRatioFilter_ii α) := by
  let u : ℕ → ℕ × ℕ := fun k ↦ (k + 1, Nat.ceil (α * ((k : ℝ) + 1)))
  have hfst : Filter.Tendsto (fun k : ℕ ↦ k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 1) tendsto_id
  have hsnd : Filter.Tendsto (fun k : ℕ ↦ Nat.ceil (α * ((k : ℝ) + 1)))
      Filter.atTop Filter.atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    have hlin : Filter.Tendsto (fun k : ℕ ↦ α * ((k : ℝ) + 1)) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop :=
        tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
      exact h1.const_mul_atTop hα
    have hle : (fun k : ℕ ↦ α * ((k : ℝ) + 1)) ≤
        fun k : ℕ ↦ (Nat.ceil (α * ((k : ℝ) + 1)) : ℝ) :=
      fun k ↦ Nat.le_ceil (α * ((k : ℝ) + 1))
    exact tendsto_atTop_mono hle hlin
  have hdiv :
      Filter.Tendsto
        (fun k : ℕ ↦ (Nat.ceil (α * ((k : ℝ) + 1)) : ℝ) / ((k + 1 : ℕ) : ℝ))
        Filter.atTop (𝓝 α) := by
    have hupper : Filter.Tendsto (fun k : ℕ ↦ α + 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 α) := by
      have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hceil : α * ((k : ℝ) + 1) ≤ (Nat.ceil (α * ((k : ℝ) + 1)) : ℝ) := Nat.le_ceil _
      push_cast
      rw [le_div_iff₀ hk_pos]
      exact hceil
    · intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hceil : (Nat.ceil (α * ((k : ℝ) + 1)) : ℝ) < α * ((k : ℝ) + 1) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      push_cast
      rw [div_le_iff₀ hk_pos]
      calc (Nat.ceil (α * ((k : ℝ) + 1)) : ℝ)
          ≤ α * ((k : ℝ) + 1) + 1 := hceil.le
        _ = (α + 1 / ((k : ℝ) + 1)) * ((k : ℝ) + 1) := by
            field_simp [hk_pos.ne']
  have hu : Filter.Tendsto u Filter.atTop (bivariateRatioFilter_ii α) := by
    rw [bivariateRatioFilter_ii_def, Filter.tendsto_inf, Filter.tendsto_prod_iff',
      Filter.tendsto_comap_iff]
    exact ⟨⟨hfst, hsnd⟩, hdiv⟩
  exact hu.neBot

/-- Non-triviality (`Filter.NeBot`) of `bivariateRatioFilter_iii`, witnessed by
`k ↦ (k ^ 2 + 1, k + 1)`. -/
instance instNeBotBivariateRatioFilter_iii : Filter.NeBot bivariateRatioFilter_iii := by
  let u : ℕ → ℕ × ℕ := fun k ↦ (k ^ 2 + 1, k + 1)
  have hfst : Filter.Tendsto (fun k : ℕ ↦ k ^ 2 + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ 1) (tendsto_pow_atTop (by norm_num))
  have hsnd : Filter.Tendsto (fun k : ℕ ↦ k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 1) tendsto_id
  have hdiv :
      Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / ((k ^ 2 + 1 : ℕ) : ℝ))
        Filter.atTop (𝓝 0) := by
    have hupper : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k : ℝ)) Filter.atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      have hk_pos : (0 : ℝ) < k := by linarith
      push_cast
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      nlinarith
  have hu : Filter.Tendsto u Filter.atTop bivariateRatioFilter_iii := by
    rw [bivariateRatioFilter_iii_def, Filter.tendsto_inf, Filter.tendsto_prod_iff',
      Filter.tendsto_comap_iff]
    exact ⟨⟨hfst, hsnd⟩, hdiv⟩
  exact hu.neBot

/-! ### Compiled-Source Erratum Counterexample -/

/-- Deterministic pointwise upper bound `x ^ 1 / (x + y) ^ 2 ≤ 1` for all natural numbers
`x` and `y`. -/
theorem binomialRatioLiteral_one_two_le_one (x y : ℕ) :
    binomialRatioFun 1 2 (x : ℝ) (y : ℝ) ≤ 1 := by
  rw [binomialRatioFun_def]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have hx1 : (1 : ℝ) ≤ x := Nat.one_le_cast.mpr hx
    have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    have hxy1 : (1 : ℝ) ≤ (x : ℝ) + y := by linarith
    have hpow : (x : ℝ) ≤ ((x : ℝ) + y) ^ 2 := by nlinarith
    rw [Real.rpow_one,
      show ((x : ℝ) + y) ^ (2 : ℝ) = ((x : ℝ) + y) ^ 2 by norm_cast]
    exact (div_le_one (by positivity)).mpr hpow

private def lowerCutoffBCF (M : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (min 1 (M + 1 - x)), by fun_prop⟩ 1 fun x y ↦ by
      change dist (max 0 (min 1 (M + 1 - x))) (max 0 (min 1 (M + 1 - y))) ≤ 1
      have hx0 : 0 ≤ max 0 (min 1 (M + 1 - x)) := le_max_left _ _
      have hx1 : max 0 (min 1 (M + 1 - x)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hy0 : 0 ≤ max 0 (min 1 (M + 1 - y)) := le_max_left _ _
      have hy1 : max 0 (min 1 (M + 1 - y)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      rw [Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith

private theorem lowerCutoffBCF_apply (M x : ℝ) :
    lowerCutoffBCF M x = max 0 (min 1 (M + 1 - x)) :=
  rfl

private theorem lowerCutoffBCF_eq_one {M x : ℝ} (hx : x ≤ M) :
    lowerCutoffBCF M x = 1 := by
  rw [lowerCutoffBCF_apply]
  have h1 : (1 : ℝ) ≤ M + 1 - x := by linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private theorem lowerCutoffBCF_eq_zero {M x : ℝ} (hx : M + 1 ≤ x) :
    lowerCutoffBCF M x = 0 := by
  rw [lowerCutoffBCF_apply]
  have h0 : M + 1 - x ≤ 0 := by linarith
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private theorem norm_lowerCutoffBCF_le_one (M x : ℝ) :
    ‖lowerCutoffBCF M x‖ ≤ 1 := by
  rw [lowerCutoffBCF_apply, Real.norm_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

/-- For `r = 1`, `s = 2`, `p = 1 / 2`, and `n k = m k = k + 1`, the exponent-transposed scaled
quantity `((k + 1) ^ (r - s + 1 / 2)) * (X k ^ r / (X k + Y k) ^ s - ((k + 1) ^ s /
(2 * (k + 1)) ^ r) * p ^ (s - r))` diverges uniformly to `-∞` and therefore cannot converge
in distribution along `Filter.atTop` to any centered Gaussian random variable. -/
theorem not_tendstoInDistribution_binomialRatioLiteral
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
    (X Y : (k : ℕ) → Ω k → ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (v : ℝ≥0) {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) P') :
    ¬ TendstoInDistribution
        (fun (k : ℕ) (ω : Ω k) ↦ ((k + 1 : ℝ) ^ ((1 : ℝ) - 2 + 1 / 2)) *
          (binomialRatioLiteral 1 2 (X k) (Y k) ω -
            ((k + 1 : ℝ) ^ (2 : ℝ) / ((k + 1 : ℝ) + (k + 1 : ℝ)) ^ (1 : ℝ)) *
              ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) ^ ((2 : ℝ) - 1)))
        Filter.atTop Z P P' := by
  intro hW
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let W : (k : ℕ) → Ω k → ℝ := fun k ω ↦
    ((k + 1 : ℝ) ^ ((1 : ℝ) - 2 + 1 / 2)) *
      (binomialRatioLiteral 1 2 (X k) (Y k) ω -
        ((k + 1 : ℝ) ^ (2 : ℝ) / ((k + 1 : ℝ) + (k + 1 : ℝ)) ^ (1 : ℝ)) *
          (p : ℝ) ^ ((2 : ℝ) - 1))
  change TendstoInDistribution W Filter.atTop Z P P' at hW
  let b : ℕ → ℝ := fun k ↦
    ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * (1 - ((k : ℝ) + 1) / 4)
  have hW_le : ∀ (k : ℕ) (ω : Ω k), W k ω ≤ b k := by
    intro k ω
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlit : binomialRatioLiteral 1 2 (X k) (Y k) ω ≤ 1 := by
      rw [binomialRatioLiteral_def]
      exact binomialRatioLiteral_one_two_le_one (X k ω) (Y k ω)
    have hcenter :
        ((k + 1 : ℝ) ^ (2 : ℝ) / ((k + 1 : ℝ) + (k + 1 : ℝ)) ^ (1 : ℝ)) *
          (p : ℝ) ^ ((2 : ℝ) - 1) = ((k : ℝ) + 1) / 4 := by
      have hp_val : (p : ℝ) = 1 / 2 := rfl
      rw [hp_val]
      norm_num
      field_simp [hk_pos.ne']
      ring
    have hexp : (1 : ℝ) - 2 + 1 / 2 = -(1 / 2 : ℝ) := by norm_num
    dsimp [W, b]
    rw [hexp, hcenter]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hlit _) (Real.rpow_nonneg hk_pos.le _)
  have hb_bot : Filter.Tendsto b Filter.atTop Filter.atBot := by
    have hupper :
        Filter.Tendsto (fun k : ℕ ↦ 1 - Real.sqrt ((k : ℝ) + 1) / 4)
          Filter.atTop Filter.atBot := by
      have hsqrt : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt ((k : ℝ) + 1))
          Filter.atTop Filter.atTop :=
        Real.tendsto_sqrt_atTop.comp
          (tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
      rw [Filter.tendsto_atBot]
      intro M
      obtain ⟨K, hK⟩ :=
        Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hsqrt (4 * (1 - M)))
      refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      linarith [hK k hk]
    refine tendsto_atBot_mono (fun k ↦ ?_) hupper
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    set s : ℝ := Real.sqrt ((k : ℝ) + 1)
    have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hk1
    have hs_pos : 0 < s := by linarith
    have hs_sq : (k : ℝ) + 1 = s * s := (Real.mul_self_sqrt hk_pos.le).symm
    have hrpow : ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
      rw [Real.rpow_neg hk_pos.le, ← Real.sqrt_eq_rpow]
    have hb_eq : b k = s⁻¹ - s / 4 := by
      dsimp [b]
      rw [hrpow, hs_sq]
      field_simp [hs_pos.ne']
    rw [hb_eq]
    exact sub_le_sub_right (inv_le_one_of_one_le₀ hs1) _
  have hint_Z : ∀ M : ℝ, ∫ ω, lowerCutoffBCF M (Z ω) ∂P' = 1 := by
    intro M
    have htend := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hW.forall_aemeasurable hZ.aemeasurable).mp hW (lowerCutoffBCF M)
    have hev : ∀ᶠ k in Filter.atTop,
        (1 : ℝ) = ∫ ω, lowerCutoffBCF M (W k ω) ∂(P k) := by
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atBot.mp hb_bot M)
      refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hpt : ∀ ω : Ω k, lowerCutoffBCF M (W k ω) = 1 := fun ω ↦
        lowerCutoffBCF_eq_one ((hW_le k ω).trans (hK k hk))
      simp_rw [hpt]
      simp
    exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev)
  have hdom :
      Filter.Tendsto (fun j : ℕ ↦ ∫ ω, lowerCutoffBCF (-(j : ℝ)) (Z ω) ∂P')
        Filter.atTop (𝓝 (∫ _ : Ω', (0 : ℝ) ∂P')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ (lowerCutoffBCF (-(j : ℝ))).continuous.aestronglyMeasurable.comp_aemeasurable
        hZ.aemeasurable)
      (integrable_const 1)
      (fun j ↦ ae_of_all P' fun ω ↦ norm_lowerCutoffBCF_le_one (-(j : ℝ)) (Z ω))
      (ae_of_all P' fun ω ↦ ?_)
    obtain ⟨J, hJ⟩ := exists_nat_ge (1 - Z ω)
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨J, fun j hj ↦ ?_⟩)
    have hj' : (J : ℝ) ≤ j := Nat.cast_le.mpr hj
    exact (lowerCutoffBCF_eq_zero (by linarith)).symm
  have h10 : (1 : ℝ) = 0 := by
    have hconst : Filter.Tendsto
        (fun j : ℕ ↦ ∫ ω, lowerCutoffBCF (-(j : ℝ)) (Z ω) ∂P') Filter.atTop (𝓝 1) := by
      simp_rw [hint_Z]
      exact tendsto_const_nhds
    rw [integral_zero] at hdom
    exact tendsto_nhds_unique hconst hdom
  norm_num at h10

/-- Concrete independent product-space counterexample demonstrating that the literal
exponent-transposed display in the main theorem fails to converge in distribution to any Gaussian
law even when all parameter and independence assumptions hold. -/
theorem exists_counterexample_literal_exponent_swap.{u} :
    ∃ (r s : ℝ) (p : unitInterval) (α : ℝ) (n m : ℕ → ℕ)
      (Ω : ℕ → Type) (mΩ : ∀ k, MeasurableSpace (Ω k))
      (P : (k : ℕ) → @Measure (Ω k) (mΩ k))
      (hP : ∀ k, @IsProbabilityMeasure (Ω k) (mΩ k) (P k))
      (X Y : (k : ℕ) → Ω k → ℕ),
      0 < r ∧ 0 < s ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < α ∧
        Filter.Tendsto (fun k ↦ (n k, m k)) Filter.atTop (bivariateRatioFilter_ii α) ∧
        (∀ k, @HasLaw (Ω k) ℕ (mΩ k) inferInstance (X k) Bin(n k, p) (P k)) ∧
        (∀ k, @HasLaw (Ω k) ℕ (mΩ k) inferInstance (Y k) Bin(m k, p) (P k)) ∧
        (∀ k, @IndepFun (Ω k) ℕ ℕ (mΩ k) inferInstance inferInstance (X k) (Y k) (P k)) ∧
        ∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
          (v : ℝ≥0) {Z : Ω' → ℝ},
          HasLaw Z (gaussianReal 0 v) P' →
          ¬ @TendstoInDistribution ℕ ℝ Ω' Ω mΩ inferInstance inferInstance inferInstance
              inferInstance
              (fun (k : ℕ) (ω : Ω k) ↦ ((n k : ℝ) ^ (r - s + 1 / 2)) *
                (binomialRatioLiteral r s (X k) (Y k) ω -
                  ((n k : ℝ) ^ s / ((n k : ℝ) + (m k : ℝ)) ^ r) * (p : ℝ) ^ (s - r)))
              Filter.atTop Z P hP P' inferInstance := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let P : (k : ℕ) → Measure (ℕ × ℕ) := fun k ↦ Bin(k + 1, p).prod Bin(k + 1, p)
  have hX : ∀ k, HasLaw (Prod.fst : ℕ × ℕ → ℕ) Bin(k + 1, p) (P k) := fun k ↦
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have hY : ∀ k, HasLaw (Prod.snd : ℕ × ℕ → ℕ) Bin(k + 1, p) (P k) := fun k ↦
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hXY : ∀ k, IndepFun (Prod.fst : ℕ × ℕ → ℕ) (Prod.snd : ℕ × ℕ → ℕ) (P k) := fun k ↦
    indepFun_prod measurable_id measurable_id
  refine ⟨1, 2, p, 1, fun k ↦ k + 1, fun k ↦ k + 1, fun _ ↦ ℕ × ℕ,
    fun _ ↦ inferInstance, P, fun _ ↦ inferInstance, fun _ ↦ Prod.fst, fun _ ↦ Prod.snd,
    zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one, ?_, hX, hY, hXY, ?_⟩
  · rw [bivariateRatioFilter_ii_def, Filter.tendsto_inf, Filter.tendsto_prod_iff',
      Filter.tendsto_comap_iff]
    refine ⟨⟨Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 1) tendsto_id,
      Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 1) tendsto_id⟩, ?_⟩
    dsimp only [Function.comp_def]
    have h1 : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) = fun _ ↦ 1 := by
      ext k
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact div_self hk
    rw [h1]
    exact tendsto_const_nhds
  · intro Ω' mΩ' P' hP' v Z hZ
    have hW_eq :
        (fun (k : ℕ) (ω : ℕ × ℕ) ↦ (((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) - 2 + 1 / 2)) *
          (binomialRatioLiteral 1 2 Prod.fst Prod.snd ω -
            (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) /
              (((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ (1 : ℝ)) *
              (p : ℝ) ^ ((2 : ℝ) - 1))) =
        (fun (k : ℕ) (ω : ℕ × ℕ) ↦ ((k + 1 : ℝ) ^ ((1 : ℝ) - 2 + 1 / 2)) *
          (binomialRatioLiteral 1 2 Prod.fst Prod.snd ω -
            ((k + 1 : ℝ) ^ (2 : ℝ) / ((k + 1 : ℝ) + (k + 1 : ℝ)) ^ (1 : ℝ)) *
              (p : ℝ) ^ ((2 : ℝ) - 1))) := by
      ext k ω
      push_cast
      rfl
    dsimp only
    rw [hW_eq]
    exact not_tendstoInDistribution_binomialRatioLiteral (fun _ ↦ Prod.fst) (fun _ ↦ Prod.snd) v hZ

/-- Refutation of the universal proportional-regime convergence statement for the literal
exponent-transposed display `R = X ^ r / (X + Y) ^ s` with the asymptotic variance formula of
the main theorem. -/
theorem thm_main_literal_exponent_swap_counterexample :
    ¬ (∀ (r s : ℝ), 0 < r → 0 < s →
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 →
      ∀ (α : ℝ), 0 < α →
      ∀ (n m : ℕ → ℕ),
        Filter.Tendsto (fun k ↦ (n k, m k)) Filter.atTop (bivariateRatioFilter_ii α) →
      ∀ {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)]
        {P : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)]
        {X Y : (k : ℕ) → Ω k → ℕ},
        (∀ k, HasLaw (X k) Bin(n k, p) (P k)) →
        (∀ k, HasLaw (Y k) Bin(m k, p) (P k)) →
        (∀ k, IndepFun (X k) (Y k) (P k)) →
      ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {Z : Ω' → ℝ}
        (hv : 0 ≤ (p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
          (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1)))),
        HasLaw Z
          (gaussianReal 0
            ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
              (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))), hv⟩)
          P' →
        TendstoInDistribution
          (fun (k : ℕ) (ω : Ω k) ↦ ((n k : ℝ) ^ (r - s + 1 / 2)) *
            (binomialRatioLiteral r s (X k) (Y k) ω -
              ((n k : ℝ) ^ s / ((n k : ℝ) + (m k : ℝ)) ^ r) * (p : ℝ) ^ (s - r)))
          Filter.atTop Z P P') := by
  intro hall
  obtain ⟨r, s, p, α, n, m, Ω, mΩ, P, hP, X, Y, hr, hs, hp0, hp1, hα, hnm, hX, hY, hXY, hnot⟩ :=
    exists_counterexample_literal_exponent_swap.{0}
  have hv : 0 ≤ (p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
      (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))) := by
    have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr hp1.le
    positivity
  let v : ℝ≥0 :=
    ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
      (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))), hv⟩
  have hid : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact hnot v hid (hall r s hr hs p hp0 hp1 α hα n m hnm hX hY hXY hv hid)

end Papers.arxiv_2506_13071
