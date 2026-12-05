module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul A. Sanders, Robbin Bastiaansen, "Early
   warning of critical transitions: distinguishing tipping points from Turing destabilizations",
   arXiv:2510.01959, https://arxiv.org/abs/2510.01959. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01959.KlausmeierBifurcations

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytical Verification of Klausmeier Benchmark Regimes and Early-Warning Separation

This module formalizes under standard Lean axioms the quantitative parameter enclosures,
bifurcation regimes, and pre-bifurcation dominant-wavenumber separation for the benchmark extended
Klausmeier dryland ecosystem settings (`m = 1 / 2`, `h = 1 / 10`) studied by Paul A. Sanders and
Robbin Bastiaansen (`arXiv:2510.01959`, Sections 3.1–3.2, Section 4, Appendix A, and Appendix B):

1. **Saddle-node enclosure and global tipping regimes (`δ = 1 / 2` and `δ = 3 / 10`)**:
   tight rational enclosure `1.104987 < p_SN < 1.104988` at `m = 1 / 2, h = 1 / 10`; absence of
   Turing instability and Turing bifurcations for all `p > p_SN` both in the benchmark saddle-node
   tipping regime `δ = 1 / 2` (`δ = m`) and in the intermediate non-Turing regime `δ = 3 / 10`
   satisfying `klausmeierCriticalDiffusion (1 / 2) (1 / 10) = 25 / 101 < 3 / 10 < 1 / 2 = m`.
2. **Pattern-forming (`δ = 1 / 100`) and near-tipping (`δ = 1 / 10`) Turing thresholds**:
   existence, global uniqueness on `(p_SN, ∞)`, and sharp six-digit rational enclosures
   `p_T ∈ (1.633975, 1.633985)` at `δ = 1 / 100` (with global dispersion stability on `(p_T, ∞)`
   and Turing instability on `(p_SN, p_T)`, including explicit witnesses at `p = 3 / 2` and
   `p = 2`) and `p_T ∈ (1.114445, 1.114455)` at `δ = 1 / 10` (`0 < p_T - p_SN < 1 / 100`, with
   global dispersion stability on `(p_T, ∞)` and Turing instability on `(p_SN, p_T)`).
3. **Baseline `p = 6` early-warning separation and `δ = 1 / 10` dominant-wavenumber shift**:
   at baseline rainfall `p = 6` (where `klausmeierDKL < 0`), both `δ = 1 / 2` and `δ = 1 / 100`
   are dispersion-stable and share the identical homogeneous (`k = 0`) growth rate, yet `k_* = 0`
   is the unique dominant wavenumber for `δ = 1 / 2` whereas every dominant wavenumber satisfies
   `0 < k_*` for `δ = 1 / 100`; in the intermediate regime `δ = 1 / 10`, the dominant wavenumber
   shifts from `k_* = 0` at `p = 6` to `0 < k_*` at `p = 2`.

## Main declarations

* **Saddle-node enclosure & tipping regimes (`δ = 1 / 2` and `δ = 3 / 10`)**:
  `Papers.arxiv_2510_01959.klausmeierSaddleNodeP_benchmark_bounds`,
  `Papers.arxiv_2510_01959.benchmark_tipping_regime_no_turing`,
  `Papers.arxiv_2510_01959.benchmark_intermediate_no_turing_three_tenths`.
* **Pattern-forming (`δ = 1 / 100`) & intermediate (`δ = 1 / 10`) Turing thresholds**:
  `Papers.arxiv_2510_01959.exists_benchmark_turing_point_001`,
  `Papers.arxiv_2510_01959.existsUnique_benchmark_turing_point_001`,
  `Papers.arxiv_2510_01959.benchmark_turing_regime_dichotomy_001`,
  `Papers.arxiv_2510_01959.isTuringUnstable_benchmark_three_halves_001`,
  `Papers.arxiv_2510_01959.isDispersionStable_benchmark_two_001`,
  `Papers.arxiv_2510_01959.exists_benchmark_turing_point_01`,
  `Papers.arxiv_2510_01959.existsUnique_benchmark_turing_point_01`,
  `Papers.arxiv_2510_01959.benchmark_intermediate_regime_dichotomy_01`.
* **Pre-bifurcation early-warning separation & dominant-wavenumber shift**:
  `Papers.arxiv_2510_01959.klausmeierDisc_baseline_six_bounds`,
  `Papers.arxiv_2510_01959.klausmeierDKL_baseline_six_neg`,
  `Papers.arxiv_2510_01959.baseline_klausmeier_early_warning_separation`,
  `Papers.arxiv_2510_01959.intermediate_regime_dominant_wavenumber_shift`.

## Source correspondence

* `main.tex`, Sections 3.1–3.2 (`\label{sec:method_model}`, lines 288–296, Table
  `\label{tab:experiments_final}`):
  benchmark parameters `m = 0.5, h = 0.1`, tipping case `δ = 0.5` (`p_SN ≈ 1.10499`), Turing case
  `δ = 0.01` (`p_T ≈ 1.63398`), intermediate case `δ = 0.1`, and baseline rainfall `p = 6`.
* `main.tex`, Section 4 (`\label{sec:Results}`, lines 391–397) and
  Appendix B Figure `\label{fig:Early_warning_shift}` (lines 978–983): critical rainfall values
  `p_c = 1.63398` (`δ = 0.01`), `p_c = 1.11445` (`δ = 0.1`), and `p_c = 1.10499` (`δ = 0.5`),
  together with the shift between `k_* = 0` and `k_* > 0` at `δ = 0.1`.
* `main.tex`, Appendix A (`\label{app:analysis_klausmeier}`,
  `(A.7)`–`(A.8)`, lines 494–500): Klausmeier Turing conditions `\label{Eq:Turing_condition_1}` and
  `\label{Eq:Turing_condition_2}` evaluated on the benchmark parameter sets.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Set
open scoped ContDiff Topology

namespace Papers.arxiv_2510_01959

/-! ### 1. Saddle-Node Enclosure and Tipping Regimes (`m = 1 / 2`, `h = 1 / 10`) -/

/-- Tight rational enclosure `1.104987 < klausmeierSaddleNodeP (1 / 2) (1 / 10) < 1.104988` of the
benchmark saddle-node rainfall threshold. -/
theorem klausmeierSaddleNodeP_benchmark_bounds :
    1104987 / 1000000 < klausmeierSaddleNodeP (1 / 2) (1 / 10) ∧
      klausmeierSaddleNodeP (1 / 2) (1 / 10) < 1104988 / 1000000 := by
  rw [klausmeierSaddleNodeP_def]
  have hlo : 1004987 / 1000000 < Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) < 1004988 / 1000000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- **Benchmark Saddle-Node Tipping Regime (`δ = 1 / 2`)**: at `m = 1 / 2, h = 1 / 10, δ = 1 / 2`,
for every rainfall `p > klausmeierSaddleNodeP (1 / 2) (1 / 10)`, the upper vegetated state is
linearly dispersion-stable across all wavenumbers, never Turing unstable, and admits no positive
critical Turing wavenumber. -/
theorem benchmark_tipping_regime_no_turing {p : ℝ}
    (hp : klausmeierSaddleNodeP (1 / 2) (1 / 10) < p) :
    IsDispersionStable (klausmeierVegJacobian p (1 / 2) (1 / 10)) (1 / 2) ∧
      ¬ TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p (1 / 2) (1 / 10)) (1 / 2) ∧
      ¬ ∃ k_c > 0,
          IsCriticalBifurcationWavenumber (klausmeierVegJacobian p (1 / 2) (1 / 10)) (1 / 2) k_c :=
  isDispersionStable_klausmeier_of_le (by norm_num) (by norm_num) (by norm_num) le_rfl hp

/-- **Sub-Mortality Non-Turing Witness (`δ = 3 / 10`)**: at `m = 1 / 2, h = 1 / 10`, the critical
diffusivity ratio is `klausmeierCriticalDiffusion (1 / 2) (1 / 10) = 25 / 101`, so `δ = 3 / 10`
satisfies `klausmeierCriticalDiffusion (1 / 2) (1 / 10) < 3 / 10 < 1 / 2 = m`, admits no Turing
bifurcation point `p_T > klausmeierSaddleNodeP (1 / 2) (1 / 10)`, and is linearly dispersion-stable
(and never Turing unstable) for every `p > klausmeierSaddleNodeP (1 / 2) (1 / 10)`. -/
theorem benchmark_intermediate_no_turing_three_tenths :
    klausmeierCriticalDiffusion (1 / 2) (1 / 10) = 25 / 101 ∧
      klausmeierCriticalDiffusion (1 / 2) (1 / 10) < 3 / 10 ∧
      (3 / 10 : ℝ) < 1 / 2 ∧
      (∀ p > klausmeierSaddleNodeP (1 / 2) (1 / 10),
        IsDispersionStable (klausmeierVegJacobian p (1 / 2) (1 / 10)) (3 / 10) ∧
          ¬ TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p (1 / 2) (1 / 10)) (3 / 10)) ∧
      ¬ ∃ p_T > klausmeierSaddleNodeP (1 / 2) (1 / 10),
          ∃ k_c > 0, IsCriticalBifurcationWavenumber
            (klausmeierVegJacobian p_T (1 / 2) (1 / 10)) (3 / 10) k_c := by
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hh : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hm_le : (1 / 2 : ℝ) ≤ 2 + 2 * (1 / 10 : ℝ) ^ 2 := by norm_num
  have hδ : (0 : ℝ) < 3 / 10 := by norm_num
  have hcrit : klausmeierCriticalDiffusion (1 / 2) (1 / 10) = 25 / 101 := by
    rw [klausmeierCriticalDiffusion_def]; norm_num
  have hlt : klausmeierCriticalDiffusion (1 / 2) (1 / 10) < 3 / 10 := by rw [hcrit]; norm_num
  refine ⟨hcrit, hlt, by norm_num,
    fun p hp ↦ klausmeier_stability_of_criticalDiffusion_le hm hh hm_le hlt.le hp, ?_⟩
  rw [exists_klausmeier_turing_point_iff hm hh hm_le hδ]
  exact not_lt_of_gt hlt

/-! ### 2. Turing Bifurcation Enclosures and Global Regime Dichotomies (`δ = 1 / 100`, `1 / 10`) -/

private lemma one_sub_mul_dKL_sub_abs_aKL {p m h δ : ℝ} (hm : 0 < m) (hh : 0 ≤ h)
    (hp : klausmeierSaddleNodeP m h ≤ p) :
    let v₂ := (klausmeierVegState2 p m h).2
    (1 - h * v₂) * (klausmeierDKL p m h - δ * |klausmeierAKL p m h|) =
      m * (1 - 2 * h * v₂) - δ * (1 + v₂ ^ 2) * (1 - h * v₂) := by
  intro v₂
  have h1hv₂ : 1 - h * v₂ ≠ 0 := (one_sub_mul_klausmeierVegState2_snd_pos hm hh hp).ne'
  rw [klausmeierDKL_eq_div hm hh hp, abs_klausmeierAKL]
  change (1 - h * v₂) * (m * (1 - 2 * h * v₂) / (1 - h * v₂) - δ * (1 + v₂ ^ 2)) = _
  field_simp [h1hv₂]

private lemma exists_mem_Ioo_eq_zero_of_pos_of_neg {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Icc a b)) (ha : 0 < g a) (hb : g b < 0) :
    ∃ x ∈ Ioo a b, g x = 0 := by
  have hmem : (0 : ℝ) ∈ g '' Icc a b :=
    intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  rcases hmem with ⟨x, ⟨hax, hxb⟩, hx0⟩
  have hne_a : x ≠ a := fun h ↦ by subst h; linarith
  have hne_b : x ≠ b := fun h ↦ by subst h; linarith
  exact ⟨x, ⟨lt_of_le_of_ne hax hne_a.symm, lt_of_le_of_ne hxb hne_b⟩, hx0⟩

private lemma benchmark_veg2_snd_lt {p r : ℝ} (hp : 0 ≤ p)
    (hr_pos : 0 < r * (1 + p / 5) - p)
    (hD_lt : klausmeierDisc p (1 / 2) (1 / 10) < (r * (1 + p / 5) - p) ^ 2) :
    (klausmeierVegState2 p (1 / 2) (1 / 10)).2 < r := by
  have hden : (0 : ℝ) < 2 * (1 / 2) + 2 * (1 / 10) * p := by linarith
  have hsqrt_lt : Real.sqrt (klausmeierDisc p (1 / 2) (1 / 10)) < r * (1 + p / 5) - p :=
    (Real.sqrt_lt' hr_pos).mpr hD_lt
  rw [klausmeierVegState2_snd, div_lt_iff₀ hden]
  linarith

private lemma benchmark_lt_veg2_snd {p r : ℝ} (hp : 0 ≤ p)
    (hr_nn : 0 ≤ r * (1 + p / 5) - p)
    (hD_gt : (r * (1 + p / 5) - p) ^ 2 < klausmeierDisc p (1 / 2) (1 / 10)) :
    r < (klausmeierVegState2 p (1 / 2) (1 / 10)).2 := by
  have hden : (0 : ℝ) < 2 * (1 / 2) + 2 * (1 / 10) * p := by linarith
  have hsqrt_gt : r * (1 + p / 5) - p < Real.sqrt (klausmeierDisc p (1 / 2) (1 / 10)) :=
    (Real.lt_sqrt hr_nn).mpr hD_gt
  rw [klausmeierVegState2_snd, lt_div_iff₀ hden]
  linarith

private lemma benchmark_veg2_snd_bounds_on_Icc {p₁ p₂ p : ℝ} (hp₁ : 1 / 10 ≤ p₁)
    (hp : p ∈ Icc p₁ p₂) :
    p₁ / (1 + p₂ / 5) ≤ (klausmeierVegState2 p (1 / 2) (1 / 10)).2 ∧
      (klausmeierVegState2 p (1 / 2) (1 / 10)).2 ≤
        (p₂ + Real.sqrt (klausmeierDisc p₂ (1 / 2) (1 / 10))) / (1 + p₁ / 5) := by
  have hp_lo : p₁ ≤ p := hp.1
  have hp_hi : p ≤ p₂ := hp.2
  have hdisc_hi : klausmeierDisc p (1 / 2) (1 / 10) ≤ klausmeierDisc p₂ (1 / 2) (1 / 10) := by
    rw [klausmeierDisc_def, klausmeierDisc_def]
    have h1 : (p - 1 / 10) ^ 2 ≤ (p₂ - 1 / 10) ^ 2 := by nlinarith
    linarith
  have hsqrt_le : Real.sqrt (klausmeierDisc p (1 / 2) (1 / 10)) ≤
      Real.sqrt (klausmeierDisc p₂ (1 / 2) (1 / 10)) := Real.sqrt_le_sqrt hdisc_hi
  have hsqrt_nn : 0 ≤ Real.sqrt (klausmeierDisc p (1 / 2) (1 / 10)) := Real.sqrt_nonneg _
  have hden_p₁ : 0 < 1 + p₁ / 5 := by linarith
  have hden_p : 0 < 1 + p / 5 := by linarith
  have hden_p₂ : 0 < 1 + p₂ / 5 := by linarith
  have hden_eq : 2 * (1 / 2 : ℝ) + 2 * (1 / 10) * p = 1 + p / 5 := by ring
  rw [klausmeierVegState2_snd, hden_eq]
  refine ⟨(div_le_div_iff₀ hden_p₂ hden_p).mpr ?_, (div_le_div_iff₀ hden_p hden_p₁).mpr ?_⟩
  · nlinarith
  · nlinarith [Real.sqrt_nonneg (klausmeierDisc p₂ (1 / 2) (1 / 10))]

private lemma benchmark_001_poly_factor (v : ℝ) :
    ((1 / 100 : ℝ) * (1 + v ^ 2) * (1 - (1 / 10) * v) + (1 / 2) * (1 - 2 * (1 / 10) * v)) ^ 2 -
        8 * (1 / 100) * (1 / 2) * v ^ 2 * (1 - (1 / 10) * v) ^ 2 =
      (((10 - v) ^ 3 - v - 490) / 1000) *
        ((1 / 100) * (1 + v ^ 2) * (1 - (1 / 10) * v) + (1 / 2) * (1 - v / 5) +
          (1 / 5) * v * (1 - v / 10)) := by ring

private lemma benchmark_001_cubic_strictAnti {v w : ℝ} (hvw : v < w) :
    (10 - w) ^ 3 - w - 490 < (10 - v) ^ 3 - v - 490 := by
  have hdiff : ((10 - v) ^ 3 - v - 490) - ((10 - w) ^ 3 - w - 490) =
      (w - v) * ((10 - v + (10 - w) / 2) ^ 2 + 3 / 4 * (10 - w) ^ 2 + 1) := by ring
  have hpos : 0 < (w - v) * ((10 - v + (10 - w) / 2) ^ 2 + 3 / 4 * (10 - w) ^ 2 + 1) :=
    mul_pos (sub_pos.mpr hvw) (by positivity)
  linarith

private lemma benchmark_001_sum_factor_pos {v : ℝ} (hv0 : 0 < v) (hv5 : v < 5) :
    0 < (1 / 100 : ℝ) * (1 + v ^ 2) * (1 - (1 / 10) * v) + (1 / 2) * (1 - v / 5) +
      (1 / 5) * v * (1 - v / 10) := by
  have h1 : 0 < 1 - (1 / 10 : ℝ) * v := by linarith
  have h2 : 0 < 1 - v / 5 := by linarith
  have h3 : 0 < 1 - v / 10 := by linarith
  positivity

private lemma benchmark_01_poly_shifted (u : ℝ) :
    let v := 1 + u
    10000 * (((1 / 10 : ℝ) * (1 + v ^ 2) * (1 - (1 / 10) * v) +
        (1 / 2) * (1 - 2 * (1 / 10) * v)) ^ 2 -
        8 * (1 / 10) * (1 / 2) * v ^ 2 * (1 - (1 / 10) * v) ^ 2) =
      124 - 5064 * u - 992 * u ^ 2 + 608 * u ^ 3 - 3 * u ^ 4 - 14 * u ^ 5 + u ^ 6 := by
  intro v; dsimp [v]; ring

private lemma benchmark_01_poly_strictAnti_unit {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hlt : u₁ < u₂)
    (hu₂ : u₂ ≤ 1) :
    124 - 5064 * u₂ - 992 * u₂ ^ 2 + 608 * u₂ ^ 3 - 3 * u₂ ^ 4 - 14 * u₂ ^ 5 + u₂ ^ 6 <
      124 - 5064 * u₁ - 992 * u₁ ^ 2 + 608 * u₁ ^ 3 - 3 * u₁ ^ 4 - 14 * u₁ ^ 5 + u₁ ^ 6 := by
  have hd : 0 < u₂ - u₁ := sub_pos.mpr hlt
  have h2 : u₁ ^ 2 ≤ u₂ ^ 2 := pow_le_pow_left₀ hu₁ hlt.le 2
  have h4 : u₁ ^ 4 ≤ u₂ ^ 4 := pow_le_pow_left₀ hu₁ hlt.le 4
  have h5 : u₁ ^ 5 ≤ u₂ ^ 5 := pow_le_pow_left₀ hu₁ hlt.le 5
  have h3 : u₂ ^ 3 - u₁ ^ 3 ≤ 3 * (u₂ - u₁) := by
    rw [show u₂ ^ 3 - u₁ ^ 3 = (u₂ - u₁) * (u₂ ^ 2 + u₂ * u₁ + u₁ ^ 2) by ring]
    have hsum : u₂ ^ 2 + u₂ * u₁ + u₁ ^ 2 ≤ 3 := by nlinarith
    nlinarith
  have h6 : u₂ ^ 6 - u₁ ^ 6 ≤ 6 * (u₂ - u₁) := by
    rw [show u₂ ^ 6 - u₁ ^ 6 = (u₂ ^ 3 - u₁ ^ 3) * (u₂ ^ 3 + u₁ ^ 3) by ring]
    have h3_nn : 0 ≤ u₂ ^ 3 - u₁ ^ 3 := sub_nonneg.mpr (pow_le_pow_left₀ hu₁ hlt.le 3)
    have h3_up1 : u₁ ^ 3 ≤ 1 := pow_le_one₀ hu₁ (hlt.le.trans hu₂)
    have h3_up2 : u₂ ^ 3 ≤ 1 := pow_le_one₀ (hu₁.trans hlt.le) hu₂
    nlinarith
  linarith

/-- **Benchmark Pattern-Forming Turing Point (`δ = 1 / 100`)**: at `m = 1 / 2, h = 1 / 10`, and
`δ = 1 / 100`, there exists a Turing bifurcation rainfall threshold
`p_T ∈ Set.Ioo (1633975 / 1000000) (1633985 / 1000000)` with
`klausmeierSaddleNodeP (1 / 2) (1 / 10) < p_T` at which both Klausmeier Turing conditions hold and
a strictly positive critical bifurcation wavenumber `k_c > 0` exists. -/
theorem exists_benchmark_turing_point_001 :
    ∃ p_T ∈ Set.Ioo (1633975 / 1000000 : ℝ) (1633985 / 1000000 : ℝ),
      klausmeierSaddleNodeP (1 / 2) (1 / 10) < p_T ∧
        (1 / 100 : ℝ) * |klausmeierAKL p_T (1 / 2) (1 / 10)| <
          klausmeierDKL p_T (1 / 2) (1 / 10) ∧
        ((1 / 100 : ℝ) * klausmeierAKL p_T (1 / 2) (1 / 10) -
            klausmeierDKL p_T (1 / 2) (1 / 10)) ^ 2 =
          -4 * (1 / 100) * klausmeierBKL p_T (1 / 2) (1 / 10) *
            klausmeierCKL p_T (1 / 2) (1 / 10) ∧
        ∃ k_c > 0, IsCriticalBifurcationWavenumber
          (klausmeierVegJacobian p_T (1 / 2) (1 / 10)) (1 / 100) k_c := by
  let p₁ : ℝ := 1633975 / 1000000
  let p₂ : ℝ := 1633985 / 1000000
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hh : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hm_le : (1 / 2 : ℝ) ≤ 2 + 2 * (1 / 10 : ℝ) ^ 2 := by norm_num
  have hδ : (0 : ℝ) < 1 / 100 := by norm_num
  have hpSN_hi := klausmeierSaddleNodeP_benchmark_bounds.2
  have hp₁_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < p₁ := by dsimp [p₁]; linarith
  have hp₂_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < p₂ := by dsimp [p₂]; linarith
  have hg₁_pos : 0 < klausmeierTuringResidual p₁ (1 / 2) (1 / 10) (1 / 100) := by
    set v₁ := (klausmeierVegState2 p₁ (1 / 2) (1 / 10)).2
    have hv₁_pos : 0 < v₁ := klausmeierVegState2_snd_pos hm hh hp₁_gt.le
    have h1hv₁ : 0 < 1 - (1 / 10) * v₁ := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp₁_gt.le
    have hv₁_lt : v₁ < 210499 / 100000 :=
      benchmark_veg2_snd_lt (by norm_num [p₁]) (by norm_num [p₁])
        (by rw [klausmeierDisc_def]; norm_num [p₁])
    have hcub_pos : 0 < (10 - v₁) ^ 3 - v₁ - 490 := by
      have hc := benchmark_001_cubic_strictAnti hv₁_lt
      have hr : (0 : ℝ) < (10 - 210499 / 100000) ^ 3 - 210499 / 100000 - 490 := by norm_num
      linarith
    have hmul_pos : 0 < (1 - (1 / 10) * v₁) ^ 2 *
        klausmeierTuringResidual p₁ (1 / 2) (1 / 10) (1 / 100) := by
      rw [one_sub_sq_mul_klausmeierTuringResidual hm hh hp₁_gt.le,
        show (klausmeierVegState2 p₁ (1 / 2) (1 / 10)).2 = v₁ from rfl,
        benchmark_001_poly_factor]
      exact mul_pos (div_pos hcub_pos (by norm_num))
        (benchmark_001_sum_factor_pos hv₁_pos (by linarith))
    exact pos_of_mul_pos_right hmul_pos (sq_nonneg _)
  have hg₂_neg : klausmeierTuringResidual p₂ (1 / 2) (1 / 10) (1 / 100) < 0 := by
    set v₂ := (klausmeierVegState2 p₂ (1 / 2) (1 / 10)).2
    have hv₂_gt : 421 / 200 < v₂ :=
      benchmark_lt_veg2_snd (by norm_num [p₂]) (by norm_num [p₂])
        (by rw [klausmeierDisc_def]; norm_num [p₂])
    have hv₂_lt : v₂ < 3 :=
      benchmark_veg2_snd_lt (by norm_num [p₂]) (by norm_num [p₂])
        (by rw [klausmeierDisc_def]; norm_num [p₂])
    have h1hv₂ : 0 < 1 - (1 / 10) * v₂ := one_sub_mul_klausmeierVegState2_snd_pos hm hh hp₂_gt.le
    have hcub_neg : (10 - v₂) ^ 3 - v₂ - 490 < 0 := by
      have hc := benchmark_001_cubic_strictAnti hv₂_gt
      have hr : (10 - (421 / 200 : ℝ)) ^ 3 - 421 / 200 - 490 < 0 := by norm_num
      linarith
    have hmul_neg : (1 - (1 / 10) * v₂) ^ 2 *
        klausmeierTuringResidual p₂ (1 / 2) (1 / 10) (1 / 100) < 0 := by
      rw [one_sub_sq_mul_klausmeierTuringResidual hm hh hp₂_gt.le,
        show (klausmeierVegState2 p₂ (1 / 2) (1 / 10)).2 = v₂ from rfl,
        benchmark_001_poly_factor]
      exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hcub_neg (by norm_num))
        (benchmark_001_sum_factor_pos (by linarith) (by linarith))
    exact neg_of_mul_neg_right hmul_neg (sq_nonneg _)
  have hcont : ContinuousOn (fun p ↦ klausmeierTuringResidual p (1 / 2) (1 / 10) (1 / 100))
      (Icc p₁ p₂) :=
    (continuousOn_klausmeierTuringResidual hm hh (1 / 100)).mono fun p hp ↦
      show (0 : ℝ) ≤ p from (by norm_num [p₁] : (0 : ℝ) ≤ p₁).trans hp.1
  obtain ⟨p_T, hp_T_mem, hp_T_zero⟩ :=
    exists_mem_Ioo_eq_zero_of_pos_of_neg (by norm_num [p₁, p₂]) hcont hg₁_pos hg₂_neg
  have hp_T_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < p_T := hp₁_gt.trans hp_T_mem.1
  have hcond1 : (1 / 100 : ℝ) * |klausmeierAKL p_T (1 / 2) (1 / 10)| <
      klausmeierDKL p_T (1 / 2) (1 / 10) := by
    set v_T := (klausmeierVegState2 p_T (1 / 2) (1 / 10)).2
    have h1hv_T : 0 < 1 - (1 / 10) * v_T :=
      one_sub_mul_klausmeierVegState2_snd_pos hm hh hp_T_gt.le
    have hvb := benchmark_veg2_snd_bounds_on_Icc (by norm_num [p₁]) ⟨hp_T_mem.1.le, hp_T_mem.2.le⟩
    have hsqrt_p₂ : Real.sqrt (klausmeierDisc p₂ (1 / 2) (1 / 10)) < 6 / 5 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by rw [klausmeierDisc_def]; norm_num [p₂])
    have hv_lo : 1 ≤ v_T := by
      have : (1 : ℝ) ≤ p₁ / (1 + p₂ / 5) := by norm_num [p₁, p₂]
      exact this.trans hvb.1
    have hv_hi : v_T ≤ 11 / 5 := by
      have : (p₂ + Real.sqrt (klausmeierDisc p₂ (1 / 2) (1 / 10))) / (1 + p₁ / 5) ≤ 11 / 5 := by
        rw [div_le_iff₀ (by norm_num [p₁])]; dsimp [p₁, p₂]; linarith
      exact hvb.2.trans this
    have hmul_pos : 0 < (1 - (1 / 10) * v_T) *
        (klausmeierDKL p_T (1 / 2) (1 / 10) -
          (1 / 100) * |klausmeierAKL p_T (1 / 2) (1 / 10)|) := by
      rw [one_sub_mul_dKL_sub_abs_aKL hm hh hp_T_gt.le]
      change 0 < (1 / 2 : ℝ) * (1 - 2 * (1 / 10) * v_T) -
        (1 / 100) * (1 + v_T ^ 2) * (1 - (1 / 10) * v_T)
      have hsq_le : 1 + v_T ^ 2 ≤ 1 + (11 / 5 : ℝ) ^ 2 := by nlinarith
      have h1_le : 1 - (1 / 10 : ℝ) * v_T ≤ 9 / 10 := by linarith
      nlinarith
    linarith [pos_of_mul_pos_right hmul_pos h1hv_T.le]
  have hcond2 : ((1 / 100 : ℝ) * klausmeierAKL p_T (1 / 2) (1 / 10) -
      klausmeierDKL p_T (1 / 2) (1 / 10)) ^ 2 =
      -4 * (1 / 100) * klausmeierBKL p_T (1 / 2) (1 / 10) *
        klausmeierCKL p_T (1 / 2) (1 / 10) := by
    rw [klausmeierTuringResidual_def] at hp_T_zero; linarith
  exact ⟨p_T, hp_T_mem, hp_T_gt, hcond1, hcond2,
    (klausmeier_turing_bifurcation_iff hm hh hm_le hδ hp_T_gt).mpr ⟨hcond1, hcond2⟩⟩

/-- **Global Uniqueness of the Benchmark Turing Point (`δ = 1 / 100`)**: at `m = 1 / 2, h = 1 / 10`,
and `δ = 1 / 100`, there exists a unique Turing bifurcation threshold
`p_T > klausmeierSaddleNodeP (1 / 2) (1 / 10)`. -/
theorem existsUnique_benchmark_turing_point_001 :
    ∃! p_T : ℝ, klausmeierSaddleNodeP (1 / 2) (1 / 10) < p_T ∧
      ∃ k_c > 0, IsCriticalBifurcationWavenumber
        (klausmeierVegJacobian p_T (1 / 2) (1 / 10)) (1 / 100) k_c :=
  existsUnique_klausmeier_turing_point (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [klausmeierCriticalDiffusion_def]; norm_num)

/-- **Complete Benchmark Turing-Regime Dichotomy (`δ = 1 / 100`)**: the unique Turing threshold
`p_T > klausmeierSaddleNodeP (1 / 2) (1 / 10)` at `m = 1 / 2, h = 1 / 10, δ = 1 / 100` lies in
`(1633975 / 1000000, 1633985 / 1000000)`, separates Turing instability on `(p_SN, p_T)` from
linear dispersion stability on `(p_T, ∞)`. -/
theorem benchmark_turing_regime_dichotomy_001 :
    ∃ p_T ∈ Set.Ioo (1633975 / 1000000 : ℝ) (1633985 / 1000000 : ℝ),
      (∀ q > klausmeierSaddleNodeP (1 / 2) (1 / 10),
        (∃ k_c > 0, IsCriticalBifurcationWavenumber
          (klausmeierVegJacobian q (1 / 2) (1 / 10)) (1 / 100) k_c) ↔ q = p_T) ∧
      (∀ p > p_T,
        IsDispersionStable (klausmeierVegJacobian p (1 / 2) (1 / 10)) (1 / 100)) ∧
      (∀ p ∈ Set.Ioo (klausmeierSaddleNodeP (1 / 2) (1 / 10)) p_T,
        TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p (1 / 2) (1 / 10)) (1 / 100)) := by
  obtain ⟨p_T, hp_mem, hp_gt, _, _, hc⟩ := exists_benchmark_turing_point_001
  obtain ⟨_, _, huniq⟩ := existsUnique_benchmark_turing_point_001
  have hp_eq := huniq p_T ⟨hp_gt, hc⟩
  obtain ⟨hstab, hinst⟩ := klausmeier_stability_and_instability_of_turing_point
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp_gt hc
  refine ⟨p_T, hp_mem, fun q hq ↦ ⟨fun hcq ↦ (huniq q ⟨hq, hcq⟩).trans hp_eq.symm,
    fun hqp ↦ hqp ▸ hc⟩, fun p hp ↦ hstab p (max_lt (hp_gt.trans hp) hp), hinst⟩

/-- At `p = 3 / 2, m = 1 / 2, h = 1 / 10, δ = 1 / 100` (`p_SN < 3 / 2 < p_T`), the upper vegetated
state is Turing unstable. -/
theorem isTuringUnstable_benchmark_three_halves_001 :
    TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian (3 / 2) (1 / 2) (1 / 10)) (1 / 100) := by
  obtain ⟨p_T, hp_mem, _, _, hinst⟩ := benchmark_turing_regime_dichotomy_001
  exact hinst (3 / 2) ⟨klausmeierSaddleNodeP_benchmark_bounds.2.trans (by norm_num),
    (by norm_num : (3 / 2 : ℝ) < 1633975 / 1000000).trans hp_mem.1⟩

/-- At `p = 2, m = 1 / 2, h = 1 / 10, δ = 1 / 100` (`p_T < 2`), the upper vegetated state is
linearly dispersion-stable across all spatial wavenumbers. -/
theorem isDispersionStable_benchmark_two_001 :
    IsDispersionStable (klausmeierVegJacobian 2 (1 / 2) (1 / 10)) (1 / 100) := by
  obtain ⟨p_T, hp_mem, _, hstab, _⟩ := benchmark_turing_regime_dichotomy_001
  exact hstab 2 (hp_mem.2.trans (by norm_num))

/-- **Intermediate-Diffusivity Turing Point (`δ = 1 / 10`)**: at `m = 1 / 2, h = 1 / 10`, and
`δ = 1 / 10`, there exists a Turing bifurcation rainfall threshold
`p_T ∈ Set.Ioo (1114445 / 1000000) (1114455 / 1000000)` lying strictly within `1 / 100` above the
saddle-node threshold (`0 < p_T - klausmeierSaddleNodeP (1 / 2) (1 / 10) < 1 / 100`) at which a
strictly positive critical bifurcation wavenumber `k_c > 0` exists. -/
theorem exists_benchmark_turing_point_01 :
    ∃ p_T ∈ Set.Ioo (1114445 / 1000000 : ℝ) (1114455 / 1000000 : ℝ),
      0 < p_T - klausmeierSaddleNodeP (1 / 2) (1 / 10) ∧
        p_T - klausmeierSaddleNodeP (1 / 2) (1 / 10) < 1 / 100 ∧
        ∃ k_c > 0, IsCriticalBifurcationWavenumber
          (klausmeierVegJacobian p_T (1 / 2) (1 / 10)) (1 / 10) k_c := by
  let p₁ : ℝ := 1114445 / 1000000
  let p₂ : ℝ := 1114455 / 1000000
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hh : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hm_le : (1 / 2 : ℝ) ≤ 2 + 2 * (1 / 10 : ℝ) ^ 2 := by norm_num
  have hδ : (0 : ℝ) < 1 / 10 := by norm_num
  obtain ⟨hpSN_lo, hpSN_hi⟩ := klausmeierSaddleNodeP_benchmark_bounds
  have hp₁_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < p₁ := by dsimp [p₁]; linarith
  have hp₂_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < p₂ := by dsimp [p₂]; linarith
  have hg₁_pos : 0 < klausmeierTuringResidual p₁ (1 / 2) (1 / 10) (1 / 10) := by
    set v₁ := (klausmeierVegState2 p₁ (1 / 2) (1 / 10)).2
    have hv₁_gt : 1 < v₁ :=
      benchmark_lt_veg2_snd (by norm_num [p₁]) (by norm_num [p₁])
        (by rw [klausmeierDisc_def]; norm_num [p₁])
    have hv₁_lt : v₁ < 20487 / 20000 :=
      benchmark_veg2_snd_lt (by norm_num [p₁]) (by norm_num [p₁])
        (by rw [klausmeierDisc_def]; norm_num [p₁])
    set u₁ := v₁ - 1
    have hr₁_pos : (0 : ℝ) < 124 - 5064 * (487 / 20000) - 992 * (487 / 20000) ^ 2 +
        608 * (487 / 20000) ^ 3 - 3 * (487 / 20000) ^ 4 - 14 * (487 / 20000) ^ 5 +
        (487 / 20000) ^ 6 := by
      have hval : (0 : ℝ) < 124 - 5064 * (487 / 20000) - 992 * (487 / 20000) ^ 2 +
          608 * (487 / 20000) ^ 3 - 17 / 160000 := by norm_num
      have h4 : (487 / 20000 : ℝ) ^ 4 ≤ 1 / 160000 := by
        calc (487 / 20000 : ℝ) ^ 4 ≤ (1 / 20 : ℝ) ^ 4 :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) 4
          _ = 1 / 160000 := by norm_num
      have h5 : (487 / 20000 : ℝ) ^ 5 ≤ 1 / 160000 := by
        calc (487 / 20000 : ℝ) ^ 5 = (487 / 20000 : ℝ) ^ 4 * (487 / 20000) := by ring
          _ ≤ (1 / 160000) * 1 := mul_le_mul h4 (by norm_num) (by norm_num) (by norm_num)
          _ = 1 / 160000 := by norm_num
      have h6 : (0 : ℝ) ≤ (487 / 20000) ^ 6 := by positivity
      linarith
    have hmon := benchmark_01_poly_strictAnti_unit (u₁ := u₁) (u₂ := 487 / 20000)
      (by linarith) (by linarith) (by norm_num)
    have hid := benchmark_01_poly_shifted u₁
    dsimp only at hid
    rw [show 1 + u₁ = v₁ by dsimp [u₁]; ring] at hid
    have h10000 : 0 < 10000 * ((1 - (1 / 10) * v₁) ^ 2 *
        klausmeierTuringResidual p₁ (1 / 2) (1 / 10) (1 / 10)) := by
      rw [one_sub_sq_mul_klausmeierTuringResidual hm hh hp₁_gt.le,
        show (klausmeierVegState2 p₁ (1 / 2) (1 / 10)).2 = v₁ from rfl, hid]
      exact hr₁_pos.trans hmon
    have hprod_pos : 0 < (1 - (1 / 10) * v₁) ^ 2 *
        klausmeierTuringResidual p₁ (1 / 2) (1 / 10) (1 / 10) := by linarith
    exact pos_of_mul_pos_right hprod_pos (sq_nonneg _)
  have hg₂_neg : klausmeierTuringResidual p₂ (1 / 2) (1 / 10) (1 / 10) < 0 := by
    set v₂ := (klausmeierVegState2 p₂ (1 / 2) (1 / 10)).2
    have hv₂_gt : 51219 / 50000 < v₂ :=
      benchmark_lt_veg2_snd (by norm_num [p₂]) (by norm_num [p₂])
        (by rw [klausmeierDisc_def]; norm_num [p₂])
    have hv₂_lt : v₂ < 2 :=
      benchmark_veg2_snd_lt (by norm_num [p₂]) (by norm_num [p₂])
        (by rw [klausmeierDisc_def]; norm_num [p₂])
    set u₂ := v₂ - 1
    have hr₂_neg : (124 : ℝ) - 5064 * (1219 / 50000) - 992 * (1219 / 50000) ^ 2 +
        608 * (1219 / 50000) ^ 3 - 3 * (1219 / 50000) ^ 4 - 14 * (1219 / 50000) ^ 5 +
        (1219 / 50000) ^ 6 < 0 := by
      have hcub : (124 : ℝ) - 5064 * (1219 / 50000) - 992 * (1219 / 50000) ^ 2 +
          608 * (1219 / 50000) ^ 3 < 0 := by norm_num
      have htail : -3 * (1219 / 50000 : ℝ) ^ 4 - 14 * (1219 / 50000) ^ 5 +
          (1219 / 50000) ^ 6 ≤ 0 := by
        rw [show -3 * (1219 / 50000 : ℝ) ^ 4 - 14 * (1219 / 50000) ^ 5 + (1219 / 50000) ^ 6 =
          -(1219 / 50000 : ℝ) ^ 4 * (3 + 14 * (1219 / 50000) - (1219 / 50000) ^ 2) by ring]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
      linarith
    have hmon := benchmark_01_poly_strictAnti_unit (u₁ := 1219 / 50000) (u₂ := u₂)
      (by norm_num) (by linarith) (by linarith)
    have hid := benchmark_01_poly_shifted u₂
    dsimp only at hid
    rw [show 1 + u₂ = v₂ by dsimp [u₂]; ring] at hid
    have h10000 : 10000 * ((1 - (1 / 10) * v₂) ^ 2 *
        klausmeierTuringResidual p₂ (1 / 2) (1 / 10) (1 / 10)) < 0 := by
      rw [one_sub_sq_mul_klausmeierTuringResidual hm hh hp₂_gt.le,
        show (klausmeierVegState2 p₂ (1 / 2) (1 / 10)).2 = v₂ from rfl, hid]
      exact hmon.trans hr₂_neg
    have hprod_neg : (1 - (1 / 10) * v₂) ^ 2 *
        klausmeierTuringResidual p₂ (1 / 2) (1 / 10) (1 / 10) < 0 := by linarith
    exact neg_of_mul_neg_right hprod_neg (sq_nonneg _)
  have hcont : ContinuousOn (fun p ↦ klausmeierTuringResidual p (1 / 2) (1 / 10) (1 / 10))
      (Icc p₁ p₂) :=
    (continuousOn_klausmeierTuringResidual hm hh (1 / 10)).mono fun p hp ↦
      show (0 : ℝ) ≤ p from (by norm_num [p₁] : (0 : ℝ) ≤ p₁).trans hp.1
  obtain ⟨p_T, hp_T_mem, hp_T_zero⟩ :=
    exists_mem_Ioo_eq_zero_of_pos_of_neg (by norm_num [p₁, p₂]) hcont hg₁_pos hg₂_neg
  have hp_T_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < p_T := hp₁_gt.trans hp_T_mem.1
  have hcond1 : (1 / 10 : ℝ) * |klausmeierAKL p_T (1 / 2) (1 / 10)| <
      klausmeierDKL p_T (1 / 2) (1 / 10) := by
    set v_T := (klausmeierVegState2 p_T (1 / 2) (1 / 10)).2
    have h1hv_T : 0 < 1 - (1 / 10) * v_T :=
      one_sub_mul_klausmeierVegState2_snd_pos hm hh hp_T_gt.le
    have hvb := benchmark_veg2_snd_bounds_on_Icc (by norm_num [p₁]) ⟨hp_T_mem.1.le, hp_T_mem.2.le⟩
    have hsqrt_p₂ : Real.sqrt (klausmeierDisc p₂ (1 / 2) (1 / 10)) < 1 / 5 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by rw [klausmeierDisc_def]; norm_num [p₂])
    have hv_lo : 9 / 10 ≤ v_T := by
      have : (9 / 10 : ℝ) ≤ p₁ / (1 + p₂ / 5) := by norm_num [p₁, p₂]
      exact this.trans hvb.1
    have hv_hi : v_T ≤ 6 / 5 := by
      have : (p₂ + Real.sqrt (klausmeierDisc p₂ (1 / 2) (1 / 10))) / (1 + p₁ / 5) ≤ 6 / 5 := by
        rw [div_le_iff₀ (by norm_num [p₁])]; dsimp [p₁, p₂]; linarith
      exact hvb.2.trans this
    have hmul_pos : 0 < (1 - (1 / 10) * v_T) *
        (klausmeierDKL p_T (1 / 2) (1 / 10) -
          (1 / 10) * |klausmeierAKL p_T (1 / 2) (1 / 10)|) := by
      rw [one_sub_mul_dKL_sub_abs_aKL hm hh hp_T_gt.le]
      change 0 < (1 / 2 : ℝ) * (1 - 2 * (1 / 10) * v_T) -
        (1 / 10) * (1 + v_T ^ 2) * (1 - (1 / 10) * v_T)
      have hsq_le : 1 + v_T ^ 2 ≤ 1 + (6 / 5 : ℝ) ^ 2 := by nlinarith
      have h1_le : 1 - (1 / 10 : ℝ) * v_T ≤ 91 / 100 := by linarith
      nlinarith
    linarith [pos_of_mul_pos_right hmul_pos h1hv_T.le]
  have hcond2 : ((1 / 10 : ℝ) * klausmeierAKL p_T (1 / 2) (1 / 10) -
      klausmeierDKL p_T (1 / 2) (1 / 10)) ^ 2 =
      -4 * (1 / 10) * klausmeierBKL p_T (1 / 2) (1 / 10) *
        klausmeierCKL p_T (1 / 2) (1 / 10) := by
    rw [klausmeierTuringResidual_def] at hp_T_zero; linarith
  refine ⟨p_T, hp_T_mem, sub_pos.mpr hp_T_gt, ?_,
    (klausmeier_turing_bifurcation_iff hm hh hm_le hδ hp_T_gt).mpr ⟨hcond1, hcond2⟩⟩
  have h2 : p_T < p₂ := hp_T_mem.2
  dsimp [p₂] at h2; linarith

/-- **Global Uniqueness of the Intermediate Turing Point (`δ = 1 / 10`)**: at `m = 1 / 2`,
`h = 1 / 10`, and `δ = 1 / 10`, there exists a unique Turing bifurcation threshold
`p_T > klausmeierSaddleNodeP (1 / 2) (1 / 10)`. -/
theorem existsUnique_benchmark_turing_point_01 :
    ∃! p_T : ℝ, klausmeierSaddleNodeP (1 / 2) (1 / 10) < p_T ∧
      ∃ k_c > 0, IsCriticalBifurcationWavenumber
        (klausmeierVegJacobian p_T (1 / 2) (1 / 10)) (1 / 10) k_c :=
  existsUnique_klausmeier_turing_point (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [klausmeierCriticalDiffusion_def]; norm_num)

/-- **Complete Intermediate-Regime Dichotomy (`δ = 1 / 10`)**: the unique Turing threshold
`p_T > klausmeierSaddleNodeP (1 / 2) (1 / 10)` at `m = 1 / 2, h = 1 / 10, δ = 1 / 10` lies in
`(1114445 / 1000000, 1114455 / 1000000)` with `0 < p_T - p_SN < 1 / 100`, separates Turing
instability on `(p_SN, p_T)` from linear dispersion stability on `(p_T, ∞)`. -/
theorem benchmark_intermediate_regime_dichotomy_01 :
    ∃ p_T ∈ Set.Ioo (1114445 / 1000000 : ℝ) (1114455 / 1000000 : ℝ),
      0 < p_T - klausmeierSaddleNodeP (1 / 2) (1 / 10) ∧
      p_T - klausmeierSaddleNodeP (1 / 2) (1 / 10) < 1 / 100 ∧
      (∀ q > klausmeierSaddleNodeP (1 / 2) (1 / 10),
        (∃ k_c > 0, IsCriticalBifurcationWavenumber
          (klausmeierVegJacobian q (1 / 2) (1 / 10)) (1 / 10) k_c) ↔ q = p_T) ∧
      (∀ p > p_T,
        IsDispersionStable (klausmeierVegJacobian p (1 / 2) (1 / 10)) (1 / 10)) ∧
      (∀ p ∈ Set.Ioo (klausmeierSaddleNodeP (1 / 2) (1 / 10)) p_T,
        TauCeti.PDE.IsTuringUnstable (klausmeierVegJacobian p (1 / 2) (1 / 10)) (1 / 10)) := by
  obtain ⟨p_T, hp_mem, hsub_pos, hsub_lt, hc⟩ := exists_benchmark_turing_point_01
  have hp_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < p_T := sub_pos.mp hsub_pos
  obtain ⟨_, _, huniq⟩ := existsUnique_benchmark_turing_point_01
  have hp_eq := huniq p_T ⟨hp_gt, hc⟩
  obtain ⟨hstab, hinst⟩ := klausmeier_stability_and_instability_of_turing_point
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp_gt hc
  refine ⟨p_T, hp_mem, hsub_pos, hsub_lt, fun q hq ↦ ⟨fun hcq ↦ (huniq q ⟨hq, hcq⟩).trans
    hp_eq.symm, fun hqp ↦ hqp ▸ hc⟩, fun p hp ↦ hstab p (max_lt (hp_gt.trans hp) hp), hinst⟩

/-! ### 3. Baseline `p = 6` Early-Warning Separation and `δ = 1 / 10` Dominant-Wavenumber Shift -/

private lemma dominantGrowthRate2D_lt_of_quad {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k c : ℝ}
    (hlin : TauCeti.PDE.dispersionAlpha M δ (k ^ 2) < 2 * c)
    (hquad : 0 < c ^ 2 - TauCeti.PDE.dispersionAlpha M δ (k ^ 2) * c +
      TauCeti.PDE.dispersionBeta M δ (k ^ 2)) :
    dominantGrowthRate2D M δ k < c := by
  rw [dominantGrowthRate2D_eq, TauCeti.PDE.dispersionDisc_def]
  set α := TauCeti.PDE.dispersionAlpha M δ (k ^ 2)
  set β := TauCeti.PDE.dispersionBeta M δ (k ^ 2)
  have hpos : 0 < 2 * c - α := by linarith
  have hmax_lt : max (α ^ 2 - 4 * β) 0 < (2 * c - α) ^ 2 :=
    max_lt (by nlinarith) (sq_pos_of_pos hpos)
  have hsqrt_lt : Real.sqrt (max (α ^ 2 - 4 * β) 0) < 2 * c - α :=
    (Real.sqrt_lt_sqrt (le_max_right _ _) hmax_lt).trans_eq (Real.sqrt_sq hpos.le)
  linarith

private lemma lt_dominantGrowthRate2D_of_quad {M : Matrix (Fin 2) (Fin 2) ℝ} {δ k c : ℝ}
    (hquad : c ^ 2 - TauCeti.PDE.dispersionAlpha M δ (k ^ 2) * c +
      TauCeti.PDE.dispersionBeta M δ (k ^ 2) < 0) :
    c < dominantGrowthRate2D M δ k := by
  rw [dominantGrowthRate2D_eq, TauCeti.PDE.dispersionDisc_def]
  set α := TauCeti.PDE.dispersionAlpha M δ (k ^ 2)
  set β := TauCeti.PDE.dispersionBeta M δ (k ^ 2)
  have hdisc : (2 * c - α) ^ 2 < α ^ 2 - 4 * β := by nlinarith
  have hdisc_nn : 0 ≤ α ^ 2 - 4 * β := (sq_nonneg _).trans hdisc.le
  rw [max_eq_left hdisc_nn]
  have hsqrt_gt : 2 * c - α < Real.sqrt (α ^ 2 - 4 * β) :=
    (le_abs_self (2 * c - α)).trans_lt
      ((Real.sqrt_sq_eq_abs (2 * c - α)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) hdisc))
  linarith

/-- Exact discriminant `klausmeierDisc 6 (1 / 2) (1 / 10) = 169 / 5` and rational square-root
enclosure `5.8137 < √(klausmeierDisc 6 (1 / 2) (1 / 10)) < 5.8138` at the baseline parameters. -/
theorem klausmeierDisc_baseline_six_bounds :
    klausmeierDisc 6 (1 / 2) (1 / 10) = 169 / 5 ∧
      58137 / 10000 < Real.sqrt (klausmeierDisc 6 (1 / 2) (1 / 10)) ∧
      Real.sqrt (klausmeierDisc 6 (1 / 2) (1 / 10)) < 58138 / 10000 := by
  have hd : klausmeierDisc 6 (1 / 2) (1 / 10) = 169 / 5 := by rw [klausmeierDisc_def]; norm_num
  refine ⟨hd, ?_, ?_⟩ <;> rw [hd]
  · exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- At the baseline parameters `p = 6, m = 1 / 2, h = 1 / 10`, the vegetation self-feedback entry
`klausmeierDKL 6 (1 / 2) (1 / 10)` is strictly negative. -/
theorem klausmeierDKL_baseline_six_neg : klausmeierDKL 6 (1 / 2) (1 / 10) < 0 := by
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hh : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hp_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < 6 :=
    klausmeierSaddleNodeP_benchmark_bounds.2.trans (by norm_num)
  have h1hv : 0 < 1 - (1 / 10) * (klausmeierVegState2 6 (1 / 2) (1 / 10)).2 :=
    one_sub_mul_klausmeierVegState2_snd_pos hm hh hp_gt.le
  have hv_gt : 5 < (klausmeierVegState2 6 (1 / 2) (1 / 10)).2 :=
    benchmark_lt_veg2_snd (by norm_num) (by norm_num) (by rw [klausmeierDisc_def]; norm_num)
  rw [klausmeierDKL_eq_div hm hh hp_gt.le]
  exact div_neg_of_neg_of_pos (by linarith) h1hv

private lemma baseline_six_linear_entries :
    let s := Real.sqrt (169 / 5 : ℝ)
    let J := klausmeierVegJacobian 6 (1 / 2) (1 / 10)
    J 0 0 = -1866 / 121 - 300 / 121 * s ∧
      J 1 1 = 21 / 101 - 5 / 101 * s ∧
      J.trace = -185925 / 12221 - 30905 / 12221 * s ∧
      J.det = 169 / 11 + 30 / 11 * s := by
  intro s J
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hh : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hp_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < 6 :=
    klausmeierSaddleNodeP_benchmark_bounds.2.trans (by norm_num)
  have hd : klausmeierDisc 6 (1 / 2) (1 / 10) = 169 / 5 := klausmeierDisc_baseline_six_bounds.1
  have hs_sq : s ^ 2 = 169 / 5 := Real.sq_sqrt (by norm_num)
  have hv₂ : (klausmeierVegState2 6 (1 / 2) (1 / 10)).2 = (30 + 5 * s) / 11 := by
    rw [klausmeierVegState2_snd, hd]; dsimp [s]; ring
  have hu₂ : (klausmeierVegState2 6 (1 / 2) (1 / 10)).1 = (311 - 50 * s) / 101 := by
    rw [klausmeierVegState2_fst, hd]; dsimp [s]; ring
  have ha : J 0 0 = -1866 / 121 - 300 / 121 * s := by
    change klausmeierAKL 6 (1 / 2) (1 / 10) = _
    rw [klausmeierAKL_apply, hv₂]; linear_combination -(25 / 121 : ℝ) * hs_sq
  have hd_entry : J 1 1 = 21 / 101 - 5 / 101 * s := by
    change klausmeierDKL 6 (1 / 2) (1 / 10) = _
    rw [klausmeierDKL_eq_mul hm hh hp_gt.le, hu₂, hv₂]
    linear_combination ((250 * s - 1305) / 12221) * hs_sq
  have htr : J.trace = -185925 / 12221 - 30905 / 12221 * s := by
    rw [Matrix.trace_fin_two, ha, hd_entry]; ring
  have hdet : J.det = 169 / 11 + 30 / 11 * s := by
    change (klausmeierJacobian (1 / 2) (1 / 10) (klausmeierVegState2 6 (1 / 2) (1 / 10))).det = _
    rw [det_klausmeierJacobian_vegState2 hm hh hp_gt.le, hd]; dsimp [s]; ring
  exact ⟨ha, hd_entry, htr, hdet⟩

/-- **Baseline Early-Warning Separation Theorem (`p = 6, m = 1 / 2, h = 1 / 10`)**:
at pre-bifurcation baseline rainfall `p = 6`, let `J := klausmeierVegJacobian 6 (1 / 2) (1 / 10)`.
1. Even though `klausmeierDKL 6 (1 / 2) (1 / 10) < 0`, both the saddle-node regime (`δ = 1 / 2`)
   and the Turing regime (`δ = 1 / 100`) are linearly dispersion-stable across all spatial
   wavenumbers and share the identical homogeneous (`k = 0`) decay rate
   `dominantGrowthRate2D J (1 / 2) 0 = dominantGrowthRate2D J (1 / 100) 0`.
2. In the saddle-node tipping regime (`δ = 1 / 2`), `k_* = 0` is the unique dominant perturbation
   wavenumber.
3. In the Turing pattern-forming regime (`δ = 1 / 100`), a dominant perturbation wavenumber `k_*`
   exists and every dominant perturbation wavenumber satisfies `0 < k_*`, signaling the approaching
   Turing destabilization well before `klausmeierDKL` changes sign. -/
theorem baseline_klausmeier_early_warning_separation :
    let J := klausmeierVegJacobian 6 (1 / 2) (1 / 10)
    klausmeierDKL 6 (1 / 2) (1 / 10) < 0 ∧
      IsDispersionStable J (1 / 2) ∧
      IsDispersionStable J (1 / 100) ∧
      dominantGrowthRate2D J (1 / 2) 0 = dominantGrowthRate2D J (1 / 100) 0 ∧
      (IsDominantWavenumber2D J (1 / 2) 0 ∧
        ∀ k_star : ℝ, IsDominantWavenumber2D J (1 / 2) k_star → k_star = 0) ∧
      ((∃ k_star : ℝ, IsDominantWavenumber2D J (1 / 100) k_star) ∧
        ∀ k_star : ℝ, IsDominantWavenumber2D J (1 / 100) k_star → 0 < k_star) := by
  intro J
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hh : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hp_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < 6 :=
    klausmeierSaddleNodeP_benchmark_bounds.2.trans (by norm_num)
  have hd_neg : klausmeierDKL 6 (1 / 2) (1 / 10) < 0 := klausmeierDKL_baseline_six_neg
  have hstab_half : IsDispersionStable J (1 / 2) :=
    isDispersionStable_klausmeier_of_dKL_nonpos hm hh hp_gt (by norm_num) hd_neg.le
  have hstab_001 : IsDispersionStable J (1 / 100) :=
    isDispersionStable_klausmeier_of_dKL_nonpos hm hh hp_gt (by norm_num) hd_neg.le
  obtain ⟨ha, hd, htr, hdet⟩ := baseline_six_linear_entries
  change J 0 0 = _ at ha; change J 1 1 = _ at hd
  set s := Real.sqrt (169 / 5 : ℝ)
  have hs_lo : 58137 / 10000 < s := by
    dsimp [s]; rw [← klausmeierDisc_baseline_six_bounds.1]
    exact klausmeierDisc_baseline_six_bounds.2.1
  have hs_hi : s < 58138 / 10000 := by
    dsimp [s]; rw [← klausmeierDisc_baseline_six_bounds.1]
    exact klausmeierDisc_baseline_six_bounds.2.2
  have hlam0_gt : -2 < dominantGrowthRate2D J (1 / 2) 0 := by
    refine lt_dominantGrowthRate2D_of_quad ?_
    rw [TauCeti.PDE.dispersionAlpha_def, TauCeti.PDE.dispersionBeta_def, htr, hdet]; linarith
  have huniq_half : ∀ k_star : ℝ, IsDominantWavenumber2D J (1 / 2) k_star → k_star = 0 :=
    fun k_star hk ↦ dominant_wavenumber_eq_zero_of_le (by norm_num) hk
      (by rw [ha, hd]; linarith)
  obtain ⟨k₀, hk₀⟩ := exists_isDominantWavenumber2D J (by norm_num : (0 : ℝ) < 1 / 2)
  have hlam0_lt : dominantGrowthRate2D J (1 / 100) 0 < -1 := by
    refine dominantGrowthRate2D_lt_of_quad ?_ ?_
    · rw [TauCeti.PDE.dispersionAlpha_def, htr]; linarith
    · rw [TauCeti.PDE.dispersionAlpha_def, TauCeti.PDE.dispersionBeta_def, htr, hdet]; linarith
  have hlam5_gt : -9 / 10 < dominantGrowthRate2D J (1 / 100) 5 := by
    refine lt_dominantGrowthRate2D_of_quad ?_
    rw [TauCeti.PDE.dispersionAlpha_def, TauCeti.PDE.dispersionBeta_def, ha, hd, htr, hdet]
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_isDominantWavenumber2D J (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨hd_neg, hstab_half, hstab_001, dominantGrowthRate2D_zero_indep J (1 / 2) (1 / 100),
    ⟨huniq_half k₀ hk₀ ▸ hk₀, huniq_half⟩, ⟨⟨k₁, hk₁⟩, fun k_star hk ↦ ?_⟩⟩
  rcases eq_or_lt_of_le hk.1 with rfl | hk_pos
  · exfalso; linarith [hk.2 5 (by norm_num)]
  · exact hk_pos

/-- **Intermediate-Regime Dominant-Wavenumber Shift (`δ = 1 / 10`)**: in the intermediate
diffusivity regime `m = 1 / 2, h = 1 / 10, δ = 1 / 10` (where `p_T ≈ 1.11445` lies just above
`p_SN ≈ 1.10499`), both `p = 6` and `p = 2` are linearly dispersion-stable across all wavenumbers,
yet at `p = 6` the unique dominant wavenumber is `k_* = 0`, whereas by `p = 2` every dominant
wavenumber satisfies `0 < k_*` (even while `(1 / 10) * |a_KL| > d_KL` still holds at `p = 2`). -/
theorem intermediate_regime_dominant_wavenumber_shift :
    let J₆ := klausmeierVegJacobian 6 (1 / 2) (1 / 10)
    let J₂ := klausmeierVegJacobian 2 (1 / 2) (1 / 10)
    IsDispersionStable J₆ (1 / 10) ∧
      (IsDominantWavenumber2D J₆ (1 / 10) 0 ∧
        ∀ k_star : ℝ, IsDominantWavenumber2D J₆ (1 / 10) k_star → k_star = 0) ∧
      IsDispersionStable J₂ (1 / 10) ∧
      klausmeierDKL 2 (1 / 2) (1 / 10) < (1 / 10) * |klausmeierAKL 2 (1 / 2) (1 / 10)| ∧
      ((∃ k_star : ℝ, IsDominantWavenumber2D J₂ (1 / 10) k_star) ∧
        ∀ k_star : ℝ, IsDominantWavenumber2D J₂ (1 / 10) k_star → 0 < k_star) := by
  intro J₆ J₂
  have hm : (0 : ℝ) < 1 / 2 := by norm_num
  have hh : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hm_le : (1 / 2 : ℝ) ≤ 2 + 2 * (1 / 10 : ℝ) ^ 2 := by norm_num
  have hp6_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < 6 :=
    klausmeierSaddleNodeP_benchmark_bounds.2.trans (by norm_num)
  have hp2_gt : klausmeierSaddleNodeP (1 / 2) (1 / 10) < 2 :=
    klausmeierSaddleNodeP_benchmark_bounds.2.trans (by norm_num)
  have hstab6 : IsDispersionStable J₆ (1 / 10) :=
    isDispersionStable_klausmeier_of_dKL_nonpos hm hh hp6_gt (by norm_num)
      klausmeierDKL_baseline_six_neg.le
  obtain ⟨ha6, hd6, htr6, hdet6⟩ := baseline_six_linear_entries
  change J₆ 0 0 = _ at ha6; change J₆ 1 1 = _ at hd6
  have hs6_lo : 58137 / 10000 < Real.sqrt (169 / 5 : ℝ) := by
    rw [← klausmeierDisc_baseline_six_bounds.1]; exact klausmeierDisc_baseline_six_bounds.2.1
  have hlam6_0_gt : -2 < dominantGrowthRate2D J₆ (1 / 10) 0 := by
    refine lt_dominantGrowthRate2D_of_quad ?_
    rw [TauCeti.PDE.dispersionAlpha_def, TauCeti.PDE.dispersionBeta_def, htr6, hdet6]; linarith
  have huniq6 : ∀ k_star : ℝ, IsDominantWavenumber2D J₆ (1 / 10) k_star → k_star = 0 :=
    fun k_star hk ↦ dominant_wavenumber_eq_zero_of_le (by norm_num) hk
      (by rw [ha6, hd6]; linarith)
  obtain ⟨k₆, hk₆⟩ := exists_isDominantWavenumber2D J₆ (by norm_num : (0 : ℝ) < 1 / 10)
  set s₂ := Real.sqrt (13 / 5 : ℝ)
  have hd2_disc : klausmeierDisc 2 (1 / 2) (1 / 10) = 13 / 5 := by rw [klausmeierDisc_def]; norm_num
  have hs₂_sq : s₂ ^ 2 = 13 / 5 := Real.sq_sqrt (by norm_num)
  have hs₂_lo : 1612 / 1000 < s₂ := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs₂_hi : s₂ < 1613 / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hv₂ : (klausmeierVegState2 2 (1 / 2) (1 / 10)).2 = (10 + 5 * s₂) / 7 := by
    rw [klausmeierVegState2_snd, hd2_disc]; dsimp [s₂]; ring
  have hu₂ : (klausmeierVegState2 2 (1 / 2) (1 / 10)).1 = (107 - 50 * s₂) / 101 := by
    rw [klausmeierVegState2_fst, hd2_disc]; dsimp [s₂]; ring
  have ha2 : J₂ 0 0 = -214 / 49 - 100 / 49 * s₂ := by
    change klausmeierAKL 2 (1 / 2) (1 / 10) = _
    rw [klausmeierAKL_apply, hv₂]; linear_combination -(25 / 49 : ℝ) * hs₂_sq
  have hd2 : J₂ 1 1 = 41 / 101 - 5 / 101 * s₂ := by
    change klausmeierDKL 2 (1 / 2) (1 / 10) = _
    rw [klausmeierDKL_eq_mul hm hh hp2_gt.le, hu₂, hv₂]
    linear_combination ((250 * s₂ - 1285) / 4949) * hs₂_sq
  have htr2 : J₂.trace = -19605 / 4949 - 10345 / 4949 * s₂ := by
    rw [Matrix.trace_fin_two, ha2, hd2]; ring
  have hdet2 : J₂.det = 13 / 7 + 10 / 7 * s₂ := by
    change (klausmeierJacobian (1 / 2) (1 / 10) (klausmeierVegState2 2 (1 / 2) (1 / 10))).det = _
    rw [det_klausmeierJacobian_vegState2 hm hh hp2_gt.le, hd2_disc]; dsimp [s₂]; ring
  have hd2_lt_a2 : klausmeierDKL 2 (1 / 2) (1 / 10) <
      (1 / 10) * |klausmeierAKL 2 (1 / 2) (1 / 10)| := by
    rw [abs_of_neg (klausmeierAKL_neg 2 (1 / 2) (1 / 10)), klausmeierAKL_def, klausmeierDKL_def]
    change J₂ 1 1 < (1 / 10) * (-J₂ 0 0)
    rw [ha2, hd2]; linarith
  have hstab2 : IsDispersionStable J₂ (1 / 10) := by
    rw [isDispersionStable_iff_routhHurwitz (by norm_num : (0 : ℝ) < 1 / 10)]
    exact ⟨trace_klausmeierJacobian_vegState2_neg hm hh hm_le hp2_gt,
      det_klausmeierJacobian_vegState2_pos hm hh hp2_gt,
      Or.inl (by rw [ha2, hd2]; linarith)⟩
  have hlam2_0_lt : dominantGrowthRate2D J₂ (1 / 10) 0 < -61 / 100 := by
    refine dominantGrowthRate2D_lt_of_quad ?_ ?_
    · rw [TauCeti.PDE.dispersionAlpha_def, htr2]; linarith
    · rw [TauCeti.PDE.dispersionAlpha_def, TauCeti.PDE.dispersionBeta_def, htr2, hdet2]; linarith
  have hlam2_1_gt : -61 / 100 < dominantGrowthRate2D J₂ (1 / 10) 1 := by
    refine lt_dominantGrowthRate2D_of_quad ?_
    rw [TauCeti.PDE.dispersionAlpha_def, TauCeti.PDE.dispersionBeta_def, ha2, hd2, htr2, hdet2]
    linarith
  obtain ⟨k₂, hk₂⟩ := exists_isDominantWavenumber2D J₂ (by norm_num : (0 : ℝ) < 1 / 10)
  refine ⟨hstab6, ⟨huniq6 k₆ hk₆ ▸ hk₆, huniq6⟩, hstab2, hd2_lt_a2,
    ⟨⟨k₂, hk₂⟩, fun k_star hk ↦ ?_⟩⟩
  rcases eq_or_lt_of_le hk.1 with rfl | hk_pos
  · exfalso; linarith [hk.2 1 zero_le_one]
  · exact hk_pos

end Papers.arxiv_2510_01959
end
