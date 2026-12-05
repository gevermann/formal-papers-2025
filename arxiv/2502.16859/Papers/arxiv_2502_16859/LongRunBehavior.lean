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

public import Papers.arxiv_2502_16859.BinaryGame
public import Papers.arxiv_2502_16859.Entropy
public import Papers.arxiv_2502_16859.KellyUtility
public import Papers.arxiv_2502_16859.MartingaleRegimes

import Mathlib.Probability.StrongLaw

/-!
# Multi-Trial Logarithmic Growth, Strong Law Asymptotics, and Ruin/Growth Regimes

This module formalizes the multi-trial growth factor coefficient identities, Strong Law of Large
Numbers asymptotics, almost-sure divergence and ruin regimes, and full-bankroll (`F = 1`) behavior
from Section 1 (line 91), Section 3 (eqs. `(3.5)`–`(3.6)`, Definition 3.2, Lemma 3.3, Lemma 3.5,
and Remark 3.10(1), (2), (4), (5)), and Section 4 (eq. `(4.3)` and Section 4.1 line 807) of
Steven D Miller, *The Kelly Criterion And Utility Function Optimisation For Stochastic Binary
Games: Submartingale And Supermartingale Regimes* (`arXiv:2502.16859v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Multi-trial growth factor coefficient and binary game entropy bridge**:
  `kellyUtility_kellyFraction_eq_log_two_sub_binaryGameEntropy`,
  `kellyWealth_div_eq_pow_winCount_lossCount`, `kellyWealth_div_pos`,
  `inv_mul_log_kellyWealth_div`, `log_abs_kellyWealth_div_rpow`,
  `log_rpow_winCount_lossCount`, `log_abs_kellyWealth_div_rpow_eq_log_rpow_winCount_lossCount`,
  `ae_inv_mul_log_kellyWealth_div`, `integral_inv_mul_log_kellyWealth_div`,
  `integral_log_abs_kellyWealth_div_rpow`, `integral_log_rpow_winCount_lossCount`.
- **Strong Law of Large Numbers for logarithmic wealth growth**:
  `ae_tendsto_div_log_kellyWealth_div`, `ae_tendsto_log_abs_kellyWealth_div_rpow`,
  `ae_tendsto_div_logKellyWealth`.
- **Positive-utility growth regime and infimum vs. liminf analysis**:
  `ae_tendsto_logKellyWealth_atTop`, `ae_tendsto_kellyWealth_atTop`,
  `ae_tendsto_kellyWealth_atTop_of_mem_Ioo_criticalFraction`,
  `measureReal_tendsto_kellyWealth_atTop_eq_one`, `ae_liminf_kellyWealth_eq_top`,
  `measureReal_liminf_kellyWealth_gt_eq_one`, `tendsto_measureReal_kellyWealth_gt`,
  `tendsto_measureReal_kellyWealth_le_eq_zero`,
  `measureReal_iInf_kellyWealth_gt_eq_zero_of_ge`, `measureReal_iInf_kellyWealth_gt_lt_one`,
  `errata_rem_3_10_1_measureReal_iInf_gt_lt_one`, `errata_rem_3_10_1_pos_kellyUtility`,
  `errata_rem_3_10_1_three_fifths`.
- **Negative-utility overbetting ruin regime**:
  `ae_tendsto_logKellyWealth_atBot`, `ae_tendsto_kellyWealth_zero`,
  `ae_tendsto_kellyWealth_zero_of_mem_Ioo_criticalFraction`,
  `measureReal_tendsto_kellyWealth_zero_eq_one`, `tendsto_measureReal_kellyWealth_le_pos`,
  `tendsto_measureReal_kellyWealth_le_pos_of_mem_Ioo_criticalFraction`.
- **Full-bankroll wagering (`F = 1`) ruin vs. deterministic doubling**:
  `measureReal_lossCount_eq_zero`, `kellyWealth_one_eq_pow`,
  `kellyWealth_one_of_lossCount_eq_zero`, `kellyWealth_one_of_lossCount_ne_zero`,
  `kellyWealth_one_eq_zero_iff`, `ae_kellyWealth_one_eq`, `measureReal_kellyWealth_one_eq_zero`,
  `tendsto_measureReal_kellyWealth_one_eq_zero`, `ae_eventually_kellyWealth_one_eq_zero`,
  `ae_tendsto_kellyWealth_one_zero`, `ae_kellyWealth_one_det`, `ae_kellyWealth_one_det_exp`,
  `measureReal_kellyWealth_one_eq_zero_of_one`,
  `tendsto_measureReal_kellyWealth_one_eq_zero_of_one`.

## Source correspondence

- **Definition 3.2, Lemma 3.3 (`(3.11)`–`(3.14)`), Lemma 3.5 (`(3.19)`), & eq. `(4.3)`**
  (`KELLYBINARYFINAL.tex:377-399, 423-439, 643`):
  `kellyUtility_kellyFraction_eq_log_two_sub_binaryGameEntropy`,
  `kellyWealth_div_eq_pow_winCount_lossCount`, `inv_mul_log_kellyWealth_div`,
  `log_abs_kellyWealth_div_rpow`, `log_rpow_winCount_lossCount`,
  `integral_inv_mul_log_kellyWealth_div`, `integral_log_abs_kellyWealth_div_rpow`,
  `integral_log_rpow_winCount_lossCount`, `ae_tendsto_div_log_kellyWealth_div`,
  `ae_tendsto_div_logKellyWealth`.
- **Section 3 eq. `(3.5)` & Remark 3.10(1)** (`KELLYBINARYFINAL.tex:340-342, 491`):
  `ae_tendsto_kellyWealth_atTop`, `ae_tendsto_kellyWealth_atTop_of_mem_Ioo_criticalFraction`,
  `measureReal_tendsto_kellyWealth_atTop_eq_one`, `measureReal_liminf_kellyWealth_gt_eq_one`,
  `tendsto_measureReal_kellyWealth_gt`, `tendsto_measureReal_kellyWealth_le_eq_zero`,
  `errata_rem_3_10_1_measureReal_iInf_gt_lt_one`, `errata_rem_3_10_1_pos_kellyUtility`,
  `errata_rem_3_10_1_three_fifths`.
- **Section 3 eq. `(3.6)`, Remark 3.10(2), & Section 4.1** (`KELLYBINARYFINAL.tex:342, 492-493,
  807`): `ae_tendsto_kellyWealth_zero`, `ae_tendsto_kellyWealth_zero_of_mem_Ioo_criticalFraction`,
  `measureReal_tendsto_kellyWealth_zero_eq_one`, `tendsto_measureReal_kellyWealth_le_pos`,
  `tendsto_measureReal_kellyWealth_le_pos_of_mem_Ioo_criticalFraction`.
- **Section 1 & Remark 3.10(4)–(5) (`(3.34)`–`(3.38)`)**
  (`KELLYBINARYFINAL.tex:91, 499-523`): `measureReal_lossCount_eq_zero`,
  `kellyWealth_one_eq_zero_iff`, `measureReal_kellyWealth_one_eq_zero`,
  `tendsto_measureReal_kellyWealth_one_eq_zero`, `ae_eventually_kellyWealth_one_eq_zero`,
  `ae_tendsto_kellyWealth_one_zero`, `ae_kellyWealth_one_det`, `ae_kellyWealth_one_det_exp`,
  `measureReal_kellyWealth_one_eq_zero_of_one`,
  `tendsto_measureReal_kellyWealth_one_eq_zero_of_one`.
-/

public section

namespace Papers.arxiv_2502_16859

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Private measure-limit helpers -/

private lemma measure_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : ∀ᵐ ω ∂P, ω ∈ s) :
    P s = 1 := by
  have hcompl : P sᶜ = 0 := ae_iff.mp hs
  apply le_antisymm prob_le_one
  calc
    (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ ≤ P s + P sᶜ := measure_univ_le_add_compl s
    _ = P s := by rw [hcompl, add_zero]

private lemma measureReal_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : ∀ᵐ ω ∂P, ω ∈ s) :
    P.real s = 1 := by
  rw [measureReal_def, measure_eq_one_of_ae hs, ENNReal.toReal_one]

private lemma measureReal_eq_zero_of_ae_not {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} (hs : ∀ᵐ ω ∂P, ω ∉ s) :
    P.real s = 0 := by
  have h0 : P s = 0 := by
    have h := ae_iff.mp hs
    have heq : {ω : Ω | ¬ ω ∉ s} = s := by ext ω; simp
    rwa [heq] at h
  rw [measureReal_def, h0, ENNReal.toReal_zero]

private lemma tendsto_measureReal_of_ae_eventually {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : ℕ → Set Ω}
    (hA : ∀ᵐ ω ∂P, ∀ᶠ N in atTop, ω ∈ A N) :
    Tendsto (fun N ↦ P.real (A N)) atTop (𝓝 1) := by
  let B : ℕ → Set Ω := fun k ↦ ⋂ j ≥ k, A j
  have hm : Monotone B := fun _ _ hk _ hω ↦
    Set.mem_iInter₂.mpr fun j hj ↦ Set.mem_iInter₂.mp hω j (hk.trans hj)
  have huniv : ∀ᵐ ω ∂P, ω ∈ ⋃ k, B k := by
    filter_upwards [hA] with ω hω
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hω
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iInter₂.mpr hk⟩
  have hB_meas : Tendsto (P ∘ B) atTop (𝓝 1) := by
    simpa only [measure_eq_one_of_ae huniv] using tendsto_measure_iUnion_atTop (μ := P) hm
  have hB_real : Tendsto (fun N ↦ P.real (B N)) atTop (𝓝 1) := by
    simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hB_meas
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hB_real tendsto_const_nhds
    (fun N ↦ measureReal_mono fun ω hω ↦ Set.mem_iInter₂.mp hω N le_rfl) (fun N ↦ ?_)
  simpa only [probReal_univ] using measureReal_mono (μ := P) (Set.subset_univ (A N))

/-! ### Multi-trial growth factor coefficient identities and Shannon entropy bridge -/

section MultiTrialGFC

/-- At the optimal Kelly betting fraction `kellyFraction p`, `kellyUtility` equals
`Real.log 2 - binaryGameEntropy p (1 - p)` for `0 < p < 1`. -/
theorem kellyUtility_kellyFraction_eq_log_two_sub_binaryGameEntropy {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    kellyUtility (kellyFraction p) p = Real.log 2 - binaryGameEntropy p (1 - p) := by
  rw [kellyUtility_kellyFraction_eq_log_two_sub_binEntropy hp0 hp1, binaryGameEntropy_one_sub]

section Pointwise

variable {Ω : Type*}

/-- For nonzero initial wealth `W₀ ≠ 0`, the wealth ratio `kellyWealth W₀ F Z N ω / W₀` equals
`∏ i ∈ Finset.range N, (1 + F * Z i ω)`. -/
theorem kellyWealth_div_eq_mul_prod {W₀ : ℝ} (hW₀ : W₀ ≠ 0) (F : ℝ) (Z : ℕ → Ω → ℝ)
    (N : ℕ) (ω : Ω) :
    kellyWealth W₀ F Z N ω / W₀ = ∏ i ∈ Finset.range N, (1 + F * Z i ω) := by
  rw [kellyWealth_eq_mul_prod, mul_div_cancel_left₀ _ hW₀]

/-- When `W₀ ≠ 0` and the first `N` outcomes lie in `{1, -1}`, the wealth ratio factors into
`(1 + F) ^ winCount Z N ω * (1 - F) ^ lossCount Z N ω`. -/
theorem kellyWealth_div_eq_pow_winCount_lossCount {W₀ : ℝ} (hW₀ : W₀ ≠ 0) (F : ℝ)
    {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω} (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    kellyWealth W₀ F Z N ω / W₀ =
      (1 + F) ^ winCount Z N ω * (1 - F) ^ lossCount Z N ω := by
  rw [kellyWealth_eq_pow_winCount_lossCount W₀ F hZ, mul_assoc, mul_div_cancel_left₀ _ hW₀]

/-- When `W₀ ≠ 0`, `|F| < 1`, and the first `N` outcomes lie in `{1, -1}`, the wealth ratio
`kellyWealth W₀ F Z N ω / W₀` is strictly positive. -/
theorem kellyWealth_div_pos {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hW₀ : W₀ ≠ 0) (hF : |F| < 1) (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    0 < kellyWealth W₀ F Z N ω / W₀ := by
  obtain ⟨hF1, hF2⟩ := abs_lt.mp hF
  rw [kellyWealth_div_eq_pow_winCount_lossCount hW₀ F hZ]
  exact mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)

/-- Pointwise sum expansion of `Real.log (kellyWealth W₀ F Z N ω / W₀)` when `W₀ ≠ 0`, `|F| < 1`,
and the first `N` outcomes lie in `{1, -1}`. -/
theorem log_kellyWealth_div_eq_sum {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hW₀ : W₀ ≠ 0) (hF : |F| < 1) (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    Real.log (kellyWealth W₀ F Z N ω / W₀) =
      ∑ i ∈ Finset.range N, Real.log (1 + F * Z i ω) := by
  obtain ⟨hF1, hF2⟩ := abs_lt.mp hF
  rw [kellyWealth_div_eq_mul_prod hW₀, Real.log_prod]
  intro i hi
  rcases hZ i (Finset.mem_range.mp hi) with h1 | hneg1
  · rw [h1]; linarith
  · rw [hneg1]; linarith

/-- Pointwise decomposition of the per-trial log-wealth ratio into empirical win and loss
frequencies when `W₀ ≠ 0`, `|F| < 1`, and the first `N` outcomes lie in `{1, -1}`. -/
theorem inv_mul_log_kellyWealth_div {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hW₀ : W₀ ≠ 0) (hF : |F| < 1) (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    (N : ℝ)⁻¹ * Real.log (kellyWealth W₀ F Z N ω / W₀) =
      ((winCount Z N ω : ℝ) / N) * Real.log (1 + F) +
        ((lossCount Z N ω : ℝ) / N) * Real.log (1 - F) := by
  obtain ⟨hF1, hF2⟩ := abs_lt.mp hF
  have h1 : (1 + F) ^ winCount Z N ω ≠ 0 := pow_ne_zero _ (by linarith)
  have h2 : (1 - F) ^ lossCount Z N ω ≠ 0 := pow_ne_zero _ (by linarith)
  rw [kellyWealth_div_eq_pow_winCount_lossCount hW₀ F hZ, Real.log_mul h1 h2, Real.log_pow,
    Real.log_pow]
  ring

/-- Pointwise equivalence between `Real.log (|kellyWealth W₀ F Z N ω / W₀| ^ ((1 : ℝ) / N))` and
`(N : ℝ)⁻¹ * Real.log (kellyWealth W₀ F Z N ω / W₀)` when `W₀ ≠ 0`, `|F| < 1`, and the first `N`
outcomes lie in `{1, -1}`. -/
theorem log_abs_kellyWealth_div_rpow {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hW₀ : W₀ ≠ 0) (hF : |F| < 1) (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    Real.log (|kellyWealth W₀ F Z N ω / W₀| ^ ((1 : ℝ) / N)) =
      (N : ℝ)⁻¹ * Real.log (kellyWealth W₀ F Z N ω / W₀) := by
  have hpos := kellyWealth_div_pos hW₀ hF hZ
  rw [abs_of_pos hpos, Real.log_rpow hpos, one_div]

/-- Pointwise expansion of the fractional-exponent log-growth expression
`Real.log ((1 + F) ^ (winCount / N) * (1 - F) ^ (lossCount / N))` when `|F| < 1`. -/
theorem log_rpow_winCount_lossCount {F : ℝ} (hF : |F| < 1) (Z : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    Real.log
        ((1 + F) ^ ((winCount Z N ω : ℝ) / N) * (1 - F) ^ ((lossCount Z N ω : ℝ) / N)) =
      ((winCount Z N ω : ℝ) / N) * Real.log (1 + F) +
        ((lossCount Z N ω : ℝ) / N) * Real.log (1 - F) := by
  obtain ⟨hF1, hF2⟩ := abs_lt.mp hF
  have h1 : 0 < 1 + F := by linarith
  have h2 : 0 < 1 - F := by linarith
  rw [Real.log_mul (Real.rpow_pos_of_pos h1 _).ne' (Real.rpow_pos_of_pos h2 _).ne',
    Real.log_rpow h1, Real.log_rpow h2]

/-- Pointwise equality between the geometric-mean log-wealth ratio and the fractional-exponent
win/loss formula when `W₀ ≠ 0`, `|F| < 1`, and the first `N` outcomes lie in `{1, -1}`. -/
theorem log_abs_kellyWealth_div_rpow_eq_log_rpow_winCount_lossCount {W₀ F : ℝ}
    {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hW₀ : W₀ ≠ 0) (hF : |F| < 1) (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    Real.log (|kellyWealth W₀ F Z N ω / W₀| ^ ((1 : ℝ) / N)) =
      Real.log ((1 + F) ^ ((winCount Z N ω : ℝ) / N) * (1 - F) ^ ((lossCount Z N ω : ℝ) / N)) := by
  rw [log_abs_kellyWealth_div_rpow hW₀ hF hZ, inv_mul_log_kellyWealth_div hW₀ hF hZ,
    log_rpow_winCount_lossCount hF]

end Pointwise

section Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- Almost-everywhere decomposition of the per-trial log-wealth ratio into empirical win and loss
frequencies under `{1, -1}` Bernoulli marginals with `W₀ ≠ 0` and `|F| < 1`. -/
theorem ae_inv_mul_log_kellyWealth_div {W₀ F : ℝ}
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : W₀ ≠ 0) (hF : |F| < 1) (N : ℕ) :
    (fun ω ↦ (N : ℝ)⁻¹ * Real.log (kellyWealth W₀ F Z N ω / W₀)) =ᵐ[P]
      fun ω ↦ ((winCount Z N ω : ℝ) / N) * Real.log (1 + F) +
        ((lossCount Z N ω : ℝ) / N) * Real.log (1 - F) := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  exact inv_mul_log_kellyWealth_div hW₀ hF hω

/-- Multi-trial expectation identity `P[(1 / N) * log (W(N) / W₀)] = kellyUtility F p` for `N ≠ 0`,
`W₀ ≠ 0`, and `|F| < 1`, proved via the expected empirical win and loss frequencies. -/
theorem integral_inv_mul_log_kellyWealth_div {N : ℕ} {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hN : N ≠ 0) (hW₀ : W₀ ≠ 0) (hF : |F| < 1) :
    P[fun ω ↦ (N : ℝ)⁻¹ * Real.log (kellyWealth W₀ F Z N ω / W₀)] = kellyUtility F p := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hintU : Integrable (fun ω ↦ ((winCount Z N ω : ℝ) / N) * Real.log (1 + F)) P :=
    (((memLp_cast_winCount hindep hZ N).integrable one_le_two).div_const (N : ℝ)).mul_const _
  have hintV : Integrable (fun ω ↦ ((lossCount Z N ω : ℝ) / N) * Real.log (1 - F)) P :=
    (((memLp_cast_lossCount hindep hZ N).integrable one_le_two).div_const (N : ℝ)).mul_const _
  rw [integral_congr_ae (ae_inv_mul_log_kellyWealth_div hZ hW₀ hF N), integral_add hintU hintV,
    integral_mul_const, integral_mul_const, integral_div_winCount hindep hZ hN,
    integral_div_lossCount hindep hZ hN, kellyUtility_def]

/-- Multi-trial expectation identity
`P[log (|W(N) / W₀| ^ (1 / N))] = kellyUtility F p` for `N ≠ 0`, `W₀ ≠ 0`, and `|F| < 1`. -/
theorem integral_log_abs_kellyWealth_div_rpow {N : ℕ} {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hN : N ≠ 0) (hW₀ : W₀ ≠ 0) (hF : |F| < 1) :
    P[fun ω ↦ Real.log (|kellyWealth W₀ F Z N ω / W₀| ^ ((1 : ℝ) / N))] = kellyUtility F p := by
  have hae : (fun ω ↦ Real.log (|kellyWealth W₀ F Z N ω / W₀| ^ ((1 : ℝ) / N))) =ᵐ[P]
      fun ω ↦ (N : ℝ)⁻¹ * Real.log (kellyWealth W₀ F Z N ω / W₀) := by
    filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
    exact log_abs_kellyWealth_div_rpow hW₀ hF hω
  rw [integral_congr_ae hae, integral_inv_mul_log_kellyWealth_div hindep hZ hN hW₀ hF]

/-- Multi-trial expectation identity
`P[log ((1 + F) ^ (winCount / N) * (1 - F) ^ (lossCount / N))] = kellyUtility F p` for `N ≠ 0` and
`|F| < 1`. -/
theorem integral_log_rpow_winCount_lossCount {N : ℕ} {F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hN : N ≠ 0) (hF : |F| < 1) :
    P[fun ω ↦ Real.log
      ((1 + F) ^ ((winCount Z N ω : ℝ) / N) * (1 - F) ^ ((lossCount Z N ω : ℝ) / N))] =
      kellyUtility F p := by
  have hae : (fun ω ↦ Real.log
      ((1 + F) ^ ((winCount Z N ω : ℝ) / N) * (1 - F) ^ ((lossCount Z N ω : ℝ) / N))) =ᵐ[P]
      fun ω ↦ (N : ℝ)⁻¹ * Real.log (kellyWealth 1 F Z N ω / 1) := by
    filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
    rw [inv_mul_log_kellyWealth_div one_ne_zero hF hω, log_rpow_winCount_lossCount hF]
  rw [integral_congr_ae hae, integral_inv_mul_log_kellyWealth_div hindep hZ hN one_ne_zero hF]

end Expectation

end MultiTrialGFC

/-! ### Strong Law of Large Numbers for logarithmic wealth growth -/

section StrongLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

private lemma ae_tendsto_inv_mul_sum_log (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (F : ℝ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, Real.log (1 + F * Z i ω))
      atTop (𝓝 (kellyUtility F p)) := by
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 + F * x)
  have hφ : Measurable φ := by fun_prop
  let X : ℕ → Ω → ℝ := fun i ω ↦ φ (Z i ω)
  have hint0 : Integrable (X 0) P := by
    have hint_map : Integrable φ (P.map (Z 0)) := by
      rw [(hZ 0).map_eq]
      exact integrable_bernoulliMeasure (1 : ℝ) (-1 : ℝ) p φ
    exact (integrable_map_measure hφ.aestronglyMeasurable (hZ 0).aemeasurable).mp hint_map
  have hindepX : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j := fun _ _ hij ↦
    (hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ)).indepFun hij
  have hidentX : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    (IdentDistrib.mk (hZ i).aemeasurable (hZ 0).aemeasurable
      ((hZ i).map_eq.trans (hZ 0).map_eq.symm)).comp hφ
  have hmean : P[X 0] = kellyUtility F p := by
    calc
      P[X 0] = ∫ x, φ x ∂Ber((1 : ℝ), (-1 : ℝ), p) :=
        (hZ 0).integral_comp hφ.aestronglyMeasurable
      _ = kellyUtility F p := by
        rw [integral_bernoulliMeasure, kellyUtility_def]
        simp only [φ, smul_eq_mul]
        congr 2 <;> congr 1 <;> ring
  have hslln := ProbabilityTheory.strong_law_ae X hint0 hindepX hidentX
  rw [hmean] at hslln
  simpa only [X, φ, smul_eq_mul] using hslln

/-- Strong Law of Large Numbers for the per-trial logarithmic wealth ratio: when `0 < W₀` and
`|F| < 1`, `(N : ℝ)⁻¹ * log (W(N) / W₀)` converges almost surely to `kellyUtility F p`. -/
theorem ae_tendsto_div_log_kellyWealth_div {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (kellyWealth W₀ F Z N ω / W₀))
      atTop (𝓝 (kellyUtility F p)) := by
  filter_upwards [ae_forall_eq_one_or_neg_one hZ, ae_tendsto_inv_mul_sum_log hindep hZ F]
    with ω hω hslln
  have heq : (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (kellyWealth W₀ F Z N ω / W₀)) =
      fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, Real.log (1 + F * Z i ω) := by
    funext N
    rw [log_kellyWealth_div_eq_sum hW₀.ne' hF fun i _ ↦ hω i]
  rwa [heq]

/-- Almost-sure convergence of the geometric-mean log-wealth ratio
`Real.log (|W(N) / W₀| ^ (1 / N))` to `kellyUtility F p` when `0 < W₀` and `|F| < 1`. -/
theorem ae_tendsto_log_abs_kellyWealth_div_rpow {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ Real.log (|kellyWealth W₀ F Z N ω / W₀| ^ ((1 : ℝ) / N)))
      atTop (𝓝 (kellyUtility F p)) := by
  filter_upwards [ae_forall_eq_one_or_neg_one hZ,
    ae_tendsto_div_log_kellyWealth_div hindep hZ hW₀ hF] with ω hω htend
  have heq : (fun N : ℕ ↦ Real.log (|kellyWealth W₀ F Z N ω / W₀| ^ ((1 : ℝ) / N))) =
      fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (kellyWealth W₀ F Z N ω / W₀) := by
    funext N
    exact log_abs_kellyWealth_div_rpow hW₀.ne' hF fun i _ ↦ hω i
  rwa [heq]

/-- Strong Law of Large Numbers for logarithmic wealth: when `0 < W₀` and `|F| < 1`,
`logKellyWealth W₀ F Z N ω / N` converges almost surely to `kellyUtility F p`. -/
theorem ae_tendsto_div_logKellyWealth {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ logKellyWealth W₀ F Z N ω / N) atTop (𝓝 (kellyUtility F p)) := by
  have hinit : Tendsto (fun N : ℕ ↦ Real.log W₀ / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [ae_forall_eq_one_or_neg_one hZ, ae_tendsto_inv_mul_sum_log hindep hZ F]
    with ω hω hslln
  have hsum := hinit.add hslln
  rw [ zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N _hN
  rw [logKellyWealth_eq_add_sum hW₀ hF fun i _ ↦ hω i, add_div, div_eq_inv_mul (∑ i ∈ _, _)]

end StrongLaw

/-! ### Positive-utility regime: almost-sure divergence to `∞` and trajectory infimum analysis -/

section PositiveUtilityRegime

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- When `0 < W₀`, `|F| < 1`, and `0 < kellyUtility F p`, logarithmic wealth
`logKellyWealth W₀ F Z N ω` almost surely diverges to `+∞`. -/
theorem ae_tendsto_logKellyWealth_atTop {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : 0 < kellyUtility F p) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ logKellyWealth W₀ F Z N ω) atTop atTop := by
  have hlin : Tendsto (fun N : ℕ ↦ (kellyUtility F p / 2) * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hU) tendsto_natCast_atTop_atTop
  filter_upwards [ae_tendsto_div_logKellyWealth hindep hZ hW₀ hF] with ω htend
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [htend.eventually (lt_mem_nhds (half_lt_self hU)), eventually_gt_atTop 0]
    with N hgt hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ((lt_div_iff₀ hN_pos).mp hgt).le

/-- When `0 < W₀`, `|F| < 1`, and `0 < kellyUtility F p`, arithmetic wealth
`kellyWealth W₀ F Z N ω` almost surely diverges to `+∞`. -/
theorem ae_tendsto_kellyWealth_atTop {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : 0 < kellyUtility F p) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ kellyWealth W₀ F Z N ω) atTop atTop := by
  filter_upwards [ae_forall_eq_one_or_neg_one hZ,
    ae_tendsto_logKellyWealth_atTop hindep hZ hW₀ hF hU] with ω hω hlog
  have hexp : (fun N ↦ kellyWealth W₀ F Z N ω) =
      fun N ↦ Real.exp (logKellyWealth W₀ F Z N ω) :=
    funext fun N ↦ (exp_logKellyWealth hW₀ hF fun i _ ↦ hω i).symm
  rw [hexp]
  exact Real.tendsto_exp_atTop.comp hlog

/-- In a favorable binary game (`1 / 2 < p < 1`) with `0 < W₀` and betting fraction
`F ∈ (0, criticalFraction p)`, `kellyWealth W₀ F Z N ω` almost surely diverges to `+∞`. -/
theorem ae_tendsto_kellyWealth_atTop_of_mem_Ioo_criticalFraction {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hF : F ∈ Set.Ioo 0 (criticalFraction p)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ kellyWealth W₀ F Z N ω) atTop atTop := by
  have hc1 : criticalFraction (p : ℝ) < 1 := criticalFraction_lt_one hp hp1
  have hF_Ico : F ∈ Set.Ico 0 1 := ⟨hF.1.le, hF.2.trans hc1⟩
  exact ae_tendsto_kellyWealth_atTop hindep hZ hW₀
    (abs_lt.mpr ⟨by linarith [hF.1], hF_Ico.2⟩)
    ((kellyUtility_pos_iff hp hp1 hF_Ico).mpr hF)

/-- When `0 < W₀`, `|F| < 1`, and `0 < kellyUtility F p`, the event that `kellyWealth W₀ F Z N ω`
diverges to `+∞` has unit probability. -/
theorem measureReal_tendsto_kellyWealth_atTop_eq_one {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : 0 < kellyUtility F p) :
    P.real {ω | Tendsto (fun N ↦ kellyWealth W₀ F Z N ω) atTop atTop} = 1 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact measureReal_eq_one_of_ae (ae_tendsto_kellyWealth_atTop hindep hZ hW₀ hF hU)

/-- When `0 < W₀`, `|F| < 1`, and `0 < kellyUtility F p`, the `EReal`-valued limit inferior of
`kellyWealth W₀ F Z N ω` as `N → ∞` almost surely equals `⊤`. -/
theorem ae_liminf_kellyWealth_eq_top {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : 0 < kellyUtility F p) :
    ∀ᵐ ω ∂P, Filter.liminf (fun N ↦ (kellyWealth W₀ F Z N ω : EReal)) atTop = ⊤ := by
  filter_upwards [ae_tendsto_kellyWealth_atTop hindep hZ hW₀ hF hU] with ω htend
  have hle : ∀ r : ℝ, ((r + 1 : ℝ) : EReal) ≤
      Filter.liminf (fun N ↦ (kellyWealth W₀ F Z N ω : EReal)) atTop := fun r ↦
    le_liminf_of_le (by isBoundedDefault)
      ((tendsto_atTop.mp htend (r + 1)).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)
  generalize hy : Filter.liminf (fun N ↦ (kellyWealth W₀ F Z N ω : EReal)) atTop = y at hle
  induction y using EReal.rec with
  | bot => exact False.elim (not_le_of_gt (EReal.bot_lt_coe (0 + 1)) (hle 0))
  | coe r =>
    have hr : r + 1 ≤ r := EReal.coe_le_coe_iff.mp (hle r)
    linarith
  | top => rfl

/-- When `0 < W₀`, `|F| < 1`, and `0 < kellyUtility F p`, the asymptotic limit inferior of
`kellyWealth W₀ F Z N ω` exceeds every threshold `M : ℝ` with probability `1`. -/
theorem measureReal_liminf_kellyWealth_gt_eq_one {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : 0 < kellyUtility F p) (M : ℝ) :
    P.real {ω | (M : EReal) < Filter.liminf (fun N ↦ (kellyWealth W₀ F Z N ω : EReal)) atTop} =
      1 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine measureReal_eq_one_of_ae ?_
  filter_upwards [ae_liminf_kellyWealth_eq_top hindep hZ hW₀ hF hU] with ω htop
  rw [htop]
  exact EReal.coe_lt_top M

/-- When `0 < W₀`, `|F| < 1`, and `0 < kellyUtility F p`, the probability that
`kellyWealth W₀ F Z N ω` exceeds any threshold `M : ℝ` tends to `1` as `N → ∞`. -/
theorem tendsto_measureReal_kellyWealth_gt {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : 0 < kellyUtility F p) (M : ℝ) :
    Tendsto (fun N ↦ P.real {ω | M < kellyWealth W₀ F Z N ω}) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine tendsto_measureReal_of_ae_eventually ?_
  filter_upwards [ae_tendsto_kellyWealth_atTop hindep hZ hW₀ hF hU] with ω htend
  exact htend.eventually (eventually_gt_atTop M)

/-- When `0 < W₀`, `|F| < 1`, and `0 < kellyUtility F p`, the probability that
`kellyWealth W₀ F Z N ω` stays at or below any threshold `M : ℝ` tends to `0` as `N → ∞`. -/
theorem tendsto_measureReal_kellyWealth_le_eq_zero {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : 0 < kellyUtility F p) (M : ℝ) :
    Tendsto (fun N ↦ P.real {ω | kellyWealth W₀ F Z N ω ≤ M}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hgt := tendsto_measureReal_kellyWealth_gt hindep hZ hW₀ hF hU M
  have heq : (fun N ↦ P.real {ω | kellyWealth W₀ F Z N ω ≤ M}) =
      fun N ↦ 1 - P.real {ω | M < kellyWealth W₀ F Z N ω} := by
    funext N
    have hcompl : {ω | kellyWealth W₀ F Z N ω ≤ M} = {ω | M < kellyWealth W₀ F Z N ω}ᶜ := by
      ext ω; simp [not_lt]
    have hnull : NullMeasurableSet {ω | M < kellyWealth W₀ F Z N ω} P :=
      (aemeasurable_kellyWealth (fun i ↦ (hZ i).aemeasurable) W₀ F N).nullMeasurable
        measurableSet_Ioi
    rw [hcompl, probReal_compl_eq_one_sub₀ hnull]
  rw [heq]
  simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hgt

/-- Whenever `0 ≤ W₀`, `|F| ≤ 1`, and `W₀ ≤ M`, the trajectory infimum
`⨅ N : ℕ, kellyWealth W₀ F Z N ω` never exceeds `W₀ ≤ M` on the full-measure `{1, -1}` event, so
`P.real {ω | M < ⨅ N : ℕ, kellyWealth W₀ F Z N ω} = 0`. -/
theorem measureReal_iInf_kellyWealth_gt_eq_zero_of_ge {W₀ F M : ℝ}
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hF : |F| ≤ 1) (hM : W₀ ≤ M) :
    P.real {ω | M < ⨅ N : ℕ, kellyWealth W₀ F Z N ω} = 0 := by
  refine measureReal_eq_zero_of_ae_not ?_
  filter_upwards [ae_forall_eq_one_or_neg_one hZ] with ω hω hgt
  have hbdd : BddBelow (Set.range fun N ↦ kellyWealth W₀ F Z N ω) :=
    ⟨0, by rintro _ ⟨N, rfl⟩; exact kellyWealth_nonneg hW₀ hF fun i _ ↦ hω i⟩
  have hle : ⨅ N : ℕ, kellyWealth W₀ F Z N ω ≤ W₀ := by
    simpa only [kellyWealth_zero] using ciInf_le hbdd 0
  exact not_lt_of_ge (hle.trans hM) hgt

/-- For any `0 ≤ W₀`, `0 < M`, `p < 1`, and `F ∈ (0, 1)`, a sufficiently long initial streak of
losses reduces `kellyWealth W₀ F Z k ω` below `M` with positive probability `(1 - p) ^ k > 0`, so
`P.real {ω | M < ⨅ N : ℕ, kellyWealth W₀ F Z N ω} < 1`. -/
theorem measureReal_iInf_kellyWealth_gt_lt_one {W₀ F M : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 ≤ W₀) (hM : 0 < M) (hp1 : (p : ℝ) < 1) (hF : F ∈ Set.Ioo 0 1) :
    P.real {ω | M < ⨅ N : ℕ, kellyWealth W₀ F Z N ω} < 1 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have habs : |F| ≤ 1 := abs_le.mpr ⟨by linarith [hF.1], hF.2.le⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, W₀ * (1 - F) ^ k ≤ M := by
    rcases eq_or_lt_of_le hW₀ with rfl | hW₀_pos
    · exact ⟨0, by simp [hM.le]⟩
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (y := 1 - F) (div_pos hM hW₀_pos)
        (by linarith [hF.1])
      exact ⟨k, by linarith [(lt_div_iff₀ hW₀_pos).mp hk]⟩
  let A : Set Ω := {ω | lossCount Z k ω = k}
  let B : Set Ω := {ω | ∀ i, Z i ω = 1 ∨ Z i ω = -1}
  have hAE_eq : (A ∩ B : Set Ω) =ᵐ[P] A := by
    filter_upwards [ae_forall_eq_one_or_neg_one hZ] with ω hω
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  have hAB_null : NullMeasurableSet (A ∩ B) P :=
    ((hasLaw_lossCount hindep hZ k).aemeasurable.nullMeasurable
      (measurableSet_singleton k)).congr hAE_eq.symm
  have hsub : {ω | M < ⨅ N : ℕ, kellyWealth W₀ F Z N ω} ⊆ (A ∩ B)ᶜ := by
    intro ω hgt ⟨hloss, hω⟩
    have hloss' : lossCount Z k ω = k := hloss
    have hbdd : BddBelow (Set.range fun N ↦ kellyWealth W₀ F Z N ω) :=
      ⟨0, by rintro _ ⟨N, rfl⟩; exact kellyWealth_nonneg hW₀ habs fun i _ ↦ hω i⟩
    have hwin : winCount Z k ω = 0 := by
      have hpart := winCount_add_lossCount_eq (Z := Z) (N := k) (ω := ω) fun i _ ↦ hω i
      omega
    have hWk : kellyWealth W₀ F Z k ω = W₀ * (1 - F) ^ k := by
      rw [kellyWealth_eq_pow_winCount_lossCount W₀ F fun i _ ↦ hω i, hwin, hloss', pow_zero,
        mul_one]
    exact not_lt_of_ge ((ciInf_le hbdd k).trans (hWk ▸ hk)) hgt
  have hprobA : P.real (A ∩ B) = (1 - (p : ℝ)) ^ k := by
    rw [measureReal_congr hAE_eq, measureReal_lossCount_eq hindep hZ k k]
    simp
  have hle_compl : P.real {ω | M < ⨅ N : ℕ, kellyWealth W₀ F Z N ω} ≤ 1 - (1 - (p : ℝ)) ^ k := by
    calc
      P.real {ω | M < ⨅ N : ℕ, kellyWealth W₀ F Z N ω}
        ≤ P.real (A ∩ B)ᶜ := measureReal_mono hsub
      _ = 1 - P.real (A ∩ B) := probReal_compl_eq_one_sub₀ hAB_null
      _ = 1 - (1 - (p : ℝ)) ^ k := by rw [hprobA]
  have hpos : 0 < (1 - (p : ℝ)) ^ k := pow_pos (sub_pos.mpr hp1) k
  linarith

/-- On the canonical binary game `(ℕ → ℝ, bernoulliGameMeasure p)` with `0 < W₀`, `0 < M`,
`p < 1`, and `F ∈ (0, 1)`, the probability that the trajectory infimum
`⨅ N : ℕ, kellyWealth W₀ F bernoulliOutcome N ω` exceeds `M` is strictly less than `1`. -/
theorem errata_rem_3_10_1_measureReal_iInf_gt_lt_one {W₀ F M : ℝ} {p : unitInterval}
    (hW₀ : 0 < W₀) (hM : 0 < M) (hp1 : (p : ℝ) < 1) (hF : F ∈ Set.Ioo 0 1) :
    (bernoulliGameMeasure p).real
      {ω | M < ⨅ N : ℕ, kellyWealth W₀ F bernoulliOutcome N ω} < 1 :=
  measureReal_iInf_kellyWealth_gt_lt_one (iIndepFun_bernoulliOutcome p)
    (hasLaw_bernoulliOutcome p) hW₀.le hM hp1 hF

/-- Throughout the positive-utility regime `F ∈ (0, criticalFraction p)` of a favorable binary
game (`1 / 2 < p < 1`) with `0 < W₀` and `0 < M`, `0 < kellyUtility F p` holds while
`(bernoulliGameMeasure p).real {ω | M < ⨅ N : ℕ, kellyWealth W₀ F bernoulliOutcome N ω} < 1`. -/
theorem errata_rem_3_10_1_pos_kellyUtility {W₀ F M : ℝ} {p : unitInterval}
    (hW₀ : 0 < W₀) (hM : 0 < M) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hF : F ∈ Set.Ioo 0 (criticalFraction p)) :
    0 < kellyUtility F p ∧
      (bernoulliGameMeasure p).real
        {ω | M < ⨅ N : ℕ, kellyWealth W₀ F bernoulliOutcome N ω} < 1 := by
  have hc1 : criticalFraction (p : ℝ) < 1 := criticalFraction_lt_one hp hp1
  have hF_Ioo : F ∈ Set.Ioo 0 1 := ⟨hF.1, hF.2.trans hc1⟩
  exact ⟨(kellyUtility_pos_iff hp hp1 ⟨hF_Ioo.1.le, hF_Ioo.2⟩).mpr hF,
    errata_rem_3_10_1_measureReal_iInf_gt_lt_one hW₀ hM hp1 hF_Ioo⟩

/-- Concrete counterexample at `W₀ = 1`, `M = 1 / 2`, `p = 3 / 5`, and `F = kellyFraction (3 / 5)`
showing that `0 < kellyUtility F p` while the probability that the trajectory infimum exceeds
`1 / 2` is strictly less than `1`. -/
theorem errata_rem_3_10_1_three_fifths :
    let p : unitInterval := ⟨3 / 5, by norm_num⟩
    0 < kellyUtility (kellyFraction (p : ℝ)) (p : ℝ) ∧
      (bernoulliGameMeasure p).real
        {ω | (1 / 2 : ℝ) <
          ⨅ N : ℕ, kellyWealth 1 (kellyFraction (p : ℝ)) bernoulliOutcome N ω} < 1 := by
  intro p
  have hp : 1 / 2 < (p : ℝ) := by norm_num [p]
  have hp1 : (p : ℝ) < 1 := by norm_num [p]
  have hk_pos : 0 < kellyFraction (p : ℝ) := by
    rw [kellyFraction_def]
    norm_num [p]
  exact errata_rem_3_10_1_pos_kellyUtility zero_lt_one (by norm_num) hp hp1
    ⟨hk_pos, kellyFraction_lt_criticalFraction hp hp1⟩

end PositiveUtilityRegime

/-! ### Negative-utility overbetting regime: almost-sure ruin `W(N) → 0` -/

section NegativeUtilityRegime

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- When `0 < W₀`, `|F| < 1`, and `kellyUtility F p < 0`, logarithmic wealth
`logKellyWealth W₀ F Z N ω` almost surely diverges to `-∞`. -/
theorem ae_tendsto_logKellyWealth_atBot {W₀ F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : 0 < W₀) (hF : |F| < 1) (hU : kellyUtility F p < 0) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ logKellyWealth W₀ F Z N ω) atTop atBot := by
  have hlin : Tendsto (fun N : ℕ ↦ (kellyUtility F p / 2) * (N : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
  filter_upwards [ae_tendsto_div_logKellyWealth hindep hZ hW₀ hF] with ω htend
  refine tendsto_atBot_mono' atTop ?_ hlin
  have hhalf : kellyUtility F p < kellyUtility F p / 2 := by linarith
  filter_upwards [htend.eventually (gt_mem_nhds hhalf), eventually_gt_atTop 0]
    with N hlt hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact ((div_lt_iff₀ hN_pos).mp hlt).le

/-- When `|F| < 1` and `kellyUtility F p < 0`, arithmetic wealth `kellyWealth W₀ F Z N ω`
converges almost surely to `0` for every initial bankroll `W₀`. -/
theorem ae_tendsto_kellyWealth_zero {F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (W₀ : ℝ) (hF : |F| < 1) (hU : kellyUtility F p < 0) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ kellyWealth W₀ F Z N ω) atTop (𝓝 0) := by
  filter_upwards [ae_forall_eq_one_or_neg_one hZ,
    ae_tendsto_logKellyWealth_atBot hindep hZ zero_lt_one hF hU] with ω hω hlog
  have h1 : Tendsto (fun N ↦ kellyWealth 1 F Z N ω) atTop (𝓝 0) := by
    have hexp : (fun N ↦ kellyWealth 1 F Z N ω) =
        fun N ↦ Real.exp (logKellyWealth 1 F Z N ω) :=
      funext fun N ↦ (exp_logKellyWealth zero_lt_one hF fun i _ ↦ hω i).symm
    rw [hexp]
    exact Real.tendsto_exp_atBot.comp hlog
  have hscale : (fun N ↦ kellyWealth W₀ F Z N ω) = fun N ↦ W₀ * kellyWealth 1 F Z N ω := by
    funext N
    rw [kellyWealth_eq_mul_prod, kellyWealth_eq_mul_prod, one_mul]
  rw [hscale]
  simpa only [mul_zero] using h1.const_mul W₀

/-- In a favorable binary game (`1 / 2 < p < 1`) with overbetting fraction
`F ∈ (criticalFraction p, 1)`, `kellyWealth W₀ F Z N ω` converges almost surely to `0`. -/
theorem ae_tendsto_kellyWealth_zero_of_mem_Ioo_criticalFraction {F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (W₀ : ℝ) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hF : F ∈ Set.Ioo (criticalFraction p) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ kellyWealth W₀ F Z N ω) atTop (𝓝 0) := by
  have hc0 : 0 < criticalFraction (p : ℝ) := criticalFraction_pos hp hp1
  have hF_Ico : F ∈ Set.Ico 0 1 := ⟨(hc0.trans hF.1).le, hF.2⟩
  exact ae_tendsto_kellyWealth_zero hindep hZ W₀
    (abs_lt.mpr ⟨by linarith [hF_Ico.1], hF_Ico.2⟩)
    ((kellyUtility_neg_iff hp hp1 hF_Ico).mpr hF)

/-- When `|F| < 1` and `kellyUtility F p < 0`, the event that `kellyWealth W₀ F Z N ω` converges
to `0` has probability `1`. -/
theorem measureReal_tendsto_kellyWealth_zero_eq_one {F : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (W₀ : ℝ) (hF : |F| < 1) (hU : kellyUtility F p < 0) :
    P.real {ω | Tendsto (fun N ↦ kellyWealth W₀ F Z N ω) atTop (𝓝 0)} = 1 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact measureReal_eq_one_of_ae (ae_tendsto_kellyWealth_zero hindep hZ W₀ hF hU)

/-- When `|F| < 1` and `kellyUtility F p < 0`, for every `ε > 0` the probability that
`kellyWealth W₀ F Z N ω ≤ ε` converges to `1` as `N → ∞`. -/
theorem tendsto_measureReal_kellyWealth_le_pos {F ε : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (W₀ : ℝ) (hF : |F| < 1) (hU : kellyUtility F p < 0) (hε : 0 < ε) :
    Tendsto (fun N ↦ P.real {ω | kellyWealth W₀ F Z N ω ≤ ε}) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine tendsto_measureReal_of_ae_eventually ?_
  filter_upwards [ae_tendsto_kellyWealth_zero hindep hZ W₀ hF hU] with ω htend
  exact (htend.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le

/-- In a favorable binary game (`1 / 2 < p < 1`) with overbetting fraction
`F ∈ (criticalFraction p, 1)`, for every `ε > 0` the probability that
`kellyWealth W₀ F Z N ω ≤ ε` converges to `1` as `N → ∞`. -/
theorem tendsto_measureReal_kellyWealth_le_pos_of_mem_Ioo_criticalFraction {F ε : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (W₀ : ℝ) (hp : 1 / 2 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hF : F ∈ Set.Ioo (criticalFraction p) 1) (hε : 0 < ε) :
    Tendsto (fun N ↦ P.real {ω | kellyWealth W₀ F Z N ω ≤ ε}) atTop (𝓝 1) := by
  have hc0 : 0 < criticalFraction (p : ℝ) := criticalFraction_pos hp hp1
  have hF_Ico : F ∈ Set.Ico 0 1 := ⟨(hc0.trans hF.1).le, hF.2⟩
  exact tendsto_measureReal_kellyWealth_le_pos hindep hZ W₀
    (abs_lt.mpr ⟨by linarith [hF_Ico.1], hF_Ico.2⟩)
    ((kellyUtility_neg_iff hp hp1 hF_Ico).mpr hF) hε

end NegativeUtilityRegime

/-! ### Full-bankroll wagering (`F = 1`): probabilistic ruin vs. deterministic doubling -/

section FullBankroll

section Pointwise

variable {Ω : Type*}

/-- Under full-bankroll wagering (`F = 1`) when the first `N` outcomes lie in `{1, -1}`,
`kellyWealth W₀ 1 Z N ω = W₀ * 2 ^ winCount Z N ω * 0 ^ lossCount Z N ω`. -/
theorem kellyWealth_one_eq_pow (W₀ : ℝ) {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    kellyWealth W₀ 1 Z N ω = W₀ * 2 ^ winCount Z N ω * 0 ^ lossCount Z N ω := by
  rw [kellyWealth_eq_pow_winCount_lossCount W₀ 1 hZ]
  norm_num

/-- Under full-bankroll wagering (`F = 1`), if no losses occur in the first `N` `{1, -1}` trials,
wealth doubles at each step to `W₀ * 2 ^ N`. -/
theorem kellyWealth_one_of_lossCount_eq_zero (W₀ : ℝ) {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) (h0 : lossCount Z N ω = 0) :
    kellyWealth W₀ 1 Z N ω = W₀ * 2 ^ N := by
  have hwin : winCount Z N ω = N := by
    have hpart := winCount_add_lossCount_eq hZ
    omega
  rw [kellyWealth_one_eq_pow W₀ hZ, h0, hwin, pow_zero, mul_one]

/-- Under full-bankroll wagering (`F = 1`), if at least one loss occurs in the first `N` `{1, -1}`
trials, wealth vanishes (`kellyWealth W₀ 1 Z N ω = 0`). -/
theorem kellyWealth_one_of_lossCount_ne_zero (W₀ : ℝ) {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) (hne : lossCount Z N ω ≠ 0) :
    kellyWealth W₀ 1 Z N ω = 0 := by
  rw [kellyWealth_one_eq_pow W₀ hZ, zero_pow hne, mul_zero]

/-- For nonzero initial wealth `W₀ ≠ 0` and `{1, -1}` outcomes, full-bankroll wealth after `N`
trials vanishes if and only if at least one loss has occurred (`lossCount Z N ω ≠ 0`). -/
theorem kellyWealth_one_eq_zero_iff {W₀ : ℝ} (hW₀ : W₀ ≠ 0) {Z : ℕ → Ω → ℝ} {N : ℕ} {ω : Ω}
    (hZ : ∀ i < N, Z i ω = 1 ∨ Z i ω = -1) :
    kellyWealth W₀ 1 Z N ω = 0 ↔ lossCount Z N ω ≠ 0 := by
  rcases eq_or_ne (lossCount Z N ω) 0 with h0 | hne
  · rw [kellyWealth_one_of_lossCount_eq_zero W₀ hZ h0]
    exact ⟨fun h ↦ False.elim (mul_ne_zero hW₀ (pow_ne_zero N two_ne_zero) h),
      fun h ↦ False.elim (h h0)⟩
  · exact ⟨fun _ ↦ hne, fun _ ↦ kellyWealth_one_of_lossCount_ne_zero W₀ hZ hne⟩

end Pointwise

section MeasureAndRuin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ} {p : unitInterval}

/-- The probability of observing zero losses in `N` independent `{1, -1}` trials with win
probability `p` equals `p ^ N`. -/
theorem measureReal_lossCount_eq_zero (hindep : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P) (N : ℕ) :
    P.real {ω | lossCount Z N ω = 0} = (p : ℝ) ^ N := by
  rw [measureReal_lossCount_eq hindep hZ N 0]
  simp

/-- Almost-everywhere dichotomy for full-bankroll wealth: after `N` trials, `W(N)` equals
`W₀ * 2 ^ N` when `lossCount Z N ω = 0` and `0` otherwise. -/
theorem ae_kellyWealth_one_eq (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (W₀ : ℝ) (N : ℕ) :
    kellyWealth W₀ 1 Z N =ᵐ[P] fun ω ↦ if lossCount Z N ω = 0 then W₀ * 2 ^ N else 0 := by
  filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
  by_cases h0 : lossCount Z N ω = 0
  · simp [h0, kellyWealth_one_of_lossCount_eq_zero W₀ hω h0]
  · simp [h0, kellyWealth_one_of_lossCount_ne_zero W₀ hω h0]

/-- For nonzero initial wealth `W₀ ≠ 0`, the probability of complete bankroll ruin after `N`
full-bankroll trials is `1 - p ^ N`. -/
theorem measureReal_kellyWealth_one_eq_zero {W₀ : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : W₀ ≠ 0) (N : ℕ) :
    P.real {ω | kellyWealth W₀ 1 Z N ω = 0} = 1 - (p : ℝ) ^ N := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae : ({ω | kellyWealth W₀ 1 Z N ω = 0} : Set Ω) =ᵐ[P] {ω | lossCount Z N ω = 0}ᶜ := by
    filter_upwards [ae_forall_lt_eq_one_or_neg_one hZ N] with ω hω
    exact kellyWealth_one_eq_zero_iff hW₀ hω
  have hnull : NullMeasurableSet {ω | lossCount Z N ω = 0} P :=
    (hasLaw_lossCount hindep hZ N).aemeasurable.nullMeasurable (measurableSet_singleton 0)
  rw [measureReal_congr hae, probReal_compl_eq_one_sub₀ hnull,
    measureReal_lossCount_eq_zero hindep hZ N]

/-- Whenever `W₀ ≠ 0` and `p < 1`, the ruin probability `P.real {ω | kellyWealth W₀ 1 Z N ω = 0}`
under full-bankroll wagering converges to `1` as `N → ∞`. -/
theorem tendsto_measureReal_kellyWealth_one_eq_zero {W₀ : ℝ}
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (hW₀ : W₀ ≠ 0) (hp1 : (p : ℝ) < 1) :
    Tendsto (fun N ↦ P.real {ω | kellyWealth W₀ 1 Z N ω = 0}) atTop (𝓝 1) := by
  simp_rw [measureReal_kellyWealth_one_eq_zero hindep hZ hW₀]
  simpa only [sub_zero] using
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1 hp1)

private lemma kellyWealth_eq_zero_of_le {Ω : Type*} {W₀ F : ℝ} {Z : ℕ → Ω → ℝ} {k N : ℕ} {ω : Ω}
    (hk : kellyWealth W₀ F Z k ω = 0) (hle : k ≤ N) :
    kellyWealth W₀ F Z N ω = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction m with
  | zero => simpa using hk
  | succ d ih => rw [Nat.add_succ, kellyWealth_succ_mul, ih, zero_mul]

/-- Whenever `p < 1`, full-bankroll wealth `kellyWealth W₀ 1 Z N ω` is almost surely eventually
equal to `0`. -/
theorem ae_eventually_kellyWealth_one_eq_zero
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (W₀ : ℝ) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, kellyWealth W₀ 1 Z N ω = 0 := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let S : Set Ω := {ω | ∀ k : ℕ, lossCount Z k ω = 0}
  have hS_real : P.real S = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1 hp1) fun N ↦ ?_
    rw [← measureReal_lossCount_eq_zero hindep hZ N]
    exact measureReal_mono fun ω hω ↦ hω N
  have hS_null : P S = 0 := (measureReal_eq_zero_iff (μ := P)).mp hS_real
  have hae_loss : ∀ᵐ ω ∂P, ∃ k : ℕ, lossCount Z k ω ≠ 0 := by
    rw [ae_iff]
    have heq : {ω : Ω | ¬ ∃ k : ℕ, lossCount Z k ω ≠ 0} = S := by ext ω; simp [S]
    rwa [heq]
  filter_upwards [ae_forall_eq_one_or_neg_one hZ, hae_loss] with ω hω ⟨k, hk⟩
  have hWk : kellyWealth W₀ 1 Z k ω = 0 :=
    kellyWealth_one_of_lossCount_ne_zero W₀ (fun i _ ↦ hω i) hk
  exact eventually_atTop.mpr ⟨k, fun N hle ↦ kellyWealth_eq_zero_of_le hWk hle⟩

/-- Whenever `p < 1`, full-bankroll wealth `kellyWealth W₀ 1 Z N ω` converges almost surely to `0`
as `N → ∞`. -/
theorem ae_tendsto_kellyWealth_one_zero
    (hindep : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), p) P)
    (W₀ : ℝ) (hp1 : (p : ℝ) < 1) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ kellyWealth W₀ 1 Z N ω) atTop (𝓝 0) := by
  filter_upwards [ae_eventually_kellyWealth_one_eq_zero hindep hZ W₀ hp1] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun _ h ↦ h.symm)

end MeasureAndRuin

section DeterministicWin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ}

private lemma ae_forall_eq_one_of_hasLaw_one
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), 1) P) :
    ∀ᵐ ω ∂P, ∀ i, Z i ω = 1 := by
  rw [ae_all_iff]
  intro i
  let _ : IsProbabilityMeasure P := (hZ i).isProbabilityMeasure
  have hneg_real : P.real {ω | Z i ω = -1} = 0 := by
    rw [measureReal_eq_neg_one_of_hasLaw_bernoulli_pm_one (hZ i)]
    simp
  have hneg_zero : P {ω | Z i ω = -1} = 0 := (measureReal_eq_zero_iff (μ := P)).mp hneg_real
  have hnot_neg : ∀ᵐ ω ∂P, Z i ω ≠ -1 := by
    rw [ae_iff]
    have heq : {ω : Ω | ¬ Z i ω ≠ -1} = {ω | Z i ω = -1} := by ext ω; simp
    rwa [heq]
  filter_upwards [ae_eq_one_or_neg_one_of_hasLaw_bernoulli_pm_one (hZ i), hnot_neg]
    with ω h12 hne
  exact h12.resolve_right hne

/-- At deterministic win probability `p = 1`, full-bankroll wealth `kellyWealth W₀ 1 Z N ω`
almost surely equals `W₀ * 2 ^ N` for every `N : ℕ`. -/
theorem ae_kellyWealth_one_det
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), 1) P) (W₀ : ℝ) :
    ∀ᵐ ω ∂P, ∀ N, kellyWealth W₀ 1 Z N ω = W₀ * 2 ^ N := by
  filter_upwards [ae_forall_eq_one_of_hasLaw_one hZ] with ω hω N
  rw [kellyWealth_eq_mul_prod]
  have hprod : ∏ i ∈ Finset.range N, (1 + 1 * Z i ω) = (2 : ℝ) ^ N := by
    calc
      ∏ i ∈ Finset.range N, (1 + 1 * Z i ω)
        = ∏ _i ∈ Finset.range N, (2 : ℝ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [hω i]
          norm_num
      _ = (2 : ℝ) ^ N := by simp
  rw [hprod]

/-- Exponential representation `kellyWealth W₀ 1 Z N ω = W₀ * exp (N * log 2)` almost surely for
all `N : ℕ` when `p = 1` and `F = 1`. -/
theorem ae_kellyWealth_one_det_exp
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), 1) P) (W₀ : ℝ) :
    ∀ᵐ ω ∂P, ∀ N, kellyWealth W₀ 1 Z N ω = W₀ * Real.exp ((N : ℝ) * Real.log 2) := by
  filter_upwards [ae_kellyWealth_one_det hZ W₀] with ω hω N
  rw [hω N, mul_comm (N : ℝ) (Real.log 2), ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast]

/-- At deterministic win probability `p = 1` with `W₀ ≠ 0`, the probability of bankroll ruin at
trial `N` under full-bankroll wagering (`F = 1`) vanishes. -/
theorem measureReal_kellyWealth_one_eq_zero_of_one {W₀ : ℝ}
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), 1) P) (hW₀ : W₀ ≠ 0) (N : ℕ) :
    P.real {ω | kellyWealth W₀ 1 Z N ω = 0} = 0 := by
  refine measureReal_eq_zero_of_ae_not ?_
  filter_upwards [ae_kellyWealth_one_det hZ W₀] with ω hω
  change kellyWealth W₀ 1 Z N ω ≠ 0
  rw [hω N]
  exact mul_ne_zero hW₀ (pow_ne_zero N two_ne_zero)

/-- At deterministic win probability `p = 1` with `W₀ ≠ 0`, the full-bankroll ruin probability
sequence converges to `0` as `N → ∞`. -/
theorem tendsto_measureReal_kellyWealth_one_eq_zero_of_one {W₀ : ℝ}
    (hZ : ∀ i, HasLaw (Z i) Ber((1 : ℝ), (-1 : ℝ), 1) P) (hW₀ : W₀ ≠ 0) :
    Tendsto (fun N ↦ P.real {ω | kellyWealth W₀ 1 Z N ω = 0}) atTop (𝓝 0) := by
  simp_rw [measureReal_kellyWealth_one_eq_zero_of_one hZ hW₀]
  exact tendsto_const_nhds

end DeterministicWin

end FullBankroll

end Papers.arxiv_2502_16859
