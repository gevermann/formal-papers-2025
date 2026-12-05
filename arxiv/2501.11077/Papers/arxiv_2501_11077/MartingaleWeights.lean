module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiffany Y. Y. Lo, Gesine Reinert, Ruihua
   Zhang, "Isolated vertices in two duplication-divergence models with edge deletion",
   arXiv:2501.11077 (v1), https://arxiv.org/abs/2501.11077. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2501_11077.GammaAsymptotics

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Martingale.Convergence

/-!
# Integrating Weights, Doob Decomposition, and Martingale Second-Moment Estimates

This module constructs the deterministic integrating weights, weighted martingale-difference sums,
and predictable drift sums associated with one-step linearized conditional-expectation recursions,
proving the Doob telescoping identity, `L²` orthogonality of weighted martingale increments,
Markov–Chebyshev tail bounds, and almost-sure convergence of inverse-weighted martingale sums
(`arXiv:2501.11077v1`, under standard Lean axioms).

## Main declarations

- Integrating weights and deterministic telescoping identities:
  `Papers.«arxiv-2501.11077».weakBMWeight`, `Papers.«arxiv-2501.11077».weakBMWeight_def`,
  `Papers.«arxiv-2501.11077».weakBMWeight_of_le`, `Papers.«arxiv-2501.11077».one_le_weakBMWeight`,
  `Papers.«arxiv-2501.11077».weakBMWeight_pos`, `Papers.«arxiv-2501.11077».weakBMWeight_mono`,
  `Papers.«arxiv-2501.11077».weakBMWeight_mul_one_sub_div`,
  `Papers.«arxiv-2501.11077».mul_sum_weakBMWeight_eq`,
  `Papers.«arxiv-2501.11077».sum_weakBMWeight_div_eq`,
  `Papers.«arxiv-2501.11077».tendsto_mul_weakBMWeight_atTop`,
  `Papers.«arxiv-2501.11077».tendsto_sum_weakBMWeight_div`,
  `Papers.«arxiv-2501.11077».inv_le_inv_log_two_mul_weakBMBeta`,
  `Papers.«arxiv-2501.11077».inv_le_rpow_neg_weakBMAlpha`.
- Doob decomposition, `L²` Pythagorean identity, and tail/convergence estimates:
  `Papers.«arxiv-2501.11077».weakBMDiff`, `Papers.«arxiv-2501.11077».weakBMWeightedSum`,
  `Papers.«arxiv-2501.11077».weakBMDrift`,
  `Papers.«arxiv-2501.11077».mul_eq_add_weakBMWeightedSum_add_weakBMDrift`,
  `Papers.«arxiv-2501.11077».integral_sq_weakBMWeightedSum_eq`,
  `Papers.«arxiv-2501.11077».measureReal_ge_abs_le_integral_sq_div`,
  `Papers.«arxiv-2501.11077».measureReal_ge_le_integral_sq_div`,
  `Papers.«arxiv-2501.11077».memLp_two_of_bot_of_integrable_sq_sub`,
  `Papers.«arxiv-2501.11077».measureReal_ge_abs_weakBMWeightedSum_le`,
  `Papers.«arxiv-2501.11077».ae_exists_tendsto_inv_weakBMWeightedSum`.

## Source correspondence

- Section `\label{sec:backhausz}`, Lemma `\label{lemma:weakBM}`, Equations `\label{cm}`,
  `\label{sc}`, `\label{eq:dm}`, `\label{eq:markov}` (`arxiv_main.tex`, lines 612–728):
  `weakBMWeight`, `mul_sum_weakBMWeight_eq`, `sum_weakBMWeight_div_eq`,
  `mul_eq_add_weakBMWeightedSum_add_weakBMDrift`, `integral_sq_weakBMWeightedSum_eq`, and
  `measureReal_ge_abs_weakBMWeightedSum_le`.
- Theorem `\label{thm: pq1case}` and `[Backhausz & Móri 2014, Lemma 1]` (`arxiv_main.tex`,
  lines 603–610, 854–893): `tendsto_sum_weakBMWeight_div` and
  `ae_exists_tendsto_inv_weakBMWeightedSum`.

-/

public section

namespace Papers.arxiv_2501_11077

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

/-! ### Integrating weights and deterministic telescoping identities -/

section ScalingWeights

/-- Integrating factor `c_m = ∏_{i = m₁ + 1}^m (1 - u / (i - 1))⁻¹` converting the one-step
linearized recursion with drift `1 - u / (i - 1)` into a telescoping martingale-plus-drift sum. -/
noncomputable def weakBMWeight (m₁ : ℕ) (u : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc (m₁ + 1) m, (1 - u / ((i : ℝ) - 1))⁻¹

lemma weakBMWeight_def (m₁ : ℕ) (u : ℝ) (m : ℕ) :
    weakBMWeight m₁ u m = ∏ i ∈ Finset.Icc (m₁ + 1) m, (1 - u / ((i : ℝ) - 1))⁻¹ := by
  rfl

/-- For `m ≤ m₁`, the empty product `weakBMWeight m₁ u m` equals `1`. -/
theorem weakBMWeight_of_le {m₁ m : ℕ} {u : ℝ} (hm : m ≤ m₁) :
    weakBMWeight m₁ u m = 1 := by
  simp [weakBMWeight_def, Finset.Icc_eq_empty (by omega : ¬ m₁ + 1 ≤ m)]

private lemma one_sub_div_pos_and_le_one {m₁ i : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁) (hu₀ : 0 ≤ u)
    (hu₁ : u < (m₁ : ℝ)) (hi : m₁ + 1 ≤ i) :
    0 < 1 - u / ((i : ℝ) - 1) ∧ 1 - u / ((i : ℝ) - 1) ≤ 1 := by
  have hm₁_le : (m₁ : ℝ) ≤ (i : ℝ) - 1 := by
    linarith [show (m₁ : ℝ) + 1 ≤ (i : ℝ) by exact_mod_cast hi]
  have hden_pos : 0 < (i : ℝ) - 1 := lt_of_lt_of_le (by positivity) hm₁_le
  have hdiv_lt : u / ((i : ℝ) - 1) < 1 := (div_lt_one hden_pos).mpr (lt_of_lt_of_le hu₁ hm₁_le)
  have hdiv_nn : 0 ≤ u / ((i : ℝ) - 1) := div_nonneg hu₀ hden_pos.le
  exact ⟨by linarith, by linarith⟩

/-- When `1 ≤ m₁` and `0 ≤ u < m₁`, the integrating weight satisfies `1 ≤ weakBMWeight m₁ u m`. -/
theorem one_le_weakBMWeight {m₁ : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁) (hu₀ : 0 ≤ u)
    (hu₁ : u < (m₁ : ℝ)) (m : ℕ) :
    1 ≤ weakBMWeight m₁ u m := by
  rw [weakBMWeight_def]
  refine Finset.prod_induction _ (fun x ↦ 1 ≤ x)
    (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun i hi ↦ ?_
  obtain ⟨hpos, hle⟩ := one_sub_div_pos_and_le_one hm₁ hu₀ hu₁ (Finset.mem_Icc.mp hi).1
  exact (one_le_inv₀ hpos).mpr hle

/-- When `1 ≤ m₁` and `0 ≤ u < m₁`, every integrating weight `weakBMWeight m₁ u m` is strictly
positive. -/
theorem weakBMWeight_pos {m₁ : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁) (hu₀ : 0 ≤ u)
    (hu₁ : u < (m₁ : ℝ)) (m : ℕ) :
    0 < weakBMWeight m₁ u m :=
  lt_of_lt_of_le zero_lt_one (one_le_weakBMWeight hm₁ hu₀ hu₁ m)

/-- When `1 ≤ m₁` and `0 ≤ u < m₁`, the sequence `weakBMWeight m₁ u` is monotone. -/
theorem weakBMWeight_mono {m₁ : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁) (hu₀ : 0 ≤ u)
    (hu₁ : u < (m₁ : ℝ)) :
    Monotone (weakBMWeight m₁ u) := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rcases lt_or_ge k m₁ with hlt | hge
    · rw [weakBMWeight_of_le (m := k) (by omega)] at ih
      rwa [weakBMWeight_of_le (m := k + 1) (by omega)]
    · have hIcc : Finset.Icc (m₁ + 1) (k + 1) = insert (k + 1) (Finset.Icc (m₁ + 1) k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc (m₁ + 1) k := by simp only [Finset.mem_Icc]; omega
      obtain ⟨hpos, hle⟩ := one_sub_div_pos_and_le_one hm₁ hu₀ hu₁ (by omega : m₁ + 1 ≤ k + 1)
      have hfac : 1 ≤ (1 - u / (((k + 1 : ℕ) : ℝ) - 1))⁻¹ := (one_le_inv₀ hpos).mpr hle
      have hck_nn : 0 ≤ weakBMWeight m₁ u k := (weakBMWeight_pos hm₁ hu₀ hu₁ k).le
      have hstep : weakBMWeight m₁ u k ≤ weakBMWeight m₁ u (k + 1) := by
        simp only [weakBMWeight_def, hIcc, Finset.prod_insert hnot]
        exact le_mul_of_one_le_left hck_nn hfac
      exact ih.trans hstep

/-- Step recurrence `c_i * (1 - u / (i - 1)) = c_{i - 1}` for `weakBMWeight m₁ u` when
`m₁ + 1 ≤ i`. -/
theorem weakBMWeight_mul_one_sub_div {m₁ i : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁)
    (hu₁ : u < (m₁ : ℝ)) (hi : m₁ + 1 ≤ i) :
    weakBMWeight m₁ u i * (1 - u / ((i : ℝ) - 1)) = weakBMWeight m₁ u (i - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hIcc : Finset.Icc (m₁ + 1) (k + 1) = insert (k + 1) (Finset.Icc (m₁ + 1) k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : k + 1 ∉ Finset.Icc (m₁ + 1) k := by simp only [Finset.mem_Icc]; omega
  have hm₁_le : (m₁ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) - 1 := by
    push_cast; linarith [show (m₁ : ℝ) ≤ k from Nat.cast_le.mpr (by omega)]
  have hden_pos : 0 < ((k + 1 : ℕ) : ℝ) - 1 := lt_of_lt_of_le (by positivity) hm₁_le
  have hfac_ne : 1 - u / (((k + 1 : ℕ) : ℝ) - 1) ≠ 0 := by
    linarith [(div_lt_one hden_pos).mpr (lt_of_lt_of_le hu₁ hm₁_le)]
  simp only [weakBMWeight_def, hIcc, Finset.prod_insert hnot, Nat.add_sub_cancel]
  rw [mul_comm ((1 - u / (((k + 1 : ℕ) : ℝ) - 1))⁻¹), mul_assoc, inv_mul_cancel₀ hfac_ne, mul_one]

/-- Exact summation identity `(u + 1) ∑_{i = m₁ + 1}^m c_i = m c_m - m₁` for `weakBMWeight`. -/
theorem mul_sum_weakBMWeight_eq {m₁ m : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m)
    (hu₁ : u < (m₁ : ℝ)) :
    (u + 1) * ∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i =
      (m : ℝ) * weakBMWeight m₁ u m - (m₁ : ℝ) := by
  have hsum_gamma : ∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i =
      (Real.Gamma ((m₁ : ℝ) - u) / Real.Gamma m₁) *
        ∑ i ∈ Finset.Icc (m₁ + 1) m, Real.Gamma i / Real.Gamma ((i : ℝ) - u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [weakBMWeight_def, prod_one_sub_div_inv_eq_gamma hm₁ (by omega) hu₁]; ring
  rw [hsum_gamma, ← mul_assoc, mul_comm (u + 1), mul_assoc, sum_gamma_div_gamma_sub hm hu₁]
  have hm₁_pos : (0 : ℝ) < m₁ := by positivity
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hm₁_pos (Nat.cast_le.mpr hm)
  have hm₁u_pos : 0 < (m₁ : ℝ) - u := by linarith
  rw [Real.Gamma_add_one hm_pos.ne', Real.Gamma_add_one hm₁_pos.ne',
    weakBMWeight_def, prod_one_sub_div_inv_eq_gamma hm₁ hm hu₁]
  have hGm₁_ne : Real.Gamma (m₁ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hm₁_pos).ne'
  have hGm₁u_ne : Real.Gamma ((m₁ : ℝ) - u) ≠ 0 := (Real.Gamma_pos_of_pos hm₁u_pos).ne'
  have hGmu_ne : Real.Gamma ((m : ℝ) - u) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [show (m₁ : ℝ) ≤ m from Nat.cast_le.mpr hm])).ne'
  field_simp

/-- Normalized summation identity `(∑_{i = m₁ + 1}^m c_i) / (m c_m) =
1 / (u + 1) - m₁ / ((u + 1) m c_m)`. -/
theorem sum_weakBMWeight_div_eq {m₁ m : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m)
    (hu₀ : 0 ≤ u) (hu₁ : u < (m₁ : ℝ)) :
    (∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i) / ((m : ℝ) * weakBMWeight m₁ u m) =
      1 / (u + 1) - (m₁ : ℝ) / ((u + 1) * (m : ℝ) * weakBMWeight m₁ u m) := by
  have hu_pos : 0 < u + 1 := by linarith
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.cast_le.mpr hm)
  have hc_pos : 0 < weakBMWeight m₁ u m := weakBMWeight_pos hm₁ hu₀ hu₁ m
  have hsum_eq : ∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i =
      ((m : ℝ) * weakBMWeight m₁ u m - (m₁ : ℝ)) / (u + 1) := by
    rw [eq_div_iff hu_pos.ne']; linarith [mul_sum_weakBMWeight_eq hm₁ hm hu₁]
  rw [hsum_eq]
  have hu_ne : u + 1 ≠ 0 := hu_pos.ne'
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hc_ne : weakBMWeight m₁ u m ≠ 0 := hc_pos.ne'
  field_simp

/-- Divergence `m * weakBMWeight m₁ u m → +∞` as `m → ∞` when `1 ≤ m₁` and `0 ≤ u < m₁`. -/
theorem tendsto_mul_weakBMWeight_atTop {m₁ : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁) (hu₀ : 0 ≤ u)
    (hu₁ : u < (m₁ : ℝ)) :
    Tendsto (fun m : ℕ ↦ (m : ℝ) * weakBMWeight m₁ u m) atTop atTop :=
  tendsto_atTop_mono
    (fun m ↦ le_mul_of_one_le_right m.cast_nonneg (one_le_weakBMWeight hm₁ hu₀ hu₁ m))
    tendsto_natCast_atTop_atTop

/-- Asymptotic limit `(∑_{i = m₁ + 1}^m c_i) / (m c_m) → 1 / (u + 1)` as `m → ∞`. -/
theorem tendsto_sum_weakBMWeight_div {m₁ : ℕ} {u : ℝ} (hm₁ : 1 ≤ m₁) (hu₀ : 0 ≤ u)
    (hu₁ : u < (m₁ : ℝ)) :
    Tendsto (fun m : ℕ ↦
        (∑ i ∈ Finset.Icc (m₁ + 1) m, weakBMWeight m₁ u i) / ((m : ℝ) * weakBMWeight m₁ u m))
      atTop (𝓝 (1 / (u + 1))) := by
  have herr : Tendsto
      (fun m : ℕ ↦ (m₁ : ℝ) / ((u + 1) * ((m : ℝ) * weakBMWeight m₁ u m))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by linarith) (tendsto_mul_weakBMWeight_atTop hm₁ hu₀ hu₁))
  have hdiff : Tendsto
      (fun m : ℕ ↦ 1 / (u + 1) - (m₁ : ℝ) / ((u + 1) * ((m : ℝ) * weakBMWeight m₁ u m)))
      atTop (𝓝 (1 / (u + 1) - 0)) := tendsto_const_nhds.sub herr
  rw [sub_zero] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [eventually_ge_atTop m₁] with m hm
  rw [sum_weakBMWeight_div_eq hm₁ hm hu₀ hu₁, mul_assoc]

/-- For `2 ≤ m` and any `δ : ℝ`, `m⁻¹ ≤ (log 2)⁻¹ * weakBMBeta m δ`. -/
theorem inv_le_inv_log_two_mul_weakBMBeta {m : ℕ} (hm : 2 ≤ m) (δ : ℝ) :
    (m : ℝ)⁻¹ ≤ (Real.log 2)⁻¹ * weakBMBeta m δ := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hone_le_inv_log2 : 1 ≤ (Real.log 2)⁻¹ :=
    (one_le_inv₀ hlog2_pos).mpr (by linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)])
  rw [weakBMBeta_def]
  split_ifs with hlt heq
  · have hrpow : (m : ℝ)⁻¹ ≤ (m : ℝ) ^ (-δ / 2) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    exact hrpow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hm_pos.le _) hone_le_inv_log2)
  · have hratio : 1 ≤ (Real.log 2)⁻¹ * Real.log (m : ℝ) :=
      (le_inv_mul_iff₀ hlog2_pos).mpr (by linarith [Real.log_le_log two_pos hm2])
    calc
      (m : ℝ)⁻¹ = (m : ℝ)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (m : ℝ)⁻¹ * ((Real.log 2)⁻¹ * Real.log (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hm_pos.le)
      _ = (Real.log 2)⁻¹ * ((m : ℝ)⁻¹ * Real.log (m : ℝ)) := by ring
  · exact le_mul_of_one_le_left (inv_nonneg.mpr hm_pos.le) hone_le_inv_log2

/-- For `1 ≤ m` and any `δ : ℝ`, `m⁻¹ ≤ m^{-weakBMAlpha δ}`. -/
theorem inv_le_rpow_neg_weakBMAlpha {m : ℕ} (hm : 1 ≤ m) (δ : ℝ) :
    (m : ℝ)⁻¹ ≤ (m : ℝ) ^ (-weakBMAlpha δ) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hm)
    (by linarith [weakBMAlpha_le_half δ])

end ScalingWeights

/-! ### Martingale differences, Doob decomposition, and `L²` Pythagorean estimates -/

section MartingaleEstimates

/-- Martingale difference increment `ξ i ω - μ[ξ i | ℱ (i - 1)] ω` at step `i`. -/
noncomputable def weakBMDiff {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  ξ i ω - μ[ξ i | ℱ (i - 1)] ω

lemma weakBMDiff_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (i : ℕ) :
    weakBMDiff μ ℱ ξ i = fun ω ↦ ξ i ω - μ[ξ i | ℱ (i - 1)] ω := by
  rfl

lemma weakBMDiff_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    weakBMDiff μ ℱ ξ i ω = ξ i ω - μ[ξ i | ℱ (i - 1)] ω := by
  rfl

/-- Deterministically weighted martingale-difference sum
`∑_{i = m₁ + 1}^m w_i (ξ_i - E[ξ_i | ℱ_{i - 1}])`. -/
noncomputable def weakBMWeightedSum {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (m₁ : ℕ) (w : ℕ → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc (m₁ + 1) m, w i * weakBMDiff μ ℱ ξ i ω

lemma weakBMWeightedSum_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (m₁ : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    weakBMWeightedSum μ ℱ ξ m₁ w m =
      fun ω ↦ ∑ i ∈ Finset.Icc (m₁ + 1) m, w i * weakBMDiff μ ℱ ξ i ω := by
  rfl

@[simp]
theorem weakBMWeightedSum_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (m₁ : ℕ) (w : ℕ → ℝ) (m : ℕ) (ω : Ω) :
    weakBMWeightedSum μ ℱ ξ m₁ w m ω =
      ∑ i ∈ Finset.Icc (m₁ + 1) m, w i * weakBMDiff μ ℱ ξ i ω := by
  rfl

/-- Predictable telescoping drift sum
`∑_{i = m₁ + 1}^m (c_i E[ξ_i | ℱ_{i - 1}] - c_{i - 1} ξ_{i - 1})`. -/
noncomputable def weakBMDrift {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (m₁ : ℕ) (c : ℕ → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.Icc (m₁ + 1) m, (c i * μ[ξ i | ℱ (i - 1)] ω - c (i - 1) * ξ (i - 1) ω)

lemma weakBMDrift_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (m₁ : ℕ) (c : ℕ → ℝ) (m : ℕ) :
    weakBMDrift μ ℱ ξ m₁ c m =
      fun ω ↦ ∑ i ∈ Finset.Icc (m₁ + 1) m,
        (c i * μ[ξ i | ℱ (i - 1)] ω - c (i - 1) * ξ (i - 1) ω) := by
  rfl

@[simp]
theorem weakBMDrift_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) (m₁ : ℕ) (c : ℕ → ℝ) (m : ℕ) (ω : Ω) :
    weakBMDrift μ ℱ ξ m₁ c m ω =
      ∑ i ∈ Finset.Icc (m₁ + 1) m, (c i * μ[ξ i | ℱ (i - 1)] ω - c (i - 1) * ξ (i - 1) ω) := by
  rfl

private lemma sum_Icc_sub_pred_eq (f : ℕ → ℝ) {m₁ m : ℕ} (hm : m₁ ≤ m) :
    ∑ i ∈ Finset.Icc (m₁ + 1) m, (f i - f (i - 1)) = f m - f m₁ := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have hIcc : Finset.Icc (m₁ + 1) (n + 1) = insert (n + 1) (Finset.Icc (m₁ + 1) n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc (m₁ + 1) n := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel, ih]; ring

/-- Pointwise Doob decomposition identity `c_m ξ_m = ξ_{m₁} + M_m + A_m` when `c_{m₁} = 1` and
`m₁ ≤ m`. -/
theorem mul_eq_add_weakBMWeightedSum_add_weakBMDrift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (ξ : ℕ → Ω → ℝ) {m₁ m : ℕ} {c : ℕ → ℝ}
    (hm : m₁ ≤ m) (hc_init : c m₁ = 1) (ω : Ω) :
    c m * ξ m ω =
      ξ m₁ ω + weakBMWeightedSum μ ℱ ξ m₁ c m ω + weakBMDrift μ ℱ ξ m₁ c m ω := by
  have htel := sum_Icc_sub_pred_eq (fun i ↦ c i * ξ i ω) hm
  rw [hc_init, one_mul] at htel
  have hsplit : ∑ i ∈ Finset.Icc (m₁ + 1) m, (c i * ξ i ω - c (i - 1) * ξ (i - 1) ω) =
      weakBMWeightedSum μ ℱ ξ m₁ c m ω + weakBMDrift μ ℱ ξ m₁ c m ω := by
    simp only [weakBMWeightedSum_apply, weakBMDrift_apply, weakBMDiff_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma stronglyMeasurable_weakBMDiff {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} (hξ_adapt : StronglyAdapted ℱ ξ) (i : ℕ) :
    StronglyMeasurable[ℱ i] (weakBMDiff μ ℱ ξ i) :=
  (hξ_adapt i).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.sub_le i 1)))

private lemma integrable_weakBMDiff {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m₀ i : ℕ}
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ) (hi : m₀ ≤ i) :
    Integrable (weakBMDiff μ ℱ ξ i) μ :=
  (hξ_int i hi).sub integrable_condExp

private lemma condExp_weakBMDiff_ae_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m₀ i : ℕ}
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ) (hi : m₀ ≤ i) :
    μ[weakBMDiff μ ℱ ξ i | ℱ (i - 1)] =ᵐ[μ] 0 := by
  have hsub := condExp_sub (hξ_int i hi)
    (integrable_condExp (f := ξ i) (m := ℱ (i - 1))) (ℱ (i - 1))
  have hidem : μ[μ[ξ i | ℱ (i - 1)] | ℱ (i - 1)] = μ[ξ i | ℱ (i - 1)] :=
    condExp_of_stronglyMeasurable (ℱ.le (i - 1)) stronglyMeasurable_condExp integrable_condExp
  filter_upwards [hsub] with ω hω
  change μ[ξ i - μ[ξ i | ℱ (i - 1)] | ℱ (i - 1)] ω = 0
  rw [hω, Pi.sub_apply, hidem, sub_self]

private lemma weakBMDiff_ae_eq_sub_condExp_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m₀ i : ℕ}
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ)
    (hi : m₀ + 1 ≤ i) :
    weakBMDiff μ ℱ ξ i =ᵐ[μ]
      fun ω ↦ (ξ i ω - ξ (i - 1) ω) - μ[fun ω' ↦ ξ i ω' - ξ (i - 1) ω' | ℱ (i - 1)] ω := by
  have hi0 : m₀ ≤ i := by omega
  have hi1 : m₀ ≤ i - 1 := by omega
  have hsub := condExp_sub (hξ_int i hi0) (hξ_int (i - 1) hi1) (ℱ (i - 1))
  have hmeas : μ[ξ (i - 1) | ℱ (i - 1)] = ξ (i - 1) :=
    condExp_of_stronglyMeasurable (ℱ.le (i - 1)) (hξ_adapt (i - 1)) (hξ_int (i - 1) hi1)
  filter_upwards [hsub] with ω hω
  change ξ i ω - μ[ξ i | ℱ (i - 1)] ω =
    (ξ i ω - ξ (i - 1) ω) - μ[ξ i - ξ (i - 1) | ℱ (i - 1)] ω
  rw [hω, Pi.sub_apply, hmeas]; ring

private lemma memLp_two_and_integral_sq_sub_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ) {Δ : Ω → ℝ} (hΔ : MemLp Δ 2 μ) :
    MemLp (fun ω ↦ Δ ω - μ[Δ | m] ω) 2 μ ∧
      ∫ ω, (Δ ω - μ[Δ | m] ω) ^ 2 ∂μ ≤ ∫ ω, (Δ ω) ^ 2 ∂μ := by
  let f : Ω →₂[μ] ℝ := hΔ.toLp Δ
  let g : Ω →₂[μ] ℝ := (condExpL2 ℝ ℝ hm f : Ω →₂[μ] ℝ)
  have hg_ae : (g : Ω → ℝ) =ᵐ[μ] μ[Δ | m] := hΔ.condExpL2_ae_eq_condExp hm
  have hfg_ae : (⇑(f - g) : Ω → ℝ) =ᵐ[μ] fun ω ↦ Δ ω - μ[Δ | m] ω := by
    filter_upwards [Lp.coeFn_sub f g, hΔ.coeFn_toLp, hg_ae] with ω h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hmem : MemLp (fun ω ↦ Δ ω - μ[Δ | m] ω) 2 μ := (Lp.memLp (f - g)).ae_eq hfg_ae
  have horth : inner ℝ f g = ‖g‖ ^ 2 := by
    have h1 := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm f g (aestronglyMeasurable_condExpL2 hm f)
    change inner ℝ g g = inner ℝ f g at h1
    rw [← h1, real_inner_self_eq_norm_sq g]
  have hnorm_le : ‖f - g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sub_sq_real, horth]; nlinarith [sq_nonneg ‖g‖]
  have hf_sq : ‖f‖ ^ 2 = ∫ ω, (Δ ω) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq f, L2.inner_def (𝕜 := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [hΔ.coeFn_toLp] with ω hω
    change (f : Ω → ℝ) ω * (f : Ω → ℝ) ω = (Δ ω) ^ 2
    dsimp only [f]; rw [hω, sq]
  have hfg_sq : ‖f - g‖ ^ 2 = ∫ ω, (Δ ω - μ[Δ | m] ω) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq (f - g), L2.inner_def (𝕜 := ℝ)]
    refine integral_congr_ae ?_
    filter_upwards [hfg_ae] with ω hω
    change (⇑(f - g) : Ω → ℝ) ω * (⇑(f - g) : Ω → ℝ) ω = (Δ ω - μ[Δ | m] ω) ^ 2
    rw [hω, sq]
  exact ⟨hmem, by linarith⟩

private lemma memLp_two_and_integral_sq_weakBMDiff_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m₀ i : ℕ}
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ)
    (hsq_int : ∀ m ≥ m₀ + 1, Integrable (fun ω ↦ (ξ m ω - ξ (m - 1) ω) ^ 2) μ)
    (hi : m₀ + 1 ≤ i) :
    MemLp (weakBMDiff μ ℱ ξ i) 2 μ ∧
      ∫ ω, (weakBMDiff μ ℱ ξ i ω) ^ 2 ∂μ ≤ ∫ ω, (ξ i ω - ξ (i - 1) ω) ^ 2 ∂μ := by
  have hΔ_meas : AEStronglyMeasurable (fun ω ↦ ξ i ω - ξ (i - 1) ω) μ :=
    (((hξ_adapt i).mono (ℱ.le i)).sub
      ((hξ_adapt (i - 1)).mono (ℱ.le (i - 1)))).aestronglyMeasurable
  have hΔ_L2 : MemLp (fun ω ↦ ξ i ω - ξ (i - 1) ω) 2 μ :=
    (memLp_two_iff_integrable_sq hΔ_meas).mpr (hsq_int i hi)
  obtain ⟨hmem, hle⟩ := memLp_two_and_integral_sq_sub_condExp_le (ℱ.le (i - 1)) hΔ_L2
  have hae := weakBMDiff_ae_eq_sub_condExp_sub hξ_adapt hξ_int hi
  refine ⟨hmem.ae_eq hae.symm, ?_⟩
  have hint_eq : ∫ ω, (weakBMDiff μ ℱ ξ i ω) ^ 2 ∂μ =
      ∫ ω, ((ξ i ω - ξ (i - 1) ω) - μ[fun ω' ↦ ξ i ω' - ξ (i - 1) ω' | ℱ (i - 1)] ω) ^ 2 ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω; rw [hω]
  exact hint_eq.trans_le hle

private lemma stronglyMeasurable_weakBMWeightedSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ}
    (hξ_adapt : StronglyAdapted ℱ ξ) (m₁ : ℕ) (w : ℕ → ℝ) (m : ℕ) :
    StronglyMeasurable[ℱ m] (weakBMWeightedSum μ ℱ ξ m₁ w m) := by
  rw [show weakBMWeightedSum μ ℱ ξ m₁ w m =
      ∑ i ∈ Finset.Icc (m₁ + 1) m, fun ω ↦ w i * weakBMDiff μ ℱ ξ i ω by
    ext ω; simp [weakBMWeightedSum_apply]]
  refine Finset.stronglyMeasurable_sum _ fun i hi ↦ ?_
  exact stronglyMeasurable_const.mul
    ((stronglyMeasurable_weakBMDiff μ hξ_adapt i).mono (ℱ.mono (Finset.mem_Icc.mp hi).2))

private lemma memLp_two_weakBMWeightedSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m₀ m₁ : ℕ}
    (hm₀₁ : m₀ ≤ m₁) (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ)
    (hsq_int : ∀ m ≥ m₀ + 1, Integrable (fun ω ↦ (ξ m ω - ξ (m - 1) ω) ^ 2) μ)
    (w : ℕ → ℝ) (m : ℕ) :
    MemLp (weakBMWeightedSum μ ℱ ξ m₁ w m) 2 μ := by
  rw [show weakBMWeightedSum μ ℱ ξ m₁ w m =
      ∑ i ∈ Finset.Icc (m₁ + 1) m, fun ω ↦ w i * weakBMDiff μ ℱ ξ i ω by
    ext ω; simp [weakBMWeightedSum_apply]]
  refine memLp_finsetSum' _ fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  exact (memLp_two_and_integral_sq_weakBMDiff_le hξ_adapt hξ_int hsq_int (by omega)).1.const_mul
    (w i)

private lemma martingale_weakBMWeightedSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m₀ m₁ : ℕ}
    (hm₀₁ : m₀ ≤ m₁) (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ) (w : ℕ → ℝ) :
    Martingale (weakBMWeightedSum μ ℱ ξ m₁ w) ℱ μ := by
  have hadp : StronglyAdapted ℱ (weakBMWeightedSum μ ℱ ξ m₁ w) :=
    fun m ↦ stronglyMeasurable_weakBMWeightedSum μ hξ_adapt m₁ w m
  have hint : ∀ m, Integrable (weakBMWeightedSum μ ℱ ξ m₁ w m) μ := fun m ↦ by
    rw [show weakBMWeightedSum μ ℱ ξ m₁ w m =
        ∑ i ∈ Finset.Icc (m₁ + 1) m, fun ω ↦ w i * weakBMDiff μ ℱ ξ i ω by
      ext ω; simp [weakBMWeightedSum_apply]]
    refine integrable_finsetSum' _ fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    exact (integrable_weakBMDiff hξ_int (by omega)).const_mul (w i)
  refine martingale_nat hadp hint fun n ↦ ?_
  rcases lt_or_ge n m₁ with hlt | hge
  · have h1 : Finset.Icc (m₁ + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    have h2 : Finset.Icc (m₁ + 1) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    have hz1 : weakBMWeightedSum μ ℱ ξ m₁ w n = 0 := by ext ω; simp [weakBMWeightedSum_apply, h1]
    have hz2 : weakBMWeightedSum μ ℱ ξ m₁ w (n + 1) = 0 := by
      ext ω; simp [weakBMWeightedSum_apply, h2]
    rw [hz1, hz2, condExp_zero]
  · have hIcc : Finset.Icc (m₁ + 1) (n + 1) = insert (n + 1) (Finset.Icc (m₁ + 1) n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc (m₁ + 1) n := by simp only [Finset.mem_Icc]; omega
    have hsucc : weakBMWeightedSum μ ℱ ξ m₁ w (n + 1) =
        weakBMWeightedSum μ ℱ ξ m₁ w n + (w (n + 1)) • weakBMDiff μ ℱ ξ (n + 1) := by
      ext ω
      simp only [weakBMWeightedSum_apply, hIcc, Finset.sum_insert hnot, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hd_int : Integrable (weakBMDiff μ ℱ ξ (n + 1)) μ :=
      integrable_weakBMDiff hξ_int (by omega)
    have hcond_add := condExp_add (hint n) (hd_int.smul (w (n + 1))) (ℱ n)
    have hcond_Sn : μ[weakBMWeightedSum μ ℱ ξ m₁ w n | ℱ n] = weakBMWeightedSum μ ℱ ξ m₁ w n :=
      condExp_of_stronglyMeasurable (ℱ.le n) (hadp n) (hint n)
    have hcond_smul := condExp_smul (μ := μ) (w (n + 1)) (weakBMDiff μ ℱ ξ (n + 1)) (ℱ n)
    have hcond_d : μ[weakBMDiff μ ℱ ξ (n + 1) | ℱ n] =ᵐ[μ] 0 := by
      simpa only [Nat.add_sub_cancel] using
        condExp_weakBMDiff_ae_eq_zero (ℱ := ℱ) hξ_int (i := n + 1) (by omega)
    rw [hsucc]
    filter_upwards [hcond_add, hcond_smul, hcond_d] with ω hadd hsmul hd0
    rw [hadd, Pi.add_apply, hcond_Sn, hsmul, Pi.smul_apply, hd0, Pi.zero_apply, smul_zero,
      add_zero]

/-- Pythagorean `L²` identity `E[M_m^2] = ∑_{i = m₁ + 1}^m w_i^2 E[(ξ_i - E[ξ_i | ℱ_{i - 1}])^2]`
for orthogonal martingale increments. -/
theorem integral_sq_weakBMWeightedSum_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m₀ m₁ : ℕ}
    (hm₀₁ : m₀ ≤ m₁) (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ)
    (hsq_int : ∀ m ≥ m₀ + 1, Integrable (fun ω ↦ (ξ m ω - ξ (m - 1) ω) ^ 2) μ)
    (w : ℕ → ℝ) (m : ℕ) :
    ∫ ω, (weakBMWeightedSum μ ℱ ξ m₁ w m ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.Icc (m₁ + 1) m, (w i) ^ 2 * ∫ ω, (weakBMDiff μ ℱ ξ i ω) ^ 2 ∂μ := by
  rcases lt_or_ge m m₁ with hlt | hge
  · simp [weakBMWeightedSum_apply, Finset.Icc_eq_empty (by omega : ¬ m₁ + 1 ≤ m)]
  · induction m, hge using Nat.le_induction with
    | base => simp [weakBMWeightedSum_apply]
    | succ n hn ih =>
      have hIcc : Finset.Icc (m₁ + 1) (n + 1) = insert (n + 1) (Finset.Icc (m₁ + 1) n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : n + 1 ∉ Finset.Icc (m₁ + 1) n := by simp only [Finset.mem_Icc]; omega
      let S := weakBMWeightedSum μ ℱ ξ m₁ w n
      let D := weakBMDiff μ ℱ ξ (n + 1)
      have hS_meas : StronglyMeasurable[ℱ n] S :=
        stronglyMeasurable_weakBMWeightedSum μ hξ_adapt m₁ w n
      have hS_L2 : MemLp S 2 μ := memLp_two_weakBMWeightedSum hm₀₁ hξ_adapt hξ_int hsq_int w n
      have hD_L2 : MemLp D 2 μ :=
        (memLp_two_and_integral_sq_weakBMDiff_le hξ_adapt hξ_int hsq_int (by omega)).1
      have hS_sq : Integrable (fun ω ↦ (S ω) ^ 2) μ :=
        (memLp_two_iff_integrable_sq hS_L2.aestronglyMeasurable).mp hS_L2
      have hD_sq : Integrable (fun ω ↦ (D ω) ^ 2) μ :=
        (memLp_two_iff_integrable_sq hD_L2.aestronglyMeasurable).mp hD_L2
      have hSD_int : Integrable (S * D) μ := hS_L2.integrable_mul hD_L2
      have hcross_zero : ∫ ω, S ω * D ω ∂μ = 0 := by
        have hpull := condExp_mul_of_stronglyMeasurable_left hS_meas hSD_int
          (integrable_weakBMDiff hξ_int (by omega))
        have hd0 : μ[D | ℱ n] =ᵐ[μ] 0 := by
          simpa only [D, Nat.add_sub_cancel] using
            condExp_weakBMDiff_ae_eq_zero (ℱ := ℱ) hξ_int (i := n + 1) (by omega)
        have hzero : μ[S * D | ℱ n] =ᵐ[μ] 0 := by
          filter_upwards [hpull, hd0] with ω hp hz
          rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
        change ∫ ω, (S * D) ω ∂μ = 0
        rw [← integral_condExp (ℱ.le n), integral_congr_ae hzero]; simp
      have hpt : ∀ ω, (weakBMWeightedSum μ ℱ ξ m₁ w (n + 1) ω) ^ 2 =
          ((S ω) ^ 2 + 2 * w (n + 1) * (S ω * D ω)) + (w (n + 1)) ^ 2 * (D ω) ^ 2 := fun ω ↦ by
        simp only [weakBMWeightedSum_apply, hIcc, Finset.sum_insert hnot, S, D]; ring
      simp_rw [hpt]
      have h2SD : Integrable (fun ω ↦ 2 * w (n + 1) * (S ω * D ω)) μ :=
        hSD_int.const_mul (2 * w (n + 1))
      have hf1 : Integrable (fun ω ↦ (S ω) ^ 2 + 2 * w (n + 1) * (S ω * D ω)) μ := hS_sq.add h2SD
      have hf2 : Integrable (fun ω ↦ (w (n + 1)) ^ 2 * (D ω) ^ 2) μ := hD_sq.const_mul _
      rw [integral_add hf1 hf2, integral_add hS_sq h2SD,
        integral_const_mul, integral_const_mul, hcross_zero, mul_zero, add_zero, ih, hIcc,
        Finset.sum_insert hnot, add_comm]

/-- Second-moment Markov–Chebyshev bound `μ(|f| ≥ d) ≤ E[f^2] / d^2` for `d > 0`. -/
theorem measureReal_ge_abs_le_integral_sq_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) {d : ℝ} (hd : 0 < d) :
    μ.real {ω | d ≤ |f ω|} ≤ (∫ ω, (f ω) ^ 2 ∂μ) / d ^ 2 := by
  have hf_sq : Integrable (fun ω ↦ (f ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hmono : μ.real {ω | d ≤ |f ω|} ≤ μ.real {ω | d ^ 2 ≤ (f ω) ^ 2} :=
    measureReal_mono fun ω hω ↦ by
      change d ^ 2 ≤ (f ω) ^ 2; rw [← sq_abs (f ω)]; exact pow_le_pow_left₀ hd.le hω 2
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ sq_nonneg (f ω)) hf_sq (d ^ 2)
  rw [le_div_iff₀ (sq_pos_of_pos hd), mul_comm]
  exact (mul_le_mul_of_nonneg_left hmono (sq_nonneg d)).trans hmarkov

/-- One-sided second-moment Markov bound `μ(f ≥ d) ≤ E[f^2] / d^2` for `d > 0`. -/
theorem measureReal_ge_le_integral_sq_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ) {d : ℝ} (hd : 0 < d) :
    μ.real {ω | d ≤ f ω} ≤ (∫ ω, (f ω) ^ 2 ∂μ) / d ^ 2 := by
  refine (measureReal_mono ?_).trans (measureReal_ge_abs_le_integral_sq_div hf hd)
  exact fun ω hω ↦ le_trans hω (le_abs_self (f ω))

private lemma exists_eq_const_of_stronglyMeasurable_bot {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : StronglyMeasurable[⊥] f) :
    ∃ x₀ : ℝ, ∀ ω, f ω = x₀ := by
  obtain ⟨ω₀, -⟩ := nonempty_of_measureReal_ne_zero (measureReal_univ_ne_zero (μ := μ))
  refine ⟨f ω₀, fun ω ↦ ?_⟩
  rcases MeasurableSpace.measurableSet_bot_iff.mp
      (hf.measurable (measurableSet_singleton (f ω₀))) with hemp | huniv
  · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hemp ω₀ rfl)
  · exact Set.mem_singleton_iff.mp (Set.eq_univ_iff_forall.mp huniv ω)

/-- If `ℱ m₀ = ⊥` and all one-step squared increments `(ξ_m - ξ_{m - 1})^2` are integrable, then
`ξ_m ∈ L²(μ)` for every `m ≥ m₀`. -/
theorem memLp_two_of_bot_of_integrable_sq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ} {m₀ : ℕ}
    (hℱ₀ : ℱ m₀ = ⊥) (hξ_adapt : StronglyAdapted ℱ ξ)
    (hsq_int : ∀ m ≥ m₀ + 1, Integrable (fun ω ↦ (ξ m ω - ξ (m - 1) ω) ^ 2) μ) :
    ∀ m ≥ m₀, MemLp (ξ m) 2 μ := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨x₀, hx₀⟩ := exists_eq_const_of_stronglyMeasurable_bot μ (hℱ₀ ▸ hξ_adapt m₀)
    rw [funext hx₀]; exact memLp_const x₀
  | succ n _ ih =>
    have hΔ_meas : AEStronglyMeasurable (fun ω ↦ ξ (n + 1) ω - ξ n ω) μ :=
      (((hξ_adapt (n + 1)).mono (ℱ.le (n + 1))).sub
        ((hξ_adapt n).mono (ℱ.le n))).aestronglyMeasurable
    have hΔ_L2 : MemLp (fun ω ↦ ξ (n + 1) ω - ξ n ω) 2 μ :=
      (memLp_two_iff_integrable_sq hΔ_meas).mpr
        (by simpa only [Nat.add_sub_cancel] using hsq_int (n + 1) (by omega))
    exact (ih.add hΔ_L2).ae_eq (ae_of_all _ fun ω ↦ by simp only [Pi.add_apply]; ring)

/-- Quantitative Chebyshev tail bound for the weighted martingale sum
`weakBMWeightedSum μ ℱ ξ m₁ (weakBMWeight m₁ u) m` under power-bounded second-moment increments. -/
theorem measureReal_ge_abs_weakBMWeightedSum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ}
    {m₀ m₁ m : ℕ} {u C_tilde δ C₁ : ℝ}
    (hm₁_ge1 : 1 ≤ m₁) (hm₀₁ : m₀ < m₁) (hm2 : 2 ≤ m)
    (hξ_adapt : StronglyAdapted ℱ ξ) (hξ_int : ∀ k ≥ m₀, Integrable (ξ k) μ)
    (hu₀ : 0 ≤ u) (hu_lt_m₁ : u < (m₁ : ℝ)) (hC_tilde : 0 < C_tilde) (hδ : 0 < δ)
    (hsq_int : ∀ k ≥ m₀ + 1, Integrable (fun ω ↦ (ξ k ω - ξ (k - 1) ω) ^ 2) μ)
    (hsq : ∀ k ≥ m₀ + 1, ∫ ω, (ξ k ω - ξ (k - 1) ω) ^ 2 ∂μ ≤ C_tilde * (k : ℝ) ^ (1 - δ))
    (hC₁_bound :
      (∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ)) /
        (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) ≤ C₁ * weakBMBeta m δ) :
    μ.real {ω | weakBMAlpha δ * (m : ℝ) ^ (1 - weakBMAlpha δ) * weakBMWeight m₁ u m ≤
        |weakBMWeightedSum μ ℱ ξ m₁ (weakBMWeight m₁ u) m ω|} ≤
      (C_tilde * C₁ / (weakBMAlpha δ) ^ 2) * weakBMBeta m δ := by
  have hm₀_le_m₁ : m₀ ≤ m₁ := hm₀₁.le
  have hm_pos : (0 : ℝ) < m := by positivity
  have hα_pos : 0 < weakBMAlpha δ := weakBMAlpha_pos hδ
  let c := weakBMWeight m₁ u
  have hc_pos : 0 < c m := weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ m
  let d_m : ℝ := weakBMAlpha δ * (m : ℝ) ^ (1 - weakBMAlpha δ) * c m
  have hd_pos : 0 < d_m := mul_pos (mul_pos hα_pos (Real.rpow_pos_of_pos hm_pos _)) hc_pos
  let M := weakBMWeightedSum μ ℱ ξ m₁ c m
  have hM_L2 : MemLp M 2 μ := memLp_two_weakBMWeightedSum hm₀_le_m₁ hξ_adapt hξ_int hsq_int c m
  have hM_sq_le : ∫ ω, (M ω) ^ 2 ∂μ ≤
      (c m) ^ 2 * C_tilde * ∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ) := by
    rw [integral_sq_weakBMWeightedSum_eq hm₀_le_m₁ hξ_adapt hξ_int hsq_int c m, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hci_sq : (c i) ^ 2 ≤ (c m) ^ 2 :=
      pow_le_pow_left₀ (weakBMWeight_pos hm₁_ge1 hu₀ hu_lt_m₁ i).le
        (weakBMWeight_mono hm₁_ge1 hu₀ hu_lt_m₁ hi.2) 2
    have hd_i := (memLp_two_and_integral_sq_weakBMDiff_le hξ_adapt hξ_int hsq_int
      (i := i) (by omega)).2.trans (hsq i (by omega))
    calc
      (c i) ^ 2 * ∫ ω, (weakBMDiff μ ℱ ξ i ω) ^ 2 ∂μ
          ≤ (c m) ^ 2 * (C_tilde * (i : ℝ) ^ (1 - δ)) :=
            mul_le_mul hci_sq hd_i (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
      _ = (c m) ^ 2 * C_tilde * (i : ℝ) ^ (1 - δ) := by ring
  have hd_sq : d_m ^ 2 =
      (weakBMAlpha δ) ^ 2 * (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) * (c m) ^ 2 := by
    dsimp only [d_m]
    have hrp : ((m : ℝ) ^ (1 - weakBMAlpha δ)) ^ 2 = (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (1 - weakBMAlpha δ)) 2, ← Real.rpow_mul hm_pos.le]
      congr 1; ring
    calc
      (weakBMAlpha δ * (m : ℝ) ^ (1 - weakBMAlpha δ) * c m) ^ 2
          = (weakBMAlpha δ) ^ 2 * ((m : ℝ) ^ (1 - weakBMAlpha δ)) ^ 2 * (c m) ^ 2 := by ring
      _ = (weakBMAlpha δ) ^ 2 * (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) * (c m) ^ 2 := by rw [hrp]
  have hquot : (∫ ω, (M ω) ^ 2 ∂μ) / d_m ^ 2 ≤
      (C_tilde / (weakBMAlpha δ) ^ 2) *
        ((∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ)) /
          (m : ℝ) ^ (2 - 2 * weakBMAlpha δ)) := by
    calc
      (∫ ω, (M ω) ^ 2 ∂μ) / d_m ^ 2
          ≤ ((c m) ^ 2 * C_tilde * ∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ)) / d_m ^ 2 :=
            div_le_div_of_nonneg_right hM_sq_le (sq_nonneg d_m)
      _ = (C_tilde / (weakBMAlpha δ) ^ 2) *
            ((∑ i ∈ Finset.Icc (m₁ + 1) m, (i : ℝ) ^ (1 - δ)) /
              (m : ℝ) ^ (2 - 2 * weakBMAlpha δ)) := by
            rw [hd_sq]
            have hc2_ne : (c m) ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
            have hα2_ne : (weakBMAlpha δ) ^ 2 ≠ 0 := pow_ne_zero 2 hα_pos.ne'
            have hm_rp_ne : (m : ℝ) ^ (2 - 2 * weakBMAlpha δ) ≠ 0 :=
              (Real.rpow_pos_of_pos hm_pos _).ne'
            field_simp
  calc
    μ.real {ω | d_m ≤ |M ω|} ≤ (∫ ω, (M ω) ^ 2 ∂μ) / d_m ^ 2 :=
        measureReal_ge_abs_le_integral_sq_div hM_L2 hd_pos
    _ ≤ (C_tilde / (weakBMAlpha δ) ^ 2) * (C₁ * weakBMBeta m δ) :=
        hquot.trans (mul_le_mul_of_nonneg_left hC₁_bound (div_nonneg hC_tilde.le (sq_nonneg _)))
    _ = (C_tilde * C₁ / (weakBMAlpha δ) ^ 2) * weakBMBeta m δ := by ring

/-- Almost-sure convergence of the `i⁻¹`-weighted martingale-difference sum when the one-step
squared increments satisfy `E[(ξ_m - ξ_{m - 1})^2] ≤ C_tilde * m^{1 - δ}` with `δ > 0`. -/
theorem ae_exists_tendsto_inv_weakBMWeightedSum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℝ}
    {m₀ m₁ : ℕ} {C_tilde δ : ℝ}
    (hm₀₁ : m₀ < m₁) (hξ_adapt : StronglyAdapted ℱ ξ)
    (hξ_int : ∀ m ≥ m₀, Integrable (ξ m) μ) (hC_tilde : 0 < C_tilde) (hδ : 0 < δ)
    (hsq_int : ∀ m ≥ m₀ + 1, Integrable (fun ω ↦ (ξ m ω - ξ (m - 1) ω) ^ 2) μ)
    (hsq : ∀ m ≥ m₀ + 1, ∫ ω, (ξ m ω - ξ (m - 1) ω) ^ 2 ∂μ ≤ C_tilde * (m : ℝ) ^ (1 - δ)) :
    ∀ᵐ ω ∂μ, ∃ L,
      Tendsto (fun N ↦ weakBMWeightedSum μ ℱ ξ m₁ (fun i ↦ (i : ℝ)⁻¹) N ω) atTop (𝓝 L) := by
  have hm₀_le_m₁ : m₀ ≤ m₁ := hm₀₁.le
  let w_inv : ℕ → ℝ := fun i ↦ (i : ℝ)⁻¹
  let S := weakBMWeightedSum μ ℱ ξ m₁ w_inv
  have hS_mart : Martingale S ℱ μ :=
    martingale_weakBMWeightedSum hm₀_le_m₁ hξ_adapt hξ_int w_inv
  have hp_sum : Summable (fun i : ℕ ↦ (i : ℝ) ^ (-1 - δ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let B : ℝ := C_tilde * ∑' i : ℕ, (i : ℝ) ^ (-1 - δ)
  have hS_sq_bdd : ∀ N, ∫ ω, (S N ω) ^ 2 ∂μ ≤ B := fun N ↦ by
    rw [integral_sq_weakBMWeightedSum_eq hm₀_le_m₁ hξ_adapt hξ_int hsq_int w_inv N]
    have hterm : ∑ i ∈ Finset.Icc (m₁ + 1) N, (w_inv i) ^ 2 * ∫ ω, (weakBMDiff μ ℱ ξ i ω) ^ 2 ∂μ ≤
        C_tilde * ∑ i ∈ Finset.Icc (m₁ + 1) N, (i : ℝ) ^ (-1 - δ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
      have hd_i := (memLp_two_and_integral_sq_weakBMDiff_le hξ_adapt hξ_int hsq_int
        (i := i) (by omega)).2.trans (hsq i (by omega))
      have hw_rp : (w_inv i) ^ 2 * (i : ℝ) ^ (1 - δ) = (i : ℝ) ^ (-1 - δ) := by
        dsimp only [w_inv]
        have hinv2 : ((i : ℝ)⁻¹) ^ 2 = (i : ℝ) ^ (-2 : ℝ) := by
          rw [inv_pow, ← Real.rpow_natCast (i : ℝ) 2, ← Real.rpow_neg hi_pos.le]; norm_num
        rw [hinv2, ← Real.rpow_add hi_pos]; congr 1; ring
      calc
        (w_inv i) ^ 2 * ∫ ω, (weakBMDiff μ ℱ ξ i ω) ^ 2 ∂μ
            ≤ (w_inv i) ^ 2 * (C_tilde * (i : ℝ) ^ (1 - δ)) :=
              mul_le_mul_of_nonneg_left hd_i (sq_nonneg _)
        _ = C_tilde * ((w_inv i) ^ 2 * (i : ℝ) ^ (1 - δ)) := by ring
        _ = C_tilde * (i : ℝ) ^ (-1 - δ) := by rw [hw_rp]
    exact hterm.trans (mul_le_mul_of_nonneg_left
      (hp_sum.sum_le_tsum _ fun i _ ↦ Real.rpow_nonneg i.cast_nonneg _) hC_tilde.le)
  let R : ℝ≥0 := (ENNReal.ofReal (B + 1)).toNNReal
  have hS_L1_bdd : ∀ N, eLpNorm (S N) 1 μ ≤ (R : ℝ≥0∞) := fun N ↦ by
    have hSN_L2 : MemLp (S N) 2 μ :=
      memLp_two_weakBMWeightedSum hm₀_le_m₁ hξ_adapt hξ_int hsq_int w_inv N
    have hSN_int : Integrable (S N) μ := hS_mart.integrable N
    have hSN_sq_int : Integrable (fun ω ↦ (S N ω) ^ 2) μ :=
      (memLp_two_iff_integrable_sq hSN_L2.aestronglyMeasurable).mp hSN_L2
    have hnorm_int_le : ∫ ω, ‖S N ω‖ ∂μ ≤ B + 1 := by
      have hpt : ∀ ω, ‖S N ω‖ ≤ (S N ω) ^ 2 + 1 := fun ω ↦ by
        rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|S N ω| - 1), sq_abs (S N ω)]
      have hf_rhs : Integrable (fun ω ↦ (S N ω) ^ 2 + 1) μ := hSN_sq_int.add (integrable_const 1)
      have hint_le := integral_mono hSN_int.norm hf_rhs hpt
      rw [integral_add hSN_sq_int (integrable_const 1), integral_const] at hint_le
      have h1 : μ.real Set.univ • (1 : ℝ) = 1 := by simp [measureReal_def]
      linarith [hS_sq_bdd N]
    rw [eLpNorm_one_eq_lintegral_eNorm hSN_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hSN_int,
      show (R : ℝ≥0∞) = ENNReal.ofReal (B + 1) from ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    exact ENNReal.ofReal_le_ofReal hnorm_int_le
  exact hS_mart.submartingale.exists_ae_tendsto_of_bdd
    (lt_of_le_of_lt (iSup_le hS_L1_bdd) ENNReal.coe_lt_top)

end MartingaleEstimates

end Papers.arxiv_2501_11077

end
