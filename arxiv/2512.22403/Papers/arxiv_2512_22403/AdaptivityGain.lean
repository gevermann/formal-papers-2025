/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-Yu Hsu, Shubhanshu Shekhar, "Active
   Nonparametric Two-Sample Testing by Betting on Heterogeneous Data Sources", arXiv:2512.22403,
   https://arxiv.org/abs/2512.22403v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22403.ConcentrationEvents

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptivity Gain: Active vs. Passive Stopping-Time Threshold Comparison

Formalizes the finite-sample and asymptotic (`α → 0⁺`) comparison between active stopping-time
upper-bound thresholds (`stopThreshT1`, `stopThreshT2`, `stopThreshT3`, `activeStopThreshMax`)
and passive single-source thresholds (`passiveStopThreshT1`, `passiveStopThreshT2`,
`passiveStopThreshT3`, `passiveStopThreshMax`) for `arXiv:2512.22403` (`arXiv_v0.tex`,
Section IV-B Corollary 1 and Section VI-E) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22403.passiveStopThreshT1`,
  `Papers.arxiv_2512_22403.passiveStopThreshT2`,
  `Papers.arxiv_2512_22403.passiveStopThreshT3`,
  `Papers.arxiv_2512_22403.activeStopThreshMax`,
  `Papers.arxiv_2512_22403.passiveStopThreshMax`,
  `Papers.arxiv_2512_22403.adaptivityOverhead`
- `Papers.arxiv_2512_22403.stopThreshT2_le_passive_add`,
  `Papers.arxiv_2512_22403.stopThreshT3_le_passive_add`,
  `Papers.arxiv_2512_22403.stopThreshT1_le_passive_add`,
  `Papers.arxiv_2512_22403.activeStopThreshMax_le_passive_add`
- `Papers.arxiv_2512_22403.tendsto_adaptivityOverhead_div_log_zero`,
  `Papers.arxiv_2512_22403.eventually_active_div_log_le_passive_add`,
  `Papers.arxiv_2512_22403.limsup_active_div_log_le_passive`,
  `Papers.arxiv_2512_22403.active_normalized_upper_bound_asymptotic_le`
- `Papers.arxiv_2512_22403.activeStopThreshMax_le_passive_of_sources`,
  `Papers.arxiv_2512_22403.active_normalized_upper_bound_asymptotic_le_of_sources`

## Source correspondence

- `arXiv:2512.22403` (`arXiv_v0.tex`): Corollary 1 (`\label{co:comparison}`,
  `\label{eq:comparison_upperbound}`) and Section VI-E (`\label{a:proof_of_comparison}`).

## Formalization notes

- In Corollary 1 (`\label{co:comparison}`) and Section VI-E (`\label{a:proof_of_comparison}`), the
  argument compares the stopping-time upper-bound thresholds `t₁, t₂, t₃` against their passive
  single-source counterparts `t₁^{(p)}, t₂^{(p)}, t₃^{(p)}` (with the repaired Bernstein constants
  from `ConcentrationEvents.lean`) rather than the exact expected stopping times `𝔼[τ^{ASN2T}]`
  and `𝔼[τ^{(p)}]`, and requires both `σ_{a*} ≤ σ_k` and `tildeσ_{a*} ≤ tildeσ_k` for the passive
  suboptimal source `k ≠ a*` rather than `σ_{a*}^2 ≤ max_{j ≠ a*} σ_j^2` (see
  `README.md#formalization-notes` Item 6).
-/

public section

namespace Papers.arxiv_2512_22403

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Passive Single-Source Threshold Definitions and Reductions -/

section PassiveThresholds

noncomputable section

/-- Passive single-source threshold for the linear low-sum failure event (`K = 1`). -/
def passiveStopThreshT2 (D σ α : ℝ) (rSeq : ℕ → ℝ) : ℕ :=
  stopThreshT2 1 D σ α rSeq
lemma passiveStopThreshT2_def (D σ α : ℝ) (rSeq : ℕ → ℝ) :
    passiveStopThreshT2 D σ α rSeq = stopThreshT2 1 D σ α rSeq := (rfl)

/-- Passive single-source threshold for the negative-sum failure event (`K = 1`). -/
def passiveStopThreshT3 (D σ : ℝ) (rSeq : ℕ → ℝ) : ℕ :=
  stopThreshT3 1 D σ rSeq
lemma passiveStopThreshT3_def (D σ : ℝ) (rSeq : ℕ → ℝ) :
    passiveStopThreshT3 D σ rSeq = stopThreshT3 1 D σ rSeq := (rfl)

/-- Passive single-source threshold for the quadratic low-mean failure event (`K = 1`). -/
def passiveStopThreshT1 (D σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) : ℕ :=
  stopThreshT1 1 D σ tildeσ α rSeq
lemma passiveStopThreshT1_def (D σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) :
    passiveStopThreshT1 D σ tildeσ α rSeq = stopThreshT1 1 D σ tildeσ α rSeq := (rfl)

/-- Combined active threshold `max(t₁, max(t₂, t₃))` across the three failure events. -/
def activeStopThreshMax (K : ℕ) (D σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) : ℕ :=
  max (stopThreshT1 K D σ tildeσ α rSeq)
    (max (stopThreshT2 K D σ α rSeq) (stopThreshT3 K D σ rSeq))
lemma activeStopThreshMax_def (K : ℕ) (D σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) :
    activeStopThreshMax K D σ tildeσ α rSeq =
      max (stopThreshT1 K D σ tildeσ α rSeq)
        (max (stopThreshT2 K D σ α rSeq) (stopThreshT3 K D σ rSeq)) := (rfl)

/-- Combined passive single-source threshold `max(t₁^{(p)}, max(t₂^{(p)}, t₃^{(p)}))`. -/
def passiveStopThreshMax (D σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) : ℕ :=
  max (passiveStopThreshT1 D σ tildeσ α rSeq)
    (max (passiveStopThreshT2 D σ α rSeq) (passiveStopThreshT3 D σ rSeq))
lemma passiveStopThreshMax_def (D σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) :
    passiveStopThreshMax D σ tildeσ α rSeq =
      max (passiveStopThreshT1 D σ tildeσ α rSeq)
        (max (passiveStopThreshT2 D σ α rSeq) (passiveStopThreshT3 D σ rSeq)) := (rfl)

/-- Explicit finite-sample exploration overhead `⌈3136 (K² / r²) (1 + (max(0, log(1 / α)))^(2/3))⌉`
bounding the additive excess of the active thresholds over the passive single-source thresholds. -/
def adaptivityOverhead (K : ℕ) (r α : ℝ) : ℕ :=
  Nat.ceil (3136 * (K : ℝ) ^ 2 / r ^ 2 * (1 + max 0 (Real.log (1 / α)) ^ (2 / 3 : ℝ)))
lemma adaptivityOverhead_def (K : ℕ) (r α : ℝ) :
    adaptivityOverhead K r α =
      Nat.ceil (3136 * (K : ℝ) ^ 2 / r ^ 2 *
        (1 + max 0 (Real.log (1 / α)) ^ (2 / 3 : ℝ))) := (rfl)

end

/-- Specialization of `rhsT2` to `K = 1` eliminates the exploration term `2 (K - 1) / √t`. -/
lemma rhsT2_one (σ α : ℝ) (rSeq : ℕ → ℝ) (t : ℕ) :
    rhsT2 1 σ α rSeq t = 48 / (t : ℝ) * Real.log ((t : ℝ) / α) + rSeq t +
      σ * Real.sqrt (4 * Real.log t / t) + 8 * Real.log t / (3 * t) := by
  rw [rhsT2_def]; simp only [Nat.cast_one, sub_self, mul_zero, zero_div, add_zero]

/-- Specialization of `rhsT3` to `K = 1` eliminates the exploration term `2 (K - 1) / √t`. -/
lemma rhsT3_one (σ : ℝ) (rSeq : ℕ → ℝ) (t : ℕ) :
    rhsT3 1 σ rSeq t = rSeq t + σ * Real.sqrt (4 * Real.log t / t) + 8 * Real.log t / (3 * t) := by
  rw [rhsT3_def]; simp only [Nat.cast_one, sub_self, mul_zero, zero_div, zero_add]

/-- Specialization of `rhsT1` to `K = 1` eliminates both active exploration terms. -/
lemma rhsT1_one (σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) (t : ℕ) :
    rhsT1 1 σ tildeσ α rSeq t = rSeq t + 9 * σ * Real.sqrt (2 * Real.log ((t : ℝ) / α) / t) +
      7 * Real.sqrt (2 * tildeσ) * (Real.log ((t : ℝ) / α) / t) ^ (3 / 4 : ℝ) +
      11 * Real.log ((t : ℝ) / α) / t := by
  rw [rhsT1_def]
  simp only [Nat.cast_one, sub_self, mul_zero, zero_mul, Real.sqrt_zero, zero_div, add_zero]

/-- At `K = 1`, the combined active and passive thresholds coincide. -/
lemma activeStopThreshMax_one (D σ tildeσ α : ℝ) (rSeq : ℕ → ℝ) :
    activeStopThreshMax 1 D σ tildeσ α rSeq = passiveStopThreshMax D σ tildeσ α rSeq := by
  rw [activeStopThreshMax_def, passiveStopThreshMax_def, passiveStopThreshT1_def,
    passiveStopThreshT2_def, passiveStopThreshT3_def]

/-- Positivity lower bound `1 ≤ passiveStopThreshMax`. -/
lemma one_le_passiveStopThreshMax {D σ tildeσ α : ℝ} (hD : 0 < D) (hα : 0 < α) {rSeq : ℕ → ℝ}
    (hr_tend : Tendsto rSeq atTop (𝓝 0)) : 1 ≤ passiveStopThreshMax D σ tildeσ α rSeq := by
  rw [passiveStopThreshMax_def, passiveStopThreshT1_def, stopThreshT1_def]
  exact (Nat.sInf_mem (exists_mem_stopThreshT1 1 hD σ tildeσ hα hr_tend)).1.trans (le_max_left _ _)

/-- The quadratic exploration term `⌈16 (K - 1)² / r²⌉` is dominated by `adaptivityOverhead`. -/
lemma ceil_sub_one_sq_le_adaptivityOverhead {K : ℕ} (hK : 1 ≤ K) {r : ℝ} (hr : 0 < r) (α : ℝ) :
    Nat.ceil (16 * ((K : ℝ) - 1) ^ 2 / r ^ 2) ≤ adaptivityOverhead K r α := by
  rw [adaptivityOverhead_def]
  refine Nat.ceil_mono ?_
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hbase : 16 * ((K : ℝ) - 1) ^ 2 / r ^ 2 ≤ 3136 * (K : ℝ) ^ 2 / r ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg r)
  have hfac : (1 : ℝ) ≤ 1 + max 0 (Real.log (1 / α)) ^ (2 / 3 : ℝ) := by
    linarith [Real.rpow_nonneg (le_max_left (0 : ℝ) (Real.log (1 / α))) (2 / 3 : ℝ)]
  exact hbase.trans (le_mul_of_one_le_right (by positivity) hfac)

end PassiveThresholds

/-! ### Finite-Sample Active vs. Passive Threshold Comparisons -/

section FiniteSampleComparison

private lemma two_mul_sub_one_div_sqrt_le {K t : ℕ} {r c : ℝ} (hK : 1 ≤ K) (hr : 0 < r)
    (hc : 0 < c) (ht1 : 1 ≤ t) (ht : (2 * c) ^ 2 * ((K : ℝ) - 1) ^ 2 / r ^ 2 ≤ (t : ℝ)) :
    2 * ((K : ℝ) - 1) / Real.sqrt t ≤ r / c := by
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith [(by exact_mod_cast hK : (1 : ℝ) ≤ K)]
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hsq : (2 * c * ((K : ℝ) - 1)) ^ 2 ≤ (r * Real.sqrt t) ^ 2 := by
    have hmul := (div_le_iff₀ (pow_pos hr 2)).mp ht
    rw [show (r * Real.sqrt t) ^ 2 = r ^ 2 * (t : ℝ) by rw [mul_pow, Real.sq_sqrt ht_pos.le]]
    nlinarith
  have hlin := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hlin
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr ht_pos) hc]; linarith

private lemma seven_sqrt_mul_log_div_rpow_le {K t : ℕ} {r α : ℝ} (hK : 1 ≤ K) (hr : 0 < r)
    (hr1 : r ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1) (ht1 : 1 ≤ t)
    (ht : 3136 * (K : ℝ) ^ 2 / r ^ 2 * (1 + Real.log (1 / α) ^ (2 / 3 : ℝ)) ≤ (t : ℝ)) :
    7 * Real.sqrt (((K : ℝ) - 1) * Real.log ((t : ℝ) / α)) / (t : ℝ) ^ (3 / 4 : ℝ) ≤ r / 4 := by
  have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK1_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hlogt_nn : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg (by exact_mod_cast ht1)
  set L : ℝ := Real.log (1 / α)
  have hL_nn : 0 ≤ L := Real.log_nonneg ((one_le_div hα).mpr hα1)
  have hlog_split : Real.log ((t : ℝ) / α) = Real.log (t : ℝ) + L := by
    dsimp only [L]; rw [div_eq_mul_one_div, Real.log_mul ht_pos.ne' (one_div_pos.mpr hα).ne']
  set A : ℝ := 3136 * (K : ℝ) ^ 2 / r ^ 2
  have hr2_pos : 0 < r ^ 2 := pow_pos hr 2
  have hA_ge1 : 1 ≤ A := by dsimp only [A]; rw [one_le_div hr2_pos]; nlinarith
  have hA_pos : 0 < A := by linarith
  have hL_rpow_nn : 0 ≤ L ^ (2 / 3 : ℝ) := Real.rpow_nonneg hL_nn (2 / 3 : ℝ)
  have ht_ge_A : A ≤ (t : ℝ) := (le_mul_of_one_le_right hA_pos.le (by linarith)).trans ht
  have ht_ge_AL : A * L ^ (2 / 3 : ℝ) ≤ (t : ℝ) :=
    (mul_le_mul_of_nonneg_left (by linarith) hA_pos.le).trans ht
  have hfirst :
      784 * ((K : ℝ) - 1) * Real.log (t : ℝ) ≤ (1 / 2) * r ^ 2 * (t : ℝ) ^ (3 / 2 : ℝ) := by
    have hlog_le : Real.log (t : ℝ) ≤ 2 * Real.sqrt t := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
      rw [Real.log_sqrt ht_pos.le] at h1; linarith
    have hAt : 3136 * (K : ℝ) ^ 2 ≤ r ^ 2 * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left ht_ge_A hr2_pos.le
      rw [show r ^ 2 * A = 3136 * (K : ℝ) ^ 2 by dsimp only [A]; field_simp [hr2_pos.ne']] at this
      exact this
    rw [show (t : ℝ) ^ (3 / 2 : ℝ) = (t : ℝ) * Real.sqrt t by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht_pos.le (by norm_num)]; norm_num]
    have h1 := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 784 * ((K : ℝ) - 1))
    have h2 := mul_le_mul_of_nonneg_right
      (by nlinarith : 3136 * ((K : ℝ) - 1) ≤ r ^ 2 * (t : ℝ)) (Real.sqrt_nonneg (t : ℝ))
    linarith
  have hsecond : 784 * ((K : ℝ) - 1) * L ≤ (1 / 2) * r ^ 2 * (t : ℝ) ^ (3 / 2 : ℝ) := by
    have hrpow_le : (A * L ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤ (t : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (mul_nonneg hA_pos.le hL_rpow_nn) ht_ge_AL (by norm_num)
    rw [Real.mul_rpow hA_pos.le hL_rpow_nn, ← Real.rpow_mul hL_nn,
      show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hrpow_le
    have hA_le_rpow : A ≤ A ^ (3 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hA_ge1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hmul := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hA_le_rpow hL_nn).trans hrpow_le) hr2_pos.le
    rw [show r ^ 2 * (A * L) = 3136 * (K : ℝ) ^ 2 * L by
      dsimp only [A]; field_simp [hr2_pos.ne']] at hmul
    have hK_le := mul_le_mul_of_nonneg_right
      (by nlinarith : 1568 * ((K : ℝ) - 1) ≤ 3136 * (K : ℝ) ^ 2) hL_nn
    linarith
  have ht34_sq : ((t : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (t : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
  have hsq :
      (7 * Real.sqrt (((K : ℝ) - 1) * Real.log ((t : ℝ) / α)) / (t : ℝ) ^ (3 / 4 : ℝ)) ^ 2 ≤
        (r / 4) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hK1_nn (by linarith)), ht34_sq, div_pow,
      div_le_div_iff₀ (Real.rpow_pos_of_pos ht_pos (3 / 2 : ℝ)) (by norm_num : (0 : ℝ) < 4 ^ 2),
      hlog_split]
    linarith
  have hsqrt_le := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hsqrt_le
  exact hsqrt_le

/-- Maximum-form comparison for the linear low-sum threshold `t₂` against `t₂^{(p)}`. -/
theorem stopThreshT2_le_passive_max {K : ℕ} (hK : 1 ≤ K) {D_a D_k r σ_a σ_k α : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hgap : D_k + r ≤ D_a) (hσ : σ_a ≤ σ_k) (hα : 0 < α)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    stopThreshT2 K D_a σ_a α rSeq ≤
      max (passiveStopThreshT2 D_k σ_k α rSeq) (Nat.ceil (16 * ((K : ℝ) - 1) ^ 2 / r ^ 2)) := by
  set N : ℕ :=
    max (passiveStopThreshT2 D_k σ_k α rSeq) (Nat.ceil (16 * ((K : ℝ) - 1) ^ 2 / r ^ 2))
  have hmem := Nat.sInf_mem (exists_mem_stopThreshT2 1 hDk σ_k hα hr_tend)
  rw [← stopThreshT2_def, ← passiveStopThreshT2_def] at hmem
  have hN1 : 1 ≤ N := hmem.1.trans (le_max_left _ _)
  rw [stopThreshT2_def]
  refine Nat.sInf_le ⟨hN1, fun t ht ↦ ?_⟩
  have ht_pass : rhsT2 1 σ_k α rSeq t ≤ D_k / 2 := hmem.2 t ((le_max_left _ _).trans ht)
  have ht_ceil : 16 * ((K : ℝ) - 1) ^ 2 / r ^ 2 ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ht))
  have hexp := two_mul_sub_one_div_sqrt_le hK hr (by norm_num : (0 : ℝ) < 2) (hN1.trans ht)
    (by linarith)
  have hσ_term := mul_le_mul_of_nonneg_right hσ (Real.sqrt_nonneg (4 * Real.log t / t))
  rw [rhsT2_def]; rw [rhsT2_one] at ht_pass; linarith

/-- Additive comparison for the linear low-sum threshold `t₂` against `t₂^{(p)}`. -/
theorem stopThreshT2_le_passive_add {K : ℕ} (hK : 1 ≤ K) {D_a D_k r σ_a σ_k α : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hgap : D_k + r ≤ D_a) (hσ : σ_a ≤ σ_k) (hα : 0 < α)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    stopThreshT2 K D_a σ_a α rSeq ≤
      passiveStopThreshT2 D_k σ_k α rSeq + Nat.ceil (16 * ((K : ℝ) - 1) ^ 2 / r ^ 2) :=
  (stopThreshT2_le_passive_max hK hDk hr hgap hσ hα hr_tend).trans
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

/-- Maximum-form comparison for the negative-sum threshold `t₃` against `t₃^{(p)}`. -/
theorem stopThreshT3_le_passive_max {K : ℕ} (hK : 1 ≤ K) {D_a D_k r σ_a σ_k : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hgap : D_k + r ≤ D_a) (hσ : σ_a ≤ σ_k)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    stopThreshT3 K D_a σ_a rSeq ≤
      max (passiveStopThreshT3 D_k σ_k rSeq) (Nat.ceil (16 * ((K : ℝ) - 1) ^ 2 / r ^ 2)) := by
  set N : ℕ :=
    max (passiveStopThreshT3 D_k σ_k rSeq) (Nat.ceil (16 * ((K : ℝ) - 1) ^ 2 / r ^ 2))
  have hmem := Nat.sInf_mem (exists_mem_stopThreshT3 1 hDk σ_k hr_tend)
  rw [← stopThreshT3_def, ← passiveStopThreshT3_def] at hmem
  have hN1 : 1 ≤ N := hmem.1.trans (le_max_left _ _)
  rw [stopThreshT3_def]
  refine Nat.sInf_le ⟨hN1, fun t ht ↦ ?_⟩
  have ht_pass : rhsT3 1 σ_k rSeq t ≤ D_k / 2 := hmem.2 t ((le_max_left _ _).trans ht)
  have ht_ceil : 16 * ((K : ℝ) - 1) ^ 2 / r ^ 2 ≤ (t : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans ht))
  have hexp := two_mul_sub_one_div_sqrt_le hK hr (by norm_num : (0 : ℝ) < 2) (hN1.trans ht)
    (by linarith)
  have hσ_term := mul_le_mul_of_nonneg_right hσ (Real.sqrt_nonneg (4 * Real.log t / t))
  rw [rhsT3_def]; rw [rhsT3_one] at ht_pass; linarith

/-- Additive comparison for the negative-sum threshold `t₃` against `t₃^{(p)}`. -/
theorem stopThreshT3_le_passive_add {K : ℕ} (hK : 1 ≤ K) {D_a D_k r σ_a σ_k : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hgap : D_k + r ≤ D_a) (hσ : σ_a ≤ σ_k)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    stopThreshT3 K D_a σ_a rSeq ≤
      passiveStopThreshT3 D_k σ_k rSeq + Nat.ceil (16 * ((K : ℝ) - 1) ^ 2 / r ^ 2) :=
  (stopThreshT3_le_passive_max hK hDk hr hgap hσ hr_tend).trans
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

/-- Maximum-form comparison for the quadratic low-mean threshold `t₁` against `t₁^{(p)}`. -/
theorem stopThreshT1_le_passive_max {K : ℕ} (hK : 1 ≤ K)
    {D_a D_k r σ_a σ_k tildeσ_a tildeσ_k α : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hr1 : r ≤ 1) (hgap : D_k + r ≤ D_a)
    (hσ : σ_a ≤ σ_k) (htilde_le : tildeσ_a ≤ tildeσ_k) (hα : 0 < α) (hα1 : α ≤ 1)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    stopThreshT1 K D_a σ_a tildeσ_a α rSeq ≤
      max (passiveStopThreshT1 D_k σ_k tildeσ_k α rSeq) (adaptivityOverhead K r α) := by
  set N : ℕ := max (passiveStopThreshT1 D_k σ_k tildeσ_k α rSeq) (adaptivityOverhead K r α)
  have hmem := Nat.sInf_mem (exists_mem_stopThreshT1 1 hDk σ_k tildeσ_k hα hr_tend)
  rw [← stopThreshT1_def, ← passiveStopThreshT1_def] at hmem
  have hN1 : 1 ≤ N := hmem.1.trans (le_max_left _ _)
  rw [stopThreshT1_def]
  refine Nat.sInf_le ⟨hN1, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := hN1.trans ht
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have ht_ge1 : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have ht_pass : rhsT1 1 σ_k tildeσ_k α rSeq t ≤ D_k / 2 := hmem.2 t ((le_max_left _ _).trans ht)
  have hL_nn : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα1)
  have ht_over :
      3136 * (K : ℝ) ^ 2 / r ^ 2 * (1 + Real.log (1 / α) ^ (2 / 3 : ℝ)) ≤ (t : ℝ) := by
    have hceil : (adaptivityOverhead K r α : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans ht)
    rw [adaptivityOverhead_def, max_eq_right hL_nn] at hceil
    exact (Nat.le_ceil _).trans hceil
  have hexp1 : 2 * ((K : ℝ) - 1) / Real.sqrt t ≤ r / 4 := by
    have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h64 : (2 * 4 : ℝ) ^ 2 * ((K : ℝ) - 1) ^ 2 / r ^ 2 ≤ (t : ℝ) :=
      (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg r)).trans
        ((le_mul_of_one_le_right (by positivity)
          (by linarith [Real.rpow_nonneg hL_nn (2 / 3 : ℝ)])).trans ht_over)
    exact two_mul_sub_one_div_sqrt_le hK hr (by norm_num : (0 : ℝ) < 4) ht1 h64
  have hexp2 := seven_sqrt_mul_log_div_rpow_le hK hr hr1 hα hα1 ht1 ht_over
  have hσ_term := mul_le_mul_of_nonneg_right (by linarith : 9 * σ_a ≤ 9 * σ_k)
    (Real.sqrt_nonneg (2 * Real.log ((t : ℝ) / α) / t))
  have hlog_ta_nn : 0 ≤ Real.log ((t : ℝ) / α) :=
    Real.log_nonneg ((one_le_div hα).mpr (hα1.trans ht_ge1))
  have htilde_term := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : 2 * tildeσ_a ≤ 2 * tildeσ_k))
      (by norm_num : (0 : ℝ) ≤ 7))
    (Real.rpow_nonneg (div_nonneg hlog_ta_nn ht_pos.le) (3 / 4 : ℝ))
  rw [rhsT1_def]; rw [rhsT1_one] at ht_pass; linarith

/-- Additive comparison for the quadratic low-mean threshold `t₁` against `t₁^{(p)}`. -/
theorem stopThreshT1_le_passive_add {K : ℕ} (hK : 1 ≤ K)
    {D_a D_k r σ_a σ_k tildeσ_a tildeσ_k α : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hr1 : r ≤ 1) (hgap : D_k + r ≤ D_a)
    (hσ : σ_a ≤ σ_k) (htilde_le : tildeσ_a ≤ tildeσ_k) (hα : 0 < α) (hα1 : α ≤ 1)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    stopThreshT1 K D_a σ_a tildeσ_a α rSeq ≤
      passiveStopThreshT1 D_k σ_k tildeσ_k α rSeq + adaptivityOverhead K r α :=
  (stopThreshT1_le_passive_max hK hDk hr hr1 hgap hσ htilde_le hα hα1 hr_tend).trans
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

/-- Maximum-form comparison for the combined active threshold `max(t₁, t₂, t₃)` against the
combined passive single-source threshold `max(t₁^{(p)}, t₂^{(p)}, t₃^{(p)})`. -/
theorem activeStopThreshMax_le_passive_max {K : ℕ} (hK : 1 ≤ K)
    {D_a D_k r σ_a σ_k tildeσ_a tildeσ_k α : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hr1 : r ≤ 1) (hgap : D_k + r ≤ D_a)
    (hσ : σ_a ≤ σ_k) (htilde_le : tildeσ_a ≤ tildeσ_k) (hα : 0 < α) (hα1 : α ≤ 1)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    activeStopThreshMax K D_a σ_a tildeσ_a α rSeq ≤
      max (passiveStopThreshMax D_k σ_k tildeσ_k α rSeq) (adaptivityOverhead K r α) := by
  have hceil := ceil_sub_one_sq_le_adaptivityOverhead hK hr α
  have h1 := stopThreshT1_le_passive_max hK hDk hr hr1 hgap hσ htilde_le hα hα1 hr_tend
  have h2 := stopThreshT2_le_passive_max hK hDk hr hgap hσ hα hr_tend
  have h3 := stopThreshT3_le_passive_max hK hDk hr hgap hσ hr_tend
  rw [activeStopThreshMax_def, passiveStopThreshMax_def]
  exact max_le (h1.trans (max_le_max_right _ (le_max_left _ _)))
    (max_le (h2.trans (max_le_max ((le_max_left _ _).trans (le_max_right _ _)) hceil))
      (h3.trans (max_le_max ((le_max_right _ _).trans (le_max_right _ _)) hceil)))

/-- Additive comparison for the combined active threshold `max(t₁, t₂, t₃)` against the combined
passive single-source threshold plus `adaptivityOverhead`. -/
theorem activeStopThreshMax_le_passive_add {K : ℕ} (hK : 1 ≤ K)
    {D_a D_k r σ_a σ_k tildeσ_a tildeσ_k α : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hr1 : r ≤ 1) (hgap : D_k + r ≤ D_a)
    (hσ : σ_a ≤ σ_k) (htilde_le : tildeσ_a ≤ tildeσ_k) (hα : 0 < α) (hα1 : α ≤ 1)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    activeStopThreshMax K D_a σ_a tildeσ_a α rSeq ≤
      passiveStopThreshMax D_k σ_k tildeσ_k α rSeq + adaptivityOverhead K r α :=
  (activeStopThreshMax_le_passive_max hK hDk hr hr1 hgap hσ htilde_le hα hα1 hr_tend).trans
    (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

/-- Including the shared threshold `stopThreshT4 α` preserves the additive comparison. -/
theorem max_activeStopThreshMax_T4_le_passive_add {K : ℕ} (hK : 1 ≤ K)
    {D_a D_k r σ_a σ_k tildeσ_a tildeσ_k α : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hr1 : r ≤ 1) (hgap : D_k + r ≤ D_a)
    (hσ : σ_a ≤ σ_k) (htilde_le : tildeσ_a ≤ tildeσ_k) (hα : 0 < α) (hα1 : α ≤ 1)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    max (activeStopThreshMax K D_a σ_a tildeσ_a α rSeq) (stopThreshT4 α) ≤
      max (passiveStopThreshMax D_k σ_k tildeσ_k α rSeq) (stopThreshT4 α) +
        adaptivityOverhead K r α :=
  max_le ((activeStopThreshMax_le_passive_add hK hDk hr hr1 hgap hσ htilde_le hα hα1 hr_tend).trans
    (Nat.add_le_add_right (le_max_left _ _) _)) ((le_max_right _ _).trans (Nat.le_add_right _ _))

end FiniteSampleComparison

/-! ### Asymptotic Gain of Adaptivity as `α → 0⁺` -/

section AsymptoticComparison

private lemma eventually_mem_Ioo_zero_one :
    ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), α ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with α h0 h1
    using ⟨h0, h1⟩

private lemma tendsto_log_one_div_nhdsGT_zero :
    Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hinv : Tendsto (fun α : ℝ ↦ 1 / α) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero : Tendsto (fun α : ℝ ↦ α⁻¹) (𝓝[>] 0) atTop)
  exact Real.tendsto_log_atTop.comp hinv

/-- As `α → 0⁺`, the normalized adaptivity overhead `(adaptivityOverhead K r α + T_exp) / log(1/α)`
vanishes for any additive exploration constant `T_exp`. -/
theorem tendsto_adaptivityOverhead_div_log_zero (K : ℕ) (r : ℝ) (T_exp : ℕ) :
    Tendsto (fun α : ℝ ↦ ((adaptivityOverhead K r α + T_exp : ℕ) : ℝ) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  set C : ℝ := 3136 * (K : ℝ) ^ 2 / r ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hL_top := tendsto_log_one_div_nhdsGT_zero
  have hinv_zero : Tendsto (fun α : ℝ ↦ (Real.log (1 / α))⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hL_top
  have hrpow_zero :
      Tendsto (fun α : ℝ ↦ Real.log (1 / α) ^ (-(1 / 3 : ℝ))) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hL_top
  refine squeeze_zero' ?_ ?_ (show Tendsto (fun α : ℝ ↦ (C + 1 + (T_exp : ℝ)) *
      (Real.log (1 / α))⁻¹ + C * Real.log (1 / α) ^ (-(1 / 3 : ℝ))) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 0) from by
        simpa only [mul_zero, add_zero] using
          (hinv_zero.const_mul (C + 1 + (T_exp : ℝ))).add (hrpow_zero.const_mul C))
  · filter_upwards [eventually_mem_Ioo_zero_one] with α ⟨hα0, hα1⟩
    have hL_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
    positivity
  · filter_upwards [eventually_mem_Ioo_zero_one] with α ⟨hα0, hα1⟩
    set L : ℝ := Real.log (1 / α)
    have hL_pos : 0 < L := Real.log_pos ((one_lt_div hα0).mpr hα1)
    have hceil_le : (adaptivityOverhead K r α : ℝ) ≤ C * (1 + L ^ (2 / 3 : ℝ)) + 1 := by
      rw [adaptivityOverhead_def, max_eq_right hL_pos.le]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    have hnum_le : ((adaptivityOverhead K r α + T_exp : ℕ) : ℝ) ≤
        (C + 1 + (T_exp : ℝ)) + C * L ^ (2 / 3 : ℝ) := by push_cast; linarith
    have hrpow_div : L ^ (2 / 3 : ℝ) / L = L ^ (-(1 / 3 : ℝ)) := by
      rw [show L ^ (2 / 3 : ℝ) / L = L ^ (2 / 3 : ℝ) / L ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hL_pos]; norm_num
    calc ((adaptivityOverhead K r α + T_exp : ℕ) : ℝ) / L
        ≤ ((C + 1 + (T_exp : ℝ)) + C * L ^ (2 / 3 : ℝ)) / L :=
          div_le_div_of_nonneg_right hnum_le hL_pos.le
      _ = (C + 1 + (T_exp : ℝ)) * L⁻¹ + C * (L ^ (2 / 3 : ℝ) / L) := by ring
      _ = (C + 1 + (T_exp : ℝ)) * L⁻¹ + C * L ^ (-(1 / 3 : ℝ)) := by rw [hrpow_div]

/-- Eventual normalized comparison as `α → 0⁺` without assuming existence of limits: for every
`ε > 0`, the normalized active threshold plus any constant `T_exp` is eventually within `ε` of
the normalized passive threshold. -/
theorem eventually_active_div_log_le_passive_add {K : ℕ} (hK : 1 ≤ K)
    {D_a D_k r σ_a σ_k tildeσ_a tildeσ_k : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hr1 : r ≤ 1) (hgap : D_k + r ≤ D_a)
    (hσ : σ_a ≤ σ_k) (htilde_le : tildeσ_a ≤ tildeσ_k)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) (T_exp : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ((activeStopThreshMax K D_a σ_a tildeσ_a α rSeq + T_exp : ℕ) : ℝ) / Real.log (1 / α) ≤
        ((passiveStopThreshMax D_k σ_k tildeσ_k α rSeq : ℕ) : ℝ) / Real.log (1 / α) + ε := by
  have hover := (tendsto_adaptivityOverhead_div_log_zero K r T_exp).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_mem_Ioo_zero_one, hover] with α ⟨hα0, hα1⟩ hlt
  have hL_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
  have hadd :=
    activeStopThreshMax_le_passive_add hK hDk hr hr1 hgap hσ htilde_le hα0 hα1.le hr_tend
  have hreal : ((activeStopThreshMax K D_a σ_a tildeσ_a α rSeq + T_exp : ℕ) : ℝ) ≤
      ((passiveStopThreshMax D_k σ_k tildeσ_k α rSeq : ℕ) : ℝ) +
        ((adaptivityOverhead K r α + T_exp : ℕ) : ℝ) := by exact_mod_cast (by omega :
    activeStopThreshMax K D_a σ_a tildeσ_a α rSeq + T_exp ≤
      passiveStopThreshMax D_k σ_k tildeσ_k α rSeq + (adaptivityOverhead K r α + T_exp))
  have hdiv := div_le_div_of_nonneg_right hreal hL_pos.le
  rw [add_div] at hdiv; linarith

/-- Limit-superior comparison as `α → 0⁺` whenever the normalized passive threshold is eventually
bounded above. -/
theorem limsup_active_div_log_le_passive {K : ℕ} (hK : 1 ≤ K)
    {D_a D_k r σ_a σ_k tildeσ_a tildeσ_k : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hr1 : r ≤ 1) (hgap : D_k + r ≤ D_a)
    (hσ : σ_a ≤ σ_k) (htilde_le : tildeσ_a ≤ tildeσ_k)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) (T_exp : ℕ)
    (hbdd : IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Set.Ioi 0))
      (fun α : ℝ ↦ ((passiveStopThreshMax D_k σ_k tildeσ_k α rSeq : ℕ) : ℝ) / Real.log (1 / α))) :
    Filter.limsup (fun α : ℝ ↦
        ((activeStopThreshMax K D_a σ_a tildeσ_a α rSeq + T_exp : ℕ) : ℝ) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) ≤
      Filter.limsup (fun α : ℝ ↦
        ((passiveStopThreshMax D_k σ_k tildeσ_k α rSeq : ℕ) : ℝ) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) (nhdsWithin 0 (Set.Ioi 0)) (fun α : ℝ ↦
      ((activeStopThreshMax K D_a σ_a tildeσ_a α rSeq + T_exp : ℕ) : ℝ) / Real.log (1 / α)) := by
    refine isCoboundedUnder_le_of_eventually_le _ (x := 0) ?_
    filter_upwards [eventually_mem_Ioo_zero_one] with α ⟨hα0, hα1⟩
    have hL_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
    positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := eventually_active_div_log_le_passive_add hK hDk hr hr1 hgap hσ htilde_le hr_tend
    T_exp (half_pos hε)
  have hlt_p := Filter.eventually_lt_of_limsup_lt (by linarith :
    Filter.limsup (fun α : ℝ ↦
        ((passiveStopThreshMax D_k σ_k tildeσ_k α rSeq : ℕ) : ℝ) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) <
    Filter.limsup (fun α : ℝ ↦
        ((passiveStopThreshMax D_k σ_k tildeσ_k α rSeq : ℕ) : ℝ) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) + ε / 2) hbdd
  refine Filter.limsup_le_of_le hcobdd ?_
  filter_upwards [hev, hlt_p] with α h1 h2 using by linarith

/-- Asymptotic normalized comparison as `α → 0⁺`: whenever the active and passive normalized
upper-bound thresholds converge to limits `L_a` and `L_p`, we have `L_a ≤ L_p`. -/
theorem active_normalized_upper_bound_asymptotic_le {K : ℕ} (hK : 1 ≤ K)
    {D_a D_k r σ_a σ_k tildeσ_a tildeσ_k L_a L_p : ℝ}
    (hDk : 0 < D_k) (hr : 0 < r) (hr1 : r ≤ 1) (hgap : D_k + r ≤ D_a)
    (hσ : σ_a ≤ σ_k) (htilde_le : tildeσ_a ≤ tildeσ_k)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) (T_exp : ℕ)
    (hLa : Tendsto (fun α : ℝ ↦
        ((activeStopThreshMax K D_a σ_a tildeσ_a α rSeq + T_exp : ℕ) : ℝ) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L_a))
    (hLp : Tendsto (fun α : ℝ ↦
        ((passiveStopThreshMax D_k σ_k tildeσ_k α rSeq : ℕ) : ℝ) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L_p)) :
    L_a ≤ L_p :=
  le_of_forall_pos_le_add fun ε hε ↦ le_of_tendsto_of_tendsto hLa (hLp.add_const ε)
    (eventually_active_div_log_le_passive_add hK hDk hr hr1 hgap hσ htilde_le hr_tend T_exp hε)

end AsymptoticComparison

/-! ### Source-Instantiated Adaptivity Gain on Paired Distributions -/

section SourceInstantiatedComparison

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {K : ℕ}
  {P₁ P₂ : Fin K → Measure 𝒳} {𝒢 : Set (𝒳 → ℝ)}

private lemma two_le_of_fin_ne {a b : Fin K} (h : a ≠ b) : 2 ≤ K := by
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne h
  have ha := a.isLt; have hb := b.isLt; omega

/-- Any suboptimal source `k ≠ aStar` satisfies `D^{(k)}_𝒢 + r ≤ D^{(a*)}_𝒢`. -/
lemma discrepancy_add_suboptGap_le {aStar k : Fin K} (hk : k ≠ aStar) :
    discrepancy P₁ P₂ 𝒢 k + suboptGap P₁ P₂ 𝒢 aStar ≤ discrepancy P₁ P₂ 𝒢 aStar := by
  rw [suboptGap_eq_sub_sup' (two_le_of_fin_ne hk) aStar]
  have hmem : k ∈ Finset.univ.erase aStar := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
  linarith [Finset.le_sup' (discrepancy P₁ P₂ 𝒢) hmem]

/-- Source-instantiated additive comparison between the active threshold on the optimal source
`aStar` and the passive single-source threshold on any suboptimal source `k ≠ aStar`. -/
theorem activeStopThreshMax_le_passive_of_sources
    (hP₁ : ∀ j, IsProbabilityMeasure (P₁ j)) (hP₂ : ∀ j, IsProbabilityMeasure (P₂ j))
    (h𝒢 : IsBoundedTestClass 𝒢) (hSym : IsSymmetricTestClass 𝒢)
    {aStar k : Fin K} (hk : k ≠ aStar)
    (hDk : 0 < discrepancy P₁ P₂ 𝒢 k) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar)
    (hσ : supStd P₁ P₂ 𝒢 aStar ≤ supStd P₁ P₂ 𝒢 k)
    (htilde : supSecMomStd P₁ P₂ 𝒢 aStar ≤ supSecMomStd P₁ P₂ 𝒢 k)
    {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) :
    activeStopThreshMax K (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar)
        (supSecMomStd P₁ P₂ 𝒢 aStar) α rSeq ≤
      passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
        (supSecMomStd P₁ P₂ 𝒢 k) α rSeq +
      adaptivityOverhead K (suboptGap P₁ P₂ 𝒢 aStar) α :=
  have hK2 := two_le_of_fin_ne hk
  activeStopThreshMax_le_passive_add (by omega) hDk hr
    (suboptGap_le_one hP₁ hP₂ h𝒢 hSym hK2 aStar) (discrepancy_add_suboptGap_le hk)
    hσ htilde hα hα1 hr_tend

/-- Source-instantiated eventual normalized comparison as `α → 0⁺` for any suboptimal source
`k ≠ aStar`. -/
theorem eventually_active_div_log_le_passive_add_of_sources
    (hP₁ : ∀ j, IsProbabilityMeasure (P₁ j)) (hP₂ : ∀ j, IsProbabilityMeasure (P₂ j))
    (h𝒢 : IsBoundedTestClass 𝒢) (hSym : IsSymmetricTestClass 𝒢)
    {aStar k : Fin K} (hk : k ≠ aStar)
    (hDk : 0 < discrepancy P₁ P₂ 𝒢 k) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar)
    (hσ : supStd P₁ P₂ 𝒢 aStar ≤ supStd P₁ P₂ 𝒢 k)
    (htilde : supSecMomStd P₁ P₂ 𝒢 aStar ≤ supSecMomStd P₁ P₂ 𝒢 k)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) (T_exp : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ((activeStopThreshMax K (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar)
          (supSecMomStd P₁ P₂ 𝒢 aStar) α rSeq + T_exp : ℕ) : ℝ) / Real.log (1 / α) ≤
        ((passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
          (supSecMomStd P₁ P₂ 𝒢 k) α rSeq : ℕ) : ℝ) / Real.log (1 / α) + ε :=
  have hK2 := two_le_of_fin_ne hk
  eventually_active_div_log_le_passive_add (by omega) hDk hr
    (suboptGap_le_one hP₁ hP₂ h𝒢 hSym hK2 aStar) (discrepancy_add_suboptGap_le hk)
    hσ htilde hr_tend T_exp hε

/-- Source-instantiated asymptotic normalized comparison as `α → 0⁺` for any suboptimal source
`k ≠ aStar`. -/
theorem active_normalized_upper_bound_asymptotic_le_of_sources
    (hP₁ : ∀ j, IsProbabilityMeasure (P₁ j)) (hP₂ : ∀ j, IsProbabilityMeasure (P₂ j))
    (h𝒢 : IsBoundedTestClass 𝒢) (hSym : IsSymmetricTestClass 𝒢)
    {aStar k : Fin K} (hk : k ≠ aStar)
    (hDk : 0 < discrepancy P₁ P₂ 𝒢 k) (hr : 0 < suboptGap P₁ P₂ 𝒢 aStar)
    (hσ : supStd P₁ P₂ 𝒢 aStar ≤ supStd P₁ P₂ 𝒢 k)
    (htilde : supSecMomStd P₁ P₂ 𝒢 aStar ≤ supSecMomStd P₁ P₂ 𝒢 k)
    {rSeq : ℕ → ℝ} (hr_tend : Tendsto rSeq atTop (𝓝 0)) (T_exp : ℕ) {L_a L_p : ℝ}
    (hLa : Tendsto (fun α : ℝ ↦
        ((activeStopThreshMax K (discrepancy P₁ P₂ 𝒢 aStar) (supStd P₁ P₂ 𝒢 aStar)
            (supSecMomStd P₁ P₂ 𝒢 aStar) α rSeq + T_exp : ℕ) : ℝ) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L_a))
    (hLp : Tendsto (fun α : ℝ ↦
        ((passiveStopThreshMax (discrepancy P₁ P₂ 𝒢 k) (supStd P₁ P₂ 𝒢 k)
            (supSecMomStd P₁ P₂ 𝒢 k) α rSeq : ℕ) : ℝ) / Real.log (1 / α))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 L_p)) :
    L_a ≤ L_p :=
  have hK2 := two_le_of_fin_ne hk
  active_normalized_upper_bound_asymptotic_le (by omega) hDk hr
    (suboptGap_le_one hP₁ hP₂ h𝒢 hSym hK2 aStar) (discrepancy_add_suboptGap_le hk)
    hσ htilde hr_tend T_exp hLa hLp

end SourceInstantiatedComparison

end Papers.arxiv_2512_22403

end
