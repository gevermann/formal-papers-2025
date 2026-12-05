module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel M. Kane, Anthony Ostuni, Kewen Wu,
   "Symmetric Distributions from Shallow Circuits", arXiv:2511.14127,
   https://arxiv.org/abs/2511.14127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2511_14127.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial and Stirling Estimates (Section 2 & Appendix B)

This module proves the binomial anticoncentration, smoothness, and entropy lower bounds from
Section 2 (`sec:prelim`) and Appendix B (`sec:app_prelim`) unconditionally under standard Lean
axioms:

## Main results

- `factorial_ge_stirling`, `factorial_le_stirling`: explicit two-sided Stirling bounds.
- `choose_ge_two_pow_binEntropy_div_sqrt`: Fact 2.5 (`fct:individual_binom`).
- `binPMF_point_le`, `binPMF_Icc_le`: Fact 2.6 (`fct:bin_interval`).
- `abs_binPMF_sub_le`: Fact 2.7 (`clm:bin_difference`).
-/

open scoped BigOperators NNReal ENNReal
open Cslib Cslib.BitString Cslib.Probability.PMF

namespace Papers.arxiv_2511_14127

public section

/-! ### Stirling estimates and Fact 2.5 (`fct:individual_binom`) -/

/-- Base-2 binary entropy `H(x) = x * log_2(1/x) + (1 - x) * log_2(1/(1 - x))`. -/
@[expose] noncomputable def binEntropy2 (x : ℝ) : ℝ :=
  x * Real.logb 2 (1 / x) + (1 - x) * Real.logb 2 (1 / (1 - x))

theorem binEntropy2_eq (x : ℝ) :
    binEntropy2 x = x * Real.logb 2 (1 / x) + (1 - x) * Real.logb 2 (1 / (1 - x)) :=
  rfl

theorem binEntropy2_one_sub (x : ℝ) : binEntropy2 (1 - x) = binEntropy2 x := by
  simp only [binEntropy2, sub_sub_cancel]; ring

/-- Upper bound `log (stirlingSeq m) ≤ log √π + 1 / (12 * m)` for `m ≥ 1`. -/
private theorem log_stirlingSeq_le_log_sqrt_pi_add {m : ℕ} (hm : 1 ≤ m) :
    Real.log (Stirling.stirlingSeq m) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (m : ℝ)) := by
  -- Telescope `log (stirlingSeq (m + j)) - log (stirlingSeq (m + j + 1)) ≤ 1/(12(m+j)(m+j+1))`.
  have htele : ∀ N : ℕ,
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + N)) ≤
      1 / (12 * (m : ℝ)) - 1 / (12 * ((m + N : ℕ) : ℝ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (m + N)
      have hmN : (0 : ℝ) < ((m + N : ℕ) : ℝ) := by positivity
      have hmN1 : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by positivity
      have hpf : 1 / (12 * ((m + N : ℕ) : ℝ) * (((m + N : ℕ) : ℝ) + 1)) =
          1 / (12 * ((m + N : ℕ) : ℝ)) - 1 / (12 * ((m + N + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      have hstep' : Real.log (Stirling.stirlingSeq (m + N)) -
          Real.log (Stirling.stirlingSeq (m + (N + 1))) ≤
          1 / (12 * ((m + N : ℕ) : ℝ)) - 1 / (12 * ((m + (N + 1) : ℕ) : ℝ)) := by
        rw [show m + (N + 1) = (m + N) + 1 by omega, ← hpf]
        simpa [Nat.cast_add] using hstep
      linarith
  -- Pass to the limit `N → ∞`.
  have hlim1 : Filter.Tendsto (fun N : ℕ =>
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + N)))
      Filter.atTop (nhds (Real.log (Stirling.stirlingSeq m) - Real.log (Real.sqrt Real.pi))) := by
    refine tendsto_const_nhds.sub ?_
    have ht : Filter.Tendsto (fun N : ℕ => Stirling.stirlingSeq (m + N))
        Filter.atTop (nhds (Real.sqrt Real.pi)) := by
      simpa [Function.comp_def, add_comm] using
        Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_add_atTop_nat m)
    exact (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp ht
  have hlim2 : Filter.Tendsto (fun N : ℕ =>
      1 / (12 * (m : ℝ)) - 1 / (12 * ((m + N : ℕ) : ℝ)))
      Filter.atTop (nhds (1 / (12 * (m : ℝ)) - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hinf : Filter.Tendsto (fun N : ℕ => 12 * ((m + N : ℕ) : ℝ))
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun N : ℕ => ((m + N : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa [Function.comp_def, add_comm] using
          tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat m)
      exact Filter.Tendsto.const_mul_atTop (by norm_num) h1
    simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hinf
  have hle := le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall htele)
  linarith

/-- Explicit factorial lower bound: `√(2π m) * (m / e)^m ≤ m!` for `m ≥ 1`. -/
theorem factorial_ge_stirling {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hm_ne : m ≠ 0 := by omega
  have hpos_m : (0 : ℝ) < (m : ℝ) := by positivity
  have hpos_s : 0 < Stirling.stirlingSeq m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    exact Stirling.stirlingSeq'_pos k
  have hform := Stirling.log_stirlingSeq_formula m
  have hexp_eq : Stirling.stirlingSeq m =
      (m.factorial : ℝ) / (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hden_pos : (0 : ℝ) < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
    rw [← Real.exp_log hpos_s, hform]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hfac_pos]
    have h1 : Real.exp (1 / 2 * Real.log (2 * (m : ℝ))) = Real.sqrt (2 * (m : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm]
    have h2 : Real.exp ((m : ℝ) * Real.log ((m : ℝ) / Real.exp 1)) =
        ((m : ℝ) / Real.exp 1) ^ m := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    rw [h1, h2, div_div]
  have hle : Real.sqrt Real.pi ≤ Stirling.stirlingSeq m := Stirling.sqrt_pi_le_stirlingSeq hm_ne
  rw [hexp_eq, le_div_iff₀ (by positivity)] at hle
  have hsqrt : Real.sqrt Real.pi * Real.sqrt (2 * (m : ℝ)) = Real.sqrt (2 * Real.pi * (m : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    ring_nf
  calc
    Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m
        = Real.sqrt Real.pi * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
          rw [← hsqrt]; ring
    _ ≤ (m.factorial : ℝ) := hle

/-- Explicit factorial upper bound: `m! ≤ √(2π m) * (m / e)^m * exp (1 / (12 * m))` for `m ≥ 1`. -/
theorem factorial_le_stirling {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤
      Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m *
        Real.exp (1 / (12 * (m : ℝ))) := by
  have hm_ne : m ≠ 0 := by omega
  have hpos_m : (0 : ℝ) < (m : ℝ) := by positivity
  have hpos_s : 0 < Stirling.stirlingSeq m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
    exact Stirling.stirlingSeq'_pos k
  have hform := Stirling.log_stirlingSeq_formula m
  have hexp_eq : Stirling.stirlingSeq m =
      (m.factorial : ℝ) / (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [← Real.exp_log hpos_s, hform, Real.exp_sub, Real.exp_sub, Real.exp_log hfac_pos]
    have h1 : Real.exp (1 / 2 * Real.log (2 * (m : ℝ))) = Real.sqrt (2 * (m : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), mul_comm]
    have h2 : Real.exp ((m : ℝ) * Real.log ((m : ℝ) / Real.exp 1)) =
        ((m : ℝ) / Real.exp 1) ^ m := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    rw [h1, h2, div_div]
  have hle : Stirling.stirlingSeq m ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (m : ℝ))) := by
    have hlog := log_stirlingSeq_le_log_sqrt_pi_add hm
    rw [← Real.exp_log hpos_s, ← Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos), ← Real.exp_add]
    exact Real.exp_le_exp.mpr hlog
  rw [hexp_eq, div_le_iff₀ (by positivity)] at hle
  have hsqrt : Real.sqrt Real.pi * Real.sqrt (2 * (m : ℝ)) = Real.sqrt (2 * Real.pi * (m : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    ring_nf
  calc
    (m.factorial : ℝ)
        ≤ Real.sqrt Real.pi * Real.exp (1 / (12 * (m : ℝ))) *
            (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := hle
    _ = Real.sqrt (2 * Real.pi * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m *
          Real.exp (1 / (12 * (m : ℝ))) := by
          rw [← hsqrt]; ring

/-- Exact identity `2 ^ (n * binEntropy2 (k / n)) = n^n / (k^k * (n - k)^(n - k))` for
`1 ≤ k ≤ n - 1`. -/
private theorem two_rpow_binEntropy2_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((k : ℝ) / (n : ℝ))) =
      (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 1 ≤ n - k := by omega
    positivity
  have h1sub : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    field_simp
  have hlog : (n : ℝ) * binEntropy2 ((k : ℝ) / (n : ℝ)) =
      Real.logb 2 ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) := by
    simp only [binEntropy2, h1sub, one_div_div]
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_div (by positivity) (by positivity),
      Real.logb_div (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_pow]
    have hkn_cast : (n : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) = ((n - k : ℕ) : ℝ) := by field_simp
    have hk_cast : (n : ℝ) * ((k : ℝ) / (n : ℝ)) = (k : ℝ) := by field_simp
    have hsum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sub (by omega)]; ring
    calc
      (n : ℝ) * ((k : ℝ) / (n : ℝ) * (Real.logb 2 (n : ℝ) - Real.logb 2 (k : ℝ)) +
          ((n - k : ℕ) : ℝ) / (n : ℝ) * (Real.logb 2 (n : ℝ) - Real.logb 2 ((n - k : ℕ) : ℝ)))
          = (k : ℝ) * (Real.logb 2 (n : ℝ) - Real.logb 2 (k : ℝ)) +
            ((n - k : ℕ) : ℝ) * (Real.logb 2 (n : ℝ) - Real.logb 2 ((n - k : ℕ) : ℝ)) := by
            rw [mul_add, ← mul_assoc, ← mul_assoc, hk_cast, hkn_cast]
      _ = ((k : ℝ) + ((n - k : ℕ) : ℝ)) * Real.logb 2 (n : ℝ) -
            ((k : ℝ) * Real.logb 2 (k : ℝ) +
              ((n - k : ℕ) : ℝ) * Real.logb 2 ((n - k : ℕ) : ℝ)) := by
            ring
      _ = (n : ℝ) * Real.logb 2 (n : ℝ) -
            ((k : ℝ) * Real.logb 2 (k : ℝ) +
              ((n - k : ℕ) : ℝ) * Real.logb 2 ((n - k : ℕ) : ℝ)) := by
            rw [hsum]
  rw [hlog, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

/-- Fact 2.5 (`fct:individual_binom`, `[cover2006elements, Lem. 17.5.1]`):
for `1 ≤ k ≤ n - 1`, `n.choose k ≥ 2 ^ (n * H(k/n)) / √(8 k (1 - k/n))`. -/
theorem choose_ge_two_pow_binEntropy_div_sqrt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * binEntropy2 ((k : ℝ) / (n : ℝ))) /
        Real.sqrt (8 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) ≤ (n.choose k : ℝ) := by
  rw [two_rpow_binEntropy2_eq hk1 hkn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 1 ≤ n - k := by omega
    positivity
  have h1sub : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]; field_simp
  -- Helper for the boundary case `k = 1` (and symmetrically `n - k = 1`).
  have hcase1 : ∀ m : ℕ, 2 ≤ m →
      (m : ℝ) ^ m / ((1 : ℝ) ^ 1 * ((m - 1 : ℕ) : ℝ) ^ (m - 1)) /
        Real.sqrt (8 * (1 : ℝ) * (1 - (1 : ℝ) / (m : ℝ))) ≤ (m : ℝ) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 := by omega
      positivity
    have hsub : 1 - (1 : ℝ) / (m : ℝ) = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]; field_simp; ring
    rw [hsub, pow_one, one_mul, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hpow_m : (m : ℝ) ^ m = (m : ℝ) * (m : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hpow_m, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hm_pos.le
    rw [← div_pow]
    -- Show `(m / (m - 1))^(m - 1) ≤ √(8 * (m - 1) / m)`.
    by_cases hm2 : m = 2
    · subst hm2
      rw [Real.le_sqrt (by positivity) (by positivity)]
      norm_num
    · by_cases hm3 : m = 3
      · subst hm3
        rw [Real.le_sqrt (by positivity) (by positivity)]
        norm_num
      · -- For `m ≥ 4`, square both sides: `(m / (m - 1))^(2m - 1) ≤ 8`.
        rw [Real.le_sqrt (by positivity) (by positivity)]
        have hsq : (((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1)) ^ 2 ≤
            8 * (1 : ℝ) * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ↔
            ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (2 * m - 1) ≤ 8 := by
          have hpow1 : (((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1)) ^ 2 *
              ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) =
              ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (2 * m - 1) := by
            rw [← pow_mul, ← pow_succ]
            congr 1; omega
          have hpos_r : (0 : ℝ) < (m : ℝ) / ((m - 1 : ℕ) : ℝ) := by positivity
          have hrhs : 8 * (1 : ℝ) * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
              ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) = 8 := by
            field_simp
          constructor
          · intro h
            have h' := mul_le_mul_of_nonneg_right h hpos_r.le
            rw [hpow1, hrhs] at h'
            exact h'
          · intro h
            have h' : (((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (m - 1)) ^ 2 *
                ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤
                8 * (1 : ℝ) * (((m - 1 : ℕ) : ℝ) / (m : ℝ)) *
                  ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
              rw [hpow1, hrhs]; exact h
            exact le_of_mul_le_mul_right h' hpos_r
        rw [hsq]
        by_cases hm14 : m < 14
        · interval_cases m <;> norm_num
        · push Not at hm14
          have hstep : (m : ℝ) / ((m - 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((m - 1 : ℕ) : ℝ)) := by
            have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
              rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
              exact hm1_pos.ne'
            have hadd : (m : ℝ) / ((m - 1 : ℕ) : ℝ) = 1 / ((m - 1 : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_sub (by omega)]; field_simp [hm1_ne]; ring
            rw [hadd]
            exact Real.add_one_le_exp _
          calc
            ((m : ℝ) / ((m - 1 : ℕ) : ℝ)) ^ (2 * m - 1)
                ≤ (Real.exp (1 / ((m - 1 : ℕ) : ℝ))) ^ (2 * m - 1) :=
                  pow_le_pow_left₀ (by positivity) hstep _
            _ = Real.exp (((2 * m - 1 : ℕ) : ℝ) * (1 / ((m - 1 : ℕ) : ℝ))) := by
                  rw [← Real.exp_nat_mul]
            _ ≤ Real.exp (3 * Real.log 2) := by
                  refine Real.exp_le_exp.mpr ?_
                  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
                  have hm14r : (13 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
                    have : 13 ≤ m - 1 := by omega
                    exact_mod_cast this
                  have hfrac : ((2 * m - 1 : ℕ) : ℝ) * (1 / ((m - 1 : ℕ) : ℝ)) ≤ 2 + 1 / 13 := by
                    rw [mul_one_div, div_le_iff₀ hm1_pos]
                    have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * ((m - 1 : ℕ) : ℝ) + 1 := by
                      have : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
                      exact_mod_cast this
                    rw [hcast]
                    nlinarith
                  linarith
            _ = 8 := by
                  rw [show (3 : ℝ) * Real.log 2 = Real.log (2 ^ (3 : ℕ)) by
                    rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
                  norm_num
  -- Actually handle `k = 1`, `n - k = 1`, and `k ≥ 2 ∧ n - k ≥ 2` cleanly!
  by_cases hk_eq1 : k = 1
  · subst hk_eq1
    simpa [Nat.choose_one_right] using hcase1 n (by omega)
  · by_cases hnk_eq1 : n - k = 1
    · have hk_val : k = n - 1 := by omega
      have hsymm : (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) /
          Real.sqrt (8 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) =
          (n : ℝ) ^ n / ((1 : ℝ) ^ 1 * ((n - 1 : ℕ) : ℝ) ^ (n - 1)) /
            Real.sqrt (8 * (1 : ℝ) * (1 - (1 : ℝ) / (n : ℝ))) := by
        rw [h1sub, hnk_eq1, hk_val]
        have hsub1 : 1 - (1 : ℝ) / (n : ℝ) = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [Nat.cast_sub (by omega)]; field_simp; ring
        rw [hsub1]
        congr 1
        · congr 1; ring
        · congr 1; ring
      rw [hsymm]
      have hch : n.choose k = n := by
        rw [hk_val, ← Nat.choose_symm (show n - 1 ≤ n by omega),
          show n - (n - 1) = 1 by omega, Nat.choose_one_right]
      rw [hch]
      exact hcase1 n (by omega)
    · -- Both `k ≥ 2` and `n - k ≥ 2`: Stirling gives `e^(-1/12) / √π > 1/2`.
      have hk2 : 2 ≤ k := by omega
      have hnk2 : 2 ≤ n - k := by omega
      have hch_eq : (n.choose k : ℝ) =
          (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
        have hcast : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
            (n.factorial : ℝ) := by
          exact_mod_cast (by linarith [hnat] : n.choose k * (k.factorial * (n - k).factorial) =
            n.factorial)
        exact eq_div_of_mul_eq (by positivity) hcast
      rw [hch_eq]
      have hfn := factorial_ge_stirling (m := n) (by omega)
      have hfk := factorial_le_stirling (m := k) (by omega)
      have hfnk := factorial_le_stirling (m := n - k) (by omega)
      have hden_pos : (0 : ℝ) < (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by positivity
      have hstir :
          (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) /
          ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
              Real.exp (1 / (12 * (k : ℝ)))) *
            (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n -
              k) *
              Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) ≤
          (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) :=
        div_le_div₀ (by positivity) hfn hden_pos
          (mul_le_mul hfk hfnk (by positivity) (by positivity))
      refine le_trans ?_ hstir
      -- Simplify the Stirling ratio and use `1 / (2 * √2) ≤ exp (-1/12) / √(2 * π)`, i.e. `exp
      -- (1/6) * π ≤ 4`.
      have hexp_sum : Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))) ≤
          Real.exp (1 / 12 : ℝ) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hnk2r : (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hnk2
        have h1 : 1 / (12 * (k : ℝ)) ≤ 1 / 24 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h2 : 1 / (12 * ((n - k : ℕ) : ℝ)) ≤ 1 / 24 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hconst : Real.sqrt (2 * Real.pi) * Real.exp (1 / 12 : ℝ) ≤ Real.sqrt 8 := by
        -- Square both sides: `2 * π * exp (1/6) ≤ 8`, i.e., `π * exp (1/6) ≤ 4`.
        -- Using `π < 3.15` (`Real.pi_lt_d2`) and `exp (1/6) ≤ (1 - 1/6)⁻¹ = 6/5 = 1.2`
        -- (`Real.exp_le_one_div_one_sub`):
        -- `3.15 * 1.2 = 3.78 ≤ 4`!!
        rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
          ← Real.exp_nat_mul]
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have hexp : Real.exp ((2 : ℕ) * (1 / 12 : ℝ)) ≤ 6 / 5 := by
          have h1 : (2 : ℕ) * (1 / 12 : ℝ) = 1 / 6 := by norm_num
          rw [h1]
          have h2 := Real.add_one_le_exp (-(1 / 6 : ℝ))
          have h3 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by linarith
          rw [Real.exp_neg] at h3
          have h4 := inv_anti₀ (by norm_num) h3
          simpa using h4
        nlinarith [Real.pi_pos]
      -- Assemble the algebra cleanly.
      have hpow_e : ((n : ℝ) / Real.exp 1) ^ n /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
          (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
        rw [div_pow, div_pow, div_pow]
        have he : (Real.exp 1) ^ k * (Real.exp 1) ^ (n - k) = (Real.exp 1) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [← he]
        field_simp
      have hsqrt_ratio :
          Real.sqrt (2 * Real.pi * (n : ℝ)) /
            (Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ))) =
          1 / (Real.sqrt (2 * Real.pi) * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))) := by
        rw [h1sub, Real.sqrt_mul (by positivity) (n : ℝ),
          Real.sqrt_mul (by positivity) (k : ℝ),
          Real.sqrt_mul (by positivity) ((n - k : ℕ) : ℝ),
          Real.sqrt_mul (by positivity) (((n - k : ℕ) : ℝ) / (n : ℝ)),
          Real.sqrt_div (by positivity)]
        have hsp : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
        have hsnk : Real.sqrt ((n - k : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnk_pos).ne'
        field_simp
      have hsqrt8 : Real.sqrt (8 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) =
          Real.sqrt 8 * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by
        rw [mul_assoc, Real.sqrt_mul (by norm_num)]
      have hlhs_rw :
          (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) /
          ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
              Real.exp (1 / (12 * (k : ℝ)))) *
            (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n -
              k) *
              Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) =
          ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) /
            (Real.sqrt (2 * Real.pi) * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) *
              (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) := by
        have h1 :
            (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) /
            ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
                Real.exp (1 / (12 * (k : ℝ)))) *
              (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n -
                k) *
                Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) =
            (Real.sqrt (2 * Real.pi * (n : ℝ)) /
              (Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)))) *
            (((n : ℝ) / Real.exp 1) ^ n /
              (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) /
            (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) := by
          ring
        rw [h1, hsqrt_ratio, hpow_e]
        ring
      rw [hlhs_rw, hsqrt8]
      have h1sub_pos : 0 < 1 - (k : ℝ) / (n : ℝ) := by rw [h1sub]; positivity
      have hden_pos1 : 0 < Real.sqrt (2 * Real.pi) * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) *
          (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) := by
        positivity
      refine div_le_div_of_nonneg_left (by positivity) hden_pos1 ?_
      have hden_le : Real.sqrt (2 * Real.pi) * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) *
          (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) ≤
          Real.sqrt 8 * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by
        calc
          Real.sqrt (2 * Real.pi) * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) *
              (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))
              ≤ Real.sqrt (2 * Real.pi) * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) *
                  Real.exp (1 / 12 : ℝ) := by
                gcongr
          _ = (Real.sqrt (2 * Real.pi) * Real.exp (1 / 12 : ℝ)) *
                Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by ring
          _ ≤ Real.sqrt 8 * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by gcongr
      exact hden_le

/-! ### Fact 2.6 (`fct:bin_interval`) & Fact 2.7 (`clm:bin_difference`) -/

/-- Exact ratio between consecutive binomial probabilities. -/
private theorem binPMF_succ_mul_eq {n : ℕ} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1)
    {k : ℕ} (hk : k + 1 ≤ n) :
    ((k + 1 : ℕ) : ℝ) * (1 - γ) * (binPMF n γ h0 h1 ⟨k + 1, by omega⟩).toReal =
      ((n - k : ℕ) : ℝ) * γ * (binPMF n γ h0 h1 ⟨k, by omega⟩).toReal := by
  rw [binPMF_apply_toReal, binPMF_apply_toReal]
  have hch : (k + 1 : ℕ) * n.choose (k + 1) = (n - k) * n.choose k := by
    have h := Nat.add_one_mul_choose_eq n k
    have h' : (n - k) * n.choose k = n.choose k * (n - k) := Nat.mul_comm _ _
    have h'' : (k + 1) * n.choose (k + 1) = n.choose (k + 1) * (k + 1) := Nat.mul_comm _ _
    -- Use `Nat.choose_succ_right_eq : n.choose (k + 1) * (k + 1) = n.choose k * (n - k)`.
    linarith [Nat.choose_succ_right_eq n k]
  have hch_r : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
      ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hch
  have hpow1 : (1 - γ) * (1 - γ) ^ (n - (k + 1)) = (1 - γ) ^ (n - k) := by
    rw [← pow_succ']
    congr 1; omega
  calc
    ((k + 1 : ℕ) : ℝ) * (1 - γ) * ((n.choose (k + 1) : ℝ) * γ ^ (k + 1) * (1 - γ) ^ (n - (k + 1)))
        = (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) * (γ * γ ^ k) *
            ((1 - γ) * (1 - γ) ^ (n - (k + 1))) := by
          rw [pow_succ']; ring
    _ = (((n - k : ℕ) : ℝ) * (n.choose k : ℝ)) * (γ * γ ^ k) * (1 - γ) ^ (n - k) := by
          rw [hch_r, hpow1]
    _ = ((n - k : ℕ) : ℝ) * γ * ((n.choose k : ℝ) * γ ^ k * (1 - γ) ^ (n - k)) := by ring

/-- Binomial unimodality: `p_k` increases for `k + 1 ≤ (n + 1) * γ` and decreases for
`(n + 1) * γ ≤ k + 1`. -/
private theorem binPMF_le_succ_of_le_mode {n : ℕ} {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    {k : ℕ} (hk : k + 1 ≤ n) (hle : ((k + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * γ) :
    (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal ≤
      (binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal := by
  have hrel := binPMF_succ_mul_eq h0.le h1.le hk
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (1 - γ) := by
    have : 0 < 1 - γ := sub_pos.mpr h1
    positivity
  have hcmp : ((k + 1 : ℕ) : ℝ) * (1 - γ) ≤ ((n - k : ℕ) : ℝ) * γ := by
    rw [Nat.cast_sub (by omega)]
    push_cast at hle ⊢
    nlinarith
  have hnonneg : 0 ≤ (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal := ENNReal.toReal_nonneg
  nlinarith

private theorem binPMF_succ_le_of_mode_le {n : ℕ} {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    {k : ℕ} (hk : k + 1 ≤ n) (hle : ((n + 1 : ℕ) : ℝ) * γ ≤ ((k + 1 : ℕ) : ℝ)) :
    (binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal ≤
      (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal := by
  have hrel := binPMF_succ_mul_eq h0.le h1.le hk
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (1 - γ) := by
    have : 0 < 1 - γ := sub_pos.mpr h1
    positivity
  have hcmp : ((n - k : ℕ) : ℝ) * γ ≤ ((k + 1 : ℕ) : ℝ) * (1 - γ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast at hle ⊢
    nlinarith
  have hnonneg : 0 ≤ (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal := ENNReal.toReal_nonneg
  nlinarith

/-- Every binomial point mass is maximized at `k₀ = min n ⌊(n + 1) * γ⌋`. -/
private theorem binPMF_le_mode {n : ℕ} {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (k : Fin (n + 1)) :
    (binPMF n γ h0.le h1.le k).toReal ≤
      (binPMF n γ h0.le h1.le ⟨min n (Nat.floor (((n + 1 : ℕ) : ℝ) * γ)), by omega⟩).toReal := by
  let k₀ : ℕ := min n (Nat.floor (((n + 1 : ℕ) : ℝ) * γ))
  have hk₀_le_n : k₀ ≤ n := Nat.min_le_left _ _
  have hk₀_le_floor : k₀ ≤ Nat.floor (((n + 1 : ℕ) : ℝ) * γ) := Nat.min_le_right _ _
  by_cases hle : (k : ℕ) ≤ k₀
  · -- Induction upward from `k` to `k₀`.
    have hup : ∀ (j : ℕ) (hj : (k : ℕ) + j ≤ k₀),
        (binPMF n γ h0.le h1.le k).toReal ≤
          (binPMF n γ h0.le h1.le ⟨(k : ℕ) + j, by omega⟩).toReal := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hstep := binPMF_le_succ_of_le_mode (n := n) h0 h1 (k := (k : ℕ) + j) (by omega) ?_
        · have hidx : (⟨(k : ℕ) + (j + 1), by omega⟩ : Fin (n + 1)) =
              ⟨(k : ℕ) + j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact le_trans (ih (by omega)) hstep
        · have h1' : (k : ℕ) + j + 1 ≤ Nat.floor (((n + 1 : ℕ) : ℝ) * γ) := by omega
          have h1r : (((k : ℕ) + j + 1 : ℕ) : ℝ) ≤ (Nat.floor (((n + 1 : ℕ) : ℝ) * γ) : ℝ) := by
            exact_mod_cast h1'
          exact le_trans h1r (Nat.floor_le (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * γ))
    have hfin : (⟨(k : ℕ) + (k₀ - (k : ℕ)), by omega⟩ : Fin (n + 1)) =
        ⟨min n (Nat.floor (((n + 1 : ℕ) : ℝ) * γ)), by omega⟩ :=
      Fin.ext (by dsimp [k₀]; omega)
    have hres := hup (k₀ - (k : ℕ)) (by omega)
    rwa [hfin] at hres
  · -- Induction downward from `k` to `k₀`.
    push Not at hle
    have hfloor_lt : Nat.floor (((n + 1 : ℕ) : ℝ) * γ) < (k : ℕ) := by
      have hk_le : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
      omega
    have hdown : ∀ (j : ℕ) (hj : k₀ + j ≤ n),
        (binPMF n γ h0.le h1.le ⟨k₀ + j, by omega⟩).toReal ≤
          (binPMF n γ h0.le h1.le ⟨k₀, by omega⟩).toReal := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hstep := binPMF_succ_le_of_mode_le (n := n) h0 h1 (k := k₀ + j) (by omega) ?_
        · have hidx : (⟨k₀ + (j + 1), by omega⟩ : Fin (n + 1)) =
              ⟨k₀ + j + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hidx]
          exact le_trans hstep (ih (by omega))
        · have hk₀_eq : k₀ = Nat.floor (((n + 1 : ℕ) : ℝ) * γ) := by
            have : Nat.floor (((n + 1 : ℕ) : ℝ) * γ) ≤ n := by
              have hk_le : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
              omega
            exact Nat.min_eq_right this
          rw [hk₀_eq]
          have hlt := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * γ)
          have hcast : ((Nat.floor (((n + 1 : ℕ) : ℝ) * γ) : ℝ) + 1) ≤
              ((Nat.floor (((n + 1 : ℕ) : ℝ) * γ) + j + 1 : ℕ) : ℝ) := by
            have : Nat.floor (((n + 1 : ℕ) : ℝ) * γ) + 1 ≤
                Nat.floor (((n + 1 : ℕ) : ℝ) * γ) + j + 1 := by omega
            have hr : ((Nat.floor (((n + 1 : ℕ) : ℝ) * γ) + 1 : ℕ) : ℝ) ≤
                ((Nat.floor (((n + 1 : ℕ) : ℝ) * γ) + j + 1 : ℕ) : ℝ) := by exact_mod_cast this
            rw [Nat.cast_add, Nat.cast_one] at hr
            exact hr
          linarith
    have hfin : (⟨k₀ + ((k : ℕ) - k₀), by omega⟩ : Fin (n + 1)) = k := by
      ext; dsimp; omega
    have hres := hdown ((k : ℕ) - k₀) (by have := Nat.lt_succ_iff.mp k.isLt; omega)
    rw [hfin] at hres
    exact hres

/-- Stirling upper bound on any interior binomial term `1 ≤ k ≤ n - 1`:
`Bin(n, γ)(k) ≤ 1 / √(2 k (1 - k/n))`. -/
private theorem binPMF_interior_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal ≤
      1 / Real.sqrt (2 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by
  rw [binPMF_apply_toReal]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have : 1 ≤ n - k := by omega
    positivity
  have h1γ : 0 < 1 - γ := sub_pos.mpr h1
  have h1sub : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega)]; field_simp
  -- Step 1: KL inequality `(n * γ / k)^k * (n * (1 - γ) / (n - k))^(n - k) ≤ 1`.
  have hkl : ((n : ℝ) * γ / (k : ℝ)) ^ k *
      ((n : ℝ) * (1 - γ) / ((n - k : ℕ) : ℝ)) ^ (n - k) ≤ 1 := by
    have hlog_le : Real.log (((n : ℝ) * γ / (k : ℝ)) ^ k *
        ((n : ℝ) * (1 - γ) / ((n - k : ℕ) : ℝ)) ^ (n - k)) ≤ 0 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      have h1' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) * γ / (k : ℝ) by positivity)
      have h2' := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (n : ℝ) * (1 - γ) / ((n - k : ℕ) : ℝ) by positivity)
      have hm1 : (k : ℝ) * Real.log ((n : ℝ) * γ / (k : ℝ)) ≤
          (k : ℝ) * ((n : ℝ) * γ / (k : ℝ) - 1) := mul_le_mul_of_nonneg_left h1' hk_pos.le
      have hm2 : ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) * (1 - γ) / ((n - k : ℕ) : ℝ)) ≤
          ((n - k : ℕ) : ℝ) * ((n : ℝ) * (1 - γ) / ((n - k : ℕ) : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left h2' hnk_pos.le
      have hr1 : (k : ℝ) * ((n : ℝ) * γ / (k : ℝ) - 1) = (n : ℝ) * γ - (k : ℝ) := by field_simp
      have hr2 : ((n - k : ℕ) : ℝ) * ((n : ℝ) * (1 - γ) / ((n - k : ℕ) : ℝ) - 1) =
          (n : ℝ) * (1 - γ) - ((n - k : ℕ) : ℝ) := by field_simp
      have hsum : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; ring
      linarith
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((n : ℝ) * γ / (k : ℝ)) ^ k *
        ((n : ℝ) * (1 - γ) / ((n - k : ℕ) : ℝ)) ^ (n - k))]
    simpa using Real.exp_le_exp.mpr hlog_le
  -- Step 2: Stirling upper bound on `n.choose k`:
  -- `n.choose k ≤ exp(1/12) / √(2π) * (n^n / (k^k (n-k)^(n-k))) / √(k(1-k/n))`.
  have hch_le : (n.choose k : ℝ) ≤
      ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) /
        Real.sqrt (2 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by
    have hch_eq : (n.choose k : ℝ) =
        (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
      have hcast : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
          (n.factorial : ℝ) := by
        exact_mod_cast (by linarith [hnat] : n.choose k * (k.factorial * (n - k).factorial) =
          n.factorial)
      exact eq_div_of_mul_eq (by positivity) hcast
    rw [hch_eq]
    have hfn := factorial_le_stirling (m := n) (by omega)
    have hfk := factorial_ge_stirling (m := k) (by omega)
    have hfnk := factorial_ge_stirling (m := n - k) (by omega)
    have hstir :
        (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) ≤
        (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
          Real.exp (1 / (12 * (n : ℝ)))) /
        ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
          (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) *
            (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) :=
      div_le_div₀ (by positivity) hfn (by positivity)
        (mul_le_mul hfk hfnk (by positivity) (by positivity))
    refine le_trans hstir ?_
    -- Check `exp(1/(12n)) / √(2π) ≤ 1 / √2`, i.e. `exp(1/12) ≤ √π` (square: `exp(1/6) ≤ 6/5 < 3 <
    -- π`).
    have hconst : Real.exp (1 / (12 * (n : ℝ))) ≤ Real.sqrt Real.pi := by
      have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hexp1 : Real.exp (1 / (12 * (n : ℝ))) ≤ Real.exp (1 / 12 : ℝ) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      refine le_trans hexp1 ?_
      rw [Real.le_sqrt (Real.exp_nonneg _) Real.pi_pos.le, ← Real.exp_nat_mul]
      have h2 := Real.add_one_le_exp (-(1 / 6 : ℝ))
      have h3 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by linarith
      rw [Real.exp_neg] at h3
      have h4 : Real.exp ((2 : ℕ) * (1 / 12 : ℝ)) ≤ 6 / 5 := by
        have h1' : (2 : ℕ) * (1 / 12 : ℝ) = 1 / 6 := by norm_num
        rw [h1']
        simpa using inv_anti₀ (by norm_num) h3
      linarith [Real.pi_gt_three]
    have hpow_e : ((n : ℝ) / Real.exp 1) ^ n /
        (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
        (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
      rw [div_pow, div_pow, div_pow]
      have he : (Real.exp 1) ^ k * (Real.exp 1) ^ (n - k) = (Real.exp 1) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [← he]
      field_simp
    have hsqrt_ratio :
        Real.sqrt (2 * Real.pi * (n : ℝ)) /
          (Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ))) =
        1 / (Real.sqrt Real.pi * Real.sqrt (2 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))) := by
      rw [h1sub, Real.sqrt_mul (by positivity) (n : ℝ),
        Real.sqrt_mul (by positivity) (k : ℝ),
        Real.sqrt_mul (by positivity) ((n - k : ℕ) : ℝ),
        show 2 * (k : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) =
          (2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) / (n : ℝ) by ring,
        Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity) ((n - k : ℕ) : ℝ),
        Real.sqrt_mul (by norm_num) (k : ℝ),
        Real.sqrt_mul (by norm_num) Real.pi]
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsk : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      have hsnk : Real.sqrt ((n - k : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnk_pos).ne'
      field_simp
    have hlhs_rw :
        (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
            Real.exp (1 / (12 * (n : ℝ)))) /
        ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
          (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) *
            (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) =
        (Real.exp (1 / (12 * (n : ℝ))) / Real.sqrt Real.pi) *
          (((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) /
            Real.sqrt (2 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))) := by
      have h1' :
          (Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n *
              Real.exp (1 / (12 * (n : ℝ)))) /
          ((Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) *
            (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) *
              (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) =
          (Real.sqrt (2 * Real.pi * (n : ℝ)) /
            (Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)))) *
          (((n : ℝ) / Real.exp 1) ^ n /
            (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) *
          Real.exp (1 / (12 * (n : ℝ))) := by ring
      rw [h1', hsqrt_ratio, hpow_e]
      ring
    rw [hlhs_rw]
    have hdiv1 : Real.exp (1 / (12 * (n : ℝ))) / Real.sqrt Real.pi ≤ 1 :=
      (div_le_one (Real.sqrt_pos.mpr Real.pi_pos)).mpr hconst
    exact mul_le_of_le_one_left (by positivity) hdiv1
  -- Step 3: Multiply by `γ^k * (1 - γ)^(n - k)` and apply `hkl`.
  have hprod :
      ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) *
        γ ^ k * (1 - γ) ^ (n - k) =
      ((n : ℝ) * γ / (k : ℝ)) ^ k * ((n : ℝ) * (1 - γ) / ((n - k : ℕ) : ℝ)) ^ (n - k) := by
    rw [div_pow, div_pow, mul_pow, mul_pow]
    have hn_pow : (n : ℝ) ^ k * (n : ℝ) ^ (n - k) = (n : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [← hn_pow]
    field_simp
  calc
    (n.choose k : ℝ) * γ ^ k * (1 - γ) ^ (n - k)
        ≤ (((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) /
            Real.sqrt (2 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))) *
          γ ^ k * (1 - γ) ^ (n - k) := by gcongr
    _ = (((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k))) *
          γ ^ k * (1 - γ) ^ (n - k)) /
          Real.sqrt (2 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by ring
    _ = (((n : ℝ) * γ / (k : ℝ)) ^ k *
          ((n : ℝ) * (1 - γ) / ((n - k : ℕ) : ℝ)) ^ (n - k)) /
          Real.sqrt (2 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by rw [hprod]
    _ ≤ 1 / Real.sqrt (2 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by gcongr

/-- Single-point upper bound for `Bin(n, γ)`: every point mass is at most
`2 / √(γ * (1 - γ) * n)`. -/
theorem binPMF_point_le {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (k : Fin (n + 1)) :
    (binPMF n γ h0.le h1.le k).toReal ≤ 2 / Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr h1
  have hV_pos : 0 < γ * (1 - γ) * (n : ℝ) := by positivity
  by_cases hV : γ * (1 - γ) * (n : ℝ) < 4
  · -- Trivial bound `p_k ≤ 1 < 2 / √(γ(1-γ)n)`.
    have hle1 : (binPMF n γ h0.le h1.le k).toReal ≤ 1 := by
      calc
        (binPMF n γ h0.le h1.le k).toReal ≤ (1 : ℝ≥0∞).toReal :=
          ENNReal.toReal_mono ENNReal.one_ne_top (_root_.PMF.coe_le_one _ _)
        _ = 1 := ENNReal.toReal_one
    have hsqrt_lt : Real.sqrt (γ * (1 - γ) * (n : ℝ)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have h2 : 1 ≤ 2 / Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hV_pos)]
      exact hsqrt_lt.le
    exact le_trans hle1 h2
  · push Not at hV
    -- Mode `k₀ = ⌊(n + 1) * γ⌋` satisfies `1 ≤ k₀ ≤ n - 1` and `2 k₀ (1 - k₀/n) ≥ γ(1-γ)n / 4`.
    have hng_ge : 4 ≤ (n : ℝ) * γ := by nlinarith
    have hn1g_ge : 4 ≤ (n : ℝ) * (1 - γ) := by nlinarith
    set k₀ : ℕ := Nat.floor (((n + 1 : ℕ) : ℝ) * γ) with hk₀_def
    have hk₀_ge1 : 1 ≤ k₀ := by
      have : ((1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * γ := by push_cast; nlinarith
      exact Nat.le_floor this
    have hk₀_le_n1 : k₀ + 1 ≤ n := by
      have hlt : ((n + 1 : ℕ) : ℝ) * γ < (n : ℝ) := by push_cast; nlinarith
      have : k₀ < n := (Nat.floor_lt (by positivity)).mpr hlt
      omega
    have hmin_eq : min n k₀ = k₀ := Nat.min_eq_right (by omega)
    have hmode := binPMF_le_mode h0 h1 k
    have hmode' : (binPMF n γ h0.le h1.le k).toReal ≤
        (binPMF n γ h0.le h1.le ⟨k₀, by omega⟩).toReal := by
      have hidx : (⟨min n (Nat.floor (((n + 1 : ℕ) : ℝ) * γ)), by omega⟩ : Fin (n + 1)) =
          ⟨k₀, by omega⟩ := Fin.ext (by dsimp; rw [← hk₀_def, hmin_eq])
      rwa [hidx] at hmode
    refine le_trans hmode' (le_trans (binPMF_interior_le hk₀_ge1 hk₀_le_n1 h0 h1) ?_)
    -- Compare denominators: `2 k₀ (1 - k₀/n) ≥ γ(1-γ)n / 4`.
    have hk₀_lb : (n : ℝ) * γ / 2 ≤ (k₀ : ℝ) := by
      have hlt : ((n + 1 : ℕ) : ℝ) * γ < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      push_cast at hlt
      linarith
    have hnk₀_lb : (n : ℝ) * (1 - γ) / 2 ≤ (n : ℝ) - (k₀ : ℝ) := by
      have hle : (k₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * γ := Nat.floor_le (by positivity)
      push_cast at hle
      linarith
    have hprod_lb : γ * (1 - γ) * (n : ℝ) / 4 ≤ 2 * (k₀ : ℝ) * (1 - (k₀ : ℝ) / (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1' : (n : ℝ) * γ / 2 * ((n : ℝ) * (1 - γ) / 2) ≤ (k₀ : ℝ) * ((n : ℝ) - (k₀ : ℝ)) :=
        mul_le_mul hk₀_lb hnk₀_lb (by positivity) (by positivity)
      have h2' : 2 * (k₀ : ℝ) * (1 - (k₀ : ℝ) / (n : ℝ)) =
          2 * ((k₀ : ℝ) * ((n : ℝ) - (k₀ : ℝ))) / (n : ℝ) := by field_simp
      rw [h2', le_div_iff₀ hn_pos]
      nlinarith
    have hsqrt_lb : Real.sqrt (γ * (1 - γ) * (n : ℝ)) / 2 ≤
        Real.sqrt (2 * (k₀ : ℝ) * (1 - (k₀ : ℝ) / (n : ℝ))) := by
      have h4 : Real.sqrt (γ * (1 - γ) * (n : ℝ) / 4) =
          Real.sqrt (γ * (1 - γ) * (n : ℝ)) / 2 := by
        rw [Real.sqrt_div hV_pos.le,
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [← h4]
      exact Real.sqrt_le_sqrt hprod_lb
    have hden_pos : 0 < Real.sqrt (2 * (k₀ : ℝ) * (1 - (k₀ : ℝ) / (n : ℝ))) :=
      Real.sqrt_pos.mpr (by linarith)
    rw [div_le_div_iff₀ hden_pos (Real.sqrt_pos.mpr hV_pos)]
    linarith

/-- Fact 2.6 (`fct:bin_interval`): for `γ ∈ (0, 1)`, `a < b`, and `n ≥ 1`,
`Pr[Bin(n, γ) ∈ [a, b]] ≤ 4 * ⌈b - a⌉ / √(γ(1 - γ)n)`. -/
theorem binPMF_Icc_le {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    {a b : ℝ} (hab : a < b) :
    ((binPMF n γ h0.le h1.le).toOuterMeasure {k | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}).toReal ≤
      4 * ((Int.ceil (b - a) : ℤ) : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
  classical
  rw [toOuterMeasure_apply_toReal]
  have hdec : (∑ k : Fin (n + 1),
        @ite ℝ (k ∈ ({k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} : Set (Fin (n + 1))))
          (Classical.propDecidable _) (binPMF n γ h0.le h1.le k).toReal 0) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) =>
        k ∈ ({k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} : Set (Fin (n + 1)))),
        (binPMF n γ h0.le h1.le k).toReal := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k _ => by split_ifs <;> rfl)
  rw [hdec]
  have h1γ : 0 < 1 - γ := sub_pos.mpr h1
  have hV_pos : 0 < γ * (1 - γ) * (n : ℝ) := by positivity
  -- At most `2 * ⌈b - a⌉` integers lie in `[a, b]`.
  have hcard : ((Finset.univ.filter (fun k : Fin (n + 1) =>
      k ∈ ({k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} : Set (Fin (n + 1))))).card : ℝ) ≤
      2 * ((Int.ceil (b - a) : ℤ) : ℝ) := by
    let S := Finset.univ.filter (fun k : Fin (n + 1) =>
      k ∈ ({k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} : Set (Fin (n + 1))))
    by_cases hS : S.Nonempty
    · obtain ⟨kmin, hkmin, hmin_le⟩ := S.exists_min_image Fin.val hS
      obtain ⟨kmax, hkmax, hmax_le⟩ := S.exists_max_image Fin.val hS
      have hsub : S.image Fin.val ⊆ Finset.Icc kmin.1 kmax.1 := by
        intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_Icc.mpr ⟨hmin_le k hk, hmax_le k hk⟩
      have hcard_le : S.card ≤ kmax.1 - kmin.1 + 1 := by
        have h1' : (S.image Fin.val).card = S.card :=
          Finset.card_image_of_injective S Fin.val_injective
        rw [← h1']
        exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
      have ha_min : a ≤ (kmin.1 : ℝ) := (Finset.mem_filter.mp hkmin).2.1
      have hb_max : (kmax.1 : ℝ) ≤ b := (Finset.mem_filter.mp hkmax).2.2
      have hmin_le_max : kmin.1 ≤ kmax.1 := hmin_le kmax hkmax
      have hdiff_r : ((kmax.1 - kmin.1 : ℕ) : ℝ) ≤ b - a := by
        rw [Nat.cast_sub hmin_le_max]
        linarith
      have hceil_ge1 : (1 : ℝ) ≤ ((Int.ceil (b - a) : ℤ) : ℝ) := by
        have : (1 : ℤ) ≤ Int.ceil (b - a) := Int.ceil_pos.mpr (sub_pos.mpr hab)
        exact_mod_cast this
      have hle_ceil : ((kmax.1 - kmin.1 : ℕ) : ℝ) ≤ ((Int.ceil (b - a) : ℤ) : ℝ) :=
        le_trans hdiff_r (Int.le_ceil _)
      have hcard_r : (S.card : ℝ) ≤ ((kmax.1 - kmin.1 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hceil_pos : (0 : ℝ) ≤ ((Int.ceil (b - a) : ℤ) : ℝ) := by
        have : (0 : ℤ) ≤ Int.ceil (b - a) := le_of_lt (Int.ceil_pos.mpr (sub_pos.mpr hab))
        exact_mod_cast this
      simp only [S] at hS
      rw [hS, Finset.card_empty, Nat.cast_zero]
      linarith
  calc
    ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) =>
        k ∈ ({k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} : Set (Fin (n + 1)))),
        (binPMF n γ h0.le h1.le k).toReal
        ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin (n + 1) =>
            k ∈ ({k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} : Set (Fin (n + 1)))),
            (2 / Real.sqrt (γ * (1 - γ) * (n : ℝ))) :=
          Finset.sum_le_sum (fun k _ => binPMF_point_le hn h0 h1 k)
    _ = ((Finset.univ.filter (fun k : Fin (n + 1) =>
            k ∈ ({k : Fin (n + 1) | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} : Set (Fin (n + 1))))).card : ℝ) *
          (2 / Real.sqrt (γ * (1 - γ) * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((Int.ceil (b - a) : ℤ) : ℝ)) * (2 / Real.sqrt (γ * (1 - γ) * (n : ℝ))) := by
          gcongr
    _ = 4 * ((Int.ceil (b - a) : ℤ) : ℝ) / Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by ring

/-- Exact variance of `Bin(n, γ)`: `∑ k, (k - n γ)^2 * Bin(n, γ)(k) = n γ (1 - γ)`. -/
private theorem binPMF_variance (n : ℕ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∑ k : Fin (n + 1), ((k : ℝ) - (n : ℝ) * γ) ^ 2 * (binPMF n γ h0 h1 k).toReal =
      (n : ℝ) * γ * (1 - γ) := by
  classical
  -- Express as expectation over `x ~ biasedProduct n γ` of `(∑_i (1_{x_i} - γ))^2`.
  have hsum_x :
      ∑ k : Fin (n + 1), ((k : ℝ) - (n : ℝ) * γ) ^ 2 * (binPMF n γ h0 h1 k).toReal =
      ∑ x : BitString n, ((weight x : ℝ) - (n : ℝ) * γ) ^ 2 *
        (biasedProduct n γ h0 h1 x).toReal := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := weightFin) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hbin : (binPMF n γ h0 h1 k).toReal =
        ∑ x ∈ Finset.univ.filter (fun x : BitString n => weightFin x = k),
          (biasedProduct n γ h0 h1 x).toReal := by
      rw [binPMF_apply_sum,
        ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [_root_.PMF.apply_ne_top]),
        Finset.sum_filter]
      congr 1; ext x
      by_cases h : weightFin x = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hwx : weight x = (k : ℕ) := congrArg Fin.val (Finset.mem_filter.mp hx).2
    rw [hwx]
  rw [hsum_x]
  -- Expand `(∑_i (1_{x_i} - γ))^2 = ∑_i ∑_j (1_{x_i} - γ)(1_{x_j} - γ)`.
  let c : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - γ
  have hmean : ∑ b : Bool, (biasedBit γ h0 h1 b).toReal * c b = 0 := by
    simp [biasedBit_apply_toReal, c]; ring
  have hvar1 : ∑ b : Bool, (biasedBit γ h0 h1 b).toReal * (c b * c b) = γ * (1 - γ) := by
    simp [biasedBit_apply_toReal, c]; ring
  have hsq_eq : ∀ x : BitString n, ((weight x : ℝ) - (n : ℝ) * γ) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, c (x i) * c (x j) := by
    intro x
    have hw : (weight x : ℝ) - (n : ℝ) * γ = ∑ i : Fin n, c (x i) := by
      rw [weight_eq_sum_toNat]
      simp only [c, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      congr 1
      push_cast
      refine Finset.sum_congr rfl (fun i _ => by cases x i <;> simp)
    rw [hw, sq, Finset.sum_mul]
    congr 1; ext i; rw [Finset.mul_sum]
  simp_rw [hsq_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      ∑ x : BitString n, ∑ j : Fin n, c (x i) * c (x j) * (biasedProduct n γ h0 h1 x).toReal =
      γ * (1 - γ) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · have hpi := sum_pi_mul_eval (fun _ : Fin n => biasedBit γ h0 h1) i (fun b => c b * c b)
      calc
        ∑ x : BitString n, c (x i) * c (x i) * (biasedProduct n γ h0 h1 x).toReal
            = ∑ x : BitString n, (pi (fun _ : Fin n => biasedBit γ h0 h1) x).toReal *
                (c (x i) * c (x i)) := by
              congr 1; ext x; rw [biasedProduct_apply_eq_pi, mul_comm]
        _ = ∑ b : Bool, (biasedBit γ h0 h1 b).toReal * (c b * c b) := hpi
        _ = γ * (1 - γ) := hvar1
    · intro j _ hji
      -- Independence of coordinates `i ≠ j` under `biasedProduct n γ`.
      have hfactor : ∀ x : BitString n,
          c (x i) * c (x j) * (biasedProduct n γ h0 h1 x).toReal =
          ∏ k : Fin n, (biasedBit γ h0 h1 (x k)).toReal *
            (if k = i then c (x k) else if k = j then c (x k) else 1) := by
        intro x
        rw [biasedProduct_apply_prod, ENNReal.toReal_prod, Finset.prod_mul_distrib]
        have h2 : ∏ k : Fin n, (if k = i then c (x k) else if k = j then c (x k) else 1) =
            c (x i) * c (x j) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hj_mem]
          simp only [↓reduceIte, hji]
          have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
              (if k = i then c (x k) else if k = j then c (x k) else 1) = 1 := by
            refine Finset.prod_eq_one (fun k hk => ?_)
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [hki, hkj]
          rw [hrest, mul_one]
        rw [h2, mul_comm]
      simp_rw [hfactor]
      rw [← Fintype.prod_sum (fun k b =>
        (biasedBit γ h0 h1 b).toReal * (if k = i then c b else if k = j then c b else 1))]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa using hmean
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Right-tail helper for `abs_binPMF_succ_sub_le`. -/
private theorem abs_binPMF_succ_sub_le_right {n : ℕ} {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    {k : ℕ} (hk : k + 1 ≤ n) (hV : 32 ≤ γ * (1 - γ) * (n : ℝ))
    (ht : 2 * Real.sqrt (γ * (1 - γ) * (n : ℝ)) < ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * γ) :
    (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal *
        (((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * γ) / (((k + 1 : ℕ) : ℝ) * (1 - γ)) ≤
      32 / (γ * (1 - γ) * (n : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr h1
  have hV_pos : 0 < γ * (1 - γ) * (n : ℝ) := by linarith
  have hsqrtV_ge : 4 ≤ Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) hV_pos.le]; linarith
  have hvar := binPMF_variance n h0.le h1.le
  set pk : ℝ := (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal with hpk_def
  set t : ℝ := ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * γ with ht_def
  have hpk_nonneg : 0 ≤ pk := ENNReal.toReal_nonneg
  have hk_gt : (n : ℝ) * γ + 1 < (k : ℝ) := by
    rw [ht_def] at ht; push_cast at ht; linarith
  set d : ℝ := (k : ℝ) - (n : ℝ) * γ with hd_def
  have hd_ge : Real.sqrt (γ * (1 - γ) * (n : ℝ)) ≤ d := by
    rw [hd_def]; rw [ht_def] at ht; push_cast at ht; linarith
  have hd_pos : 0 < d := by linarith
  have ht_le_2d : t ≤ 2 * d := by
    rw [ht_def] at ht; rw [hd_def, ht_def]; push_cast at ht ⊢; linarith
  set m : ℕ := Nat.ceil ((n : ℝ) * γ + d / 2) with hm_def
  have hm_ge_mode : ((n + 1 : ℕ) : ℝ) * γ ≤ (m : ℝ) + 1 := by
    have : (n : ℝ) * γ + d / 2 ≤ (m : ℝ) := Nat.le_ceil _
    push_cast; linarith
  have hm_le_k : m ≤ k := by
    have : (n : ℝ) * γ + d / 2 ≤ (k : ℝ) := by rw [hd_def]; linarith
    exact Nat.ceil_le.mpr this
  have hp_ge : ∀ (j : ℕ), m ≤ j → (hjk : j ≤ k) →
      pk ≤ (binPMF n γ h0.le h1.le ⟨j, by omega⟩).toReal := by
    intro j hmj hjk
    have hstep : ∀ (s : ℕ) (hs : j + s ≤ k),
        (binPMF n γ h0.le h1.le ⟨j + s, by omega⟩).toReal ≤
          (binPMF n γ h0.le h1.le ⟨j, by omega⟩).toReal := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        have hidx : (⟨j + (s + 1), by omega⟩ : Fin (n + 1)) =
            ⟨j + s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        refine le_trans (binPMF_succ_le_of_mode_le (n := n) h0 h1 (k := j + s) (by omega) ?_)
          (ih (by omega))
        have hmj_r : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmj
        push_cast at hm_ge_mode ⊢
        linarith [Nat.cast_nonneg (α := ℝ) s]
    have hfin : (⟨j + (k - j), by omega⟩ : Fin (n + 1)) = ⟨k, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hres := hstep (k - j) (by omega)
    rwa [hfin, ← hpk_def] at hres
  let I : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun j : Fin (n + 1) => m ≤ j.1 ∧ j.1 ≤ k)
  have hI_card : d / 2 ≤ (I.card : ℝ) := by
    have hcard : I.card = k - m + 1 := by
      have hbij : I.card = (Finset.Icc m k).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro a ha
          obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp ha
          exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩, rfl⟩
      rw [hbij, Nat.card_Icc]; omega
    rw [hcard]
    have hm_lt : (m : ℝ) < (n : ℝ) * γ + d / 2 + 1 :=
      Nat.ceil_lt_add_one (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h0.le])
    have hcast : ((k - m + 1 : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hm_le_k, Nat.cast_one]
    rw [hcast]
    linarith
  have hsum_I : (d / 2) * ((d / 2) ^ 2 * pk) ≤ (n : ℝ) * γ * (1 - γ) := by
    rw [← hvar]
    calc
      (d / 2) * ((d / 2) ^ 2 * pk) ≤ (I.card : ℝ) * ((d / 2) ^ 2 * pk) := by
        gcongr
      _ = ∑ _j ∈ I, (d / 2) ^ 2 * pk := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ I, ((j : ℝ) - (n : ℝ) * γ) ^ 2 * (binPMF n γ h0.le h1.le j).toReal := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        obtain ⟨hmj, hjk⟩ := (Finset.mem_filter.mp hj).2
        have hdj : d / 2 ≤ (j : ℝ) - (n : ℝ) * γ := by
          have h1' : (n : ℝ) * γ + d / 2 ≤ (m : ℝ) := Nat.le_ceil _
          have h2' : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmj
          linarith
        exact mul_le_mul (pow_le_pow_left₀ (by linarith) hdj 2) (hp_ge j.1 hmj hjk)
          ENNReal.toReal_nonneg (by positivity)
      _ ≤ ∑ j : Fin (n + 1), ((j : ℝ) - (n : ℝ) * γ) ^ 2 *
            (binPMF n γ h0.le h1.le j).toReal :=
        Finset.sum_le_univ_sum_of_nonneg (fun j => mul_nonneg (sq_nonneg _)
          ENNReal.toReal_nonneg)
  have hpk_t : pk * t ≤ 16 := by
    have hd_sq : γ * (1 - γ) * (n : ℝ) ≤ d ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd_ge 2
      rwa [Real.sq_sqrt hV_pos.le] at this
    have hpk_d : pk * d ≤ 8 := by
      have h1' : (pk * d) * d ^ 2 ≤ 8 * ((n : ℝ) * γ * (1 - γ)) := by
        have h8 : (pk * d) * d ^ 2 = 8 * ((d / 2) * ((d / 2) ^ 2 * pk)) := by ring
        rw [h8]
        exact mul_le_mul_of_nonneg_left hsum_I (by norm_num)
      have h2' : 8 * ((n : ℝ) * γ * (1 - γ)) ≤ 8 * d ^ 2 := by
        have hEq : (n : ℝ) * γ * (1 - γ) = γ * (1 - γ) * (n : ℝ) := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hd_sq (by norm_num)
      exact le_of_mul_le_mul_right (le_trans h1' h2') (pow_pos hd_pos 2)
    calc
      pk * t ≤ pk * (2 * d) := mul_le_mul_of_nonneg_left ht_le_2d hpk_nonneg
      _ = 2 * (pk * d) := by ring
      _ ≤ 2 * 8 := mul_le_mul_of_nonneg_left hpk_d (by norm_num)
      _ = 16 := by norm_num
  have hden : γ * (1 - γ) * (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (1 - γ) := by
    have hng : (n : ℝ) * γ ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hk_gt]
    calc
      γ * (1 - γ) * (n : ℝ) = ((n : ℝ) * γ) * (1 - γ) := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (1 - γ) := mul_le_mul_of_nonneg_right hng h1γ.le
  calc
    pk * t / (((k + 1 : ℕ) : ℝ) * (1 - γ)) ≤ 16 / (γ * (1 - γ) * (n : ℝ)) :=
      div_le_div₀ (by norm_num) hpk_t hV_pos hden
    _ ≤ 32 / (γ * (1 - γ) * (n : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) hV_pos.le

/-- Left-tail helper for `abs_binPMF_succ_sub_le`. -/
private theorem abs_binPMF_succ_sub_le_left {n : ℕ} {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    {k : ℕ} (hk : k + 1 ≤ n) (hV : 32 ≤ γ * (1 - γ) * (n : ℝ))
    (ht : 2 * Real.sqrt (γ * (1 - γ) * (n : ℝ)) < -(((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * γ)) :
    (binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal *
        (-(((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * γ)) / (((n - k : ℕ) : ℝ) * γ) ≤
      32 / (γ * (1 - γ) * (n : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr h1
  have hV_pos : 0 < γ * (1 - γ) * (n : ℝ) := by linarith
  have hsqrtV_ge : 4 ≤ Real.sqrt (γ * (1 - γ) * (n : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) hV_pos.le]; linarith
  have hvar := binPMF_variance n h0.le h1.le
  set pk1 : ℝ := (binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal with hpk1_def
  set t : ℝ := ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * γ with ht_def
  have hpk1_nonneg : 0 ≤ pk1 := ENNReal.toReal_nonneg
  set d : ℝ := (n : ℝ) * γ - ((k + 1 : ℕ) : ℝ) with hd_def
  have hd_ge : Real.sqrt (γ * (1 - γ) * (n : ℝ)) ≤ d := by
    rw [hd_def]; rw [ht_def] at ht; push_cast at ht ⊢; linarith
  have hd_pos : 0 < d := by linarith
  have hnt_le_2d : -t ≤ 2 * d := by
    rw [ht_def] at ht; rw [hd_def, ht_def]; push_cast at ht ⊢; linarith
  set m : ℕ := Nat.floor ((n : ℝ) * γ - d / 2) with hm_def
  have hm_ge_k1 : k + 1 ≤ m := by
    have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * γ - d / 2 := by rw [hd_def]; linarith
    exact Nat.le_floor this
  have hm_le_n : m ≤ n := by
    have : (n : ℝ) * γ - d / 2 ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le this
  have hm_le_r : (m : ℝ) ≤ (n : ℝ) * γ - d / 2 := by
    refine Nat.floor_le ?_
    have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * γ - d / 2 := by rw [hd_def]; linarith
    linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
  have hp_ge : ∀ (j : ℕ), k + 1 ≤ j → (hjm : j ≤ m) →
      pk1 ≤ (binPMF n γ h0.le h1.le ⟨j, by omega⟩).toReal := by
    intro j hk1j hjm
    have hstep : ∀ (s : ℕ) (hs : k + 1 + s ≤ m),
        pk1 ≤ (binPMF n γ h0.le h1.le ⟨k + 1 + s, by omega⟩).toReal := by
      intro s
      induction s with
      | zero => intro _; simp [hpk1_def]
      | succ s ih =>
        intro hs
        have hidx : (⟨k + 1 + (s + 1), by omega⟩ : Fin (n + 1)) =
            ⟨k + 1 + s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        refine le_trans (ih (by omega))
          (binPMF_le_succ_of_le_mode (n := n) h0 h1 (k := k + 1 + s) (by omega) ?_)
        have h1' : ((k + 1 + s + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs
        push_cast at h1' ⊢
        linarith
    have hfin : (⟨k + 1 + (j - (k + 1)), by omega⟩ : Fin (n + 1)) = ⟨j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hres := hstep (j - (k + 1)) (by omega)
    rwa [hfin] at hres
  let I : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun j : Fin (n + 1) => k + 1 ≤ j.1 ∧ j.1 ≤ m)
  have hI_card : d / 2 ≤ (I.card : ℝ) := by
    have hcard : I.card = m - (k + 1) + 1 := by
      have hbij : I.card = (Finset.Icc (k + 1) m).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro a ha
          obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp ha
          exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩, rfl⟩
      rw [hbij, Nat.card_Icc]; omega
    rw [hcard]
    have hm_gt : (n : ℝ) * γ - d / 2 - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one ((n : ℝ) * γ - d / 2)
      linarith
    have hcast : ((m - (k + 1) + 1 : ℕ) : ℝ) = (m : ℝ) - ((k + 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hm_ge_k1, Nat.cast_one]
    rw [hcast]
    linarith [hd_def]
  have hsum_I : (d / 2) * ((d / 2) ^ 2 * pk1) ≤ (n : ℝ) * γ * (1 - γ) := by
    rw [← hvar]
    calc
      (d / 2) * ((d / 2) ^ 2 * pk1) ≤ (I.card : ℝ) * ((d / 2) ^ 2 * pk1) := by
        gcongr
      _ = ∑ _j ∈ I, (d / 2) ^ 2 * pk1 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ I, ((j : ℝ) - (n : ℝ) * γ) ^ 2 * (binPMF n γ h0.le h1.le j).toReal := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        obtain ⟨hk1j, hjm⟩ := (Finset.mem_filter.mp hj).2
        have hdj : d / 2 ≤ (n : ℝ) * γ - (j : ℝ) := by
          have h2' : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast hjm
          linarith
        have hsq : (d / 2) ^ 2 ≤ ((j : ℝ) - (n : ℝ) * γ) ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) hdj 2
          nlinarith
        exact mul_le_mul hsq (hp_ge j.1 hk1j hjm) ENNReal.toReal_nonneg (by positivity)
      _ ≤ ∑ j : Fin (n + 1), ((j : ℝ) - (n : ℝ) * γ) ^ 2 *
            (binPMF n γ h0.le h1.le j).toReal :=
        Finset.sum_le_univ_sum_of_nonneg (fun j => mul_nonneg (sq_nonneg _)
          ENNReal.toReal_nonneg)
  have hpk1_t : pk1 * (-t) ≤ 16 := by
    have hd_sq : γ * (1 - γ) * (n : ℝ) ≤ d ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hd_ge 2
      rwa [Real.sq_sqrt hV_pos.le] at this
    have hpk1_d : pk1 * d ≤ 8 := by
      have h1' : (pk1 * d) * d ^ 2 ≤ 8 * ((n : ℝ) * γ * (1 - γ)) := by
        have h8 : (pk1 * d) * d ^ 2 = 8 * ((d / 2) * ((d / 2) ^ 2 * pk1)) := by ring
        rw [h8]
        exact mul_le_mul_of_nonneg_left hsum_I (by norm_num)
      have h2' : 8 * ((n : ℝ) * γ * (1 - γ)) ≤ 8 * d ^ 2 := by
        have hEq : (n : ℝ) * γ * (1 - γ) = γ * (1 - γ) * (n : ℝ) := by ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_left hd_sq (by norm_num)
      exact le_of_mul_le_mul_right (le_trans h1' h2') (pow_pos hd_pos 2)
    calc
      pk1 * (-t) ≤ pk1 * (2 * d) := mul_le_mul_of_nonneg_left hnt_le_2d hpk1_nonneg
      _ = 2 * (pk1 * d) := by ring
      _ ≤ 2 * 8 := mul_le_mul_of_nonneg_left hpk1_d (by norm_num)
      _ = 16 := by norm_num
  have hden : γ * (1 - γ) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) * γ := by
    have hng : (n : ℝ) * (1 - γ) ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * γ := by linarith only [hd_def, hd_pos]
      have hk_le : (k : ℝ) ≤ (n : ℝ) * γ := by
        rw [Nat.cast_add, Nat.cast_one] at hk1_le; linarith only [hk1_le]
      linarith only [hk_le]
    calc
      γ * (1 - γ) * (n : ℝ) = ((n : ℝ) * (1 - γ)) * γ := by ring
      _ ≤ ((n - k : ℕ) : ℝ) * γ := mul_le_mul_of_nonneg_right hng h0.le
  calc
    pk1 * (-t) / (((n - k : ℕ) : ℝ) * γ) ≤ 16 / (γ * (1 - γ) * (n : ℝ)) :=
      div_le_div₀ (by norm_num) hpk1_t hV_pos hden
    _ ≤ 32 / (γ * (1 - γ) * (n : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) hV_pos.le

/-- Adjacent-step bound for `Bin(n, γ)`:
`|Bin(n, γ)(k + 1) - Bin(n, γ)(k)| ≤ 32 / (γ (1 - γ) n)`. -/
private theorem abs_binPMF_succ_sub_le {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    {k : ℕ} (hk : k + 1 ≤ n) :
    |(binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal -
      (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal| ≤
      32 / (γ * (1 - γ) * (n : ℝ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr h1
  have hV_pos : 0 < γ * (1 - γ) * (n : ℝ) := by positivity
  by_cases hV : γ * (1 - γ) * (n : ℝ) < 32
  · have hle1 : |(binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal -
        (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal| ≤ 1 := by
      have ha0 : 0 ≤ (binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal := ENNReal.toReal_nonneg
      have hb0 : 0 ≤ (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal := ENNReal.toReal_nonneg
      have ha1 : (binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal ≤ 1 := by
        calc
          (binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal ≤ (1 : ℝ≥0∞).toReal :=
            ENNReal.toReal_mono ENNReal.one_ne_top (_root_.PMF.coe_le_one _ _)
          _ = 1 := ENNReal.toReal_one
      have hb1 : (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal ≤ 1 := by
        calc
          (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal ≤ (1 : ℝ≥0∞).toReal :=
            ENNReal.toReal_mono ENNReal.one_ne_top (_root_.PMF.coe_le_one _ _)
          _ = 1 := ENNReal.toReal_one
      rw [abs_le]; constructor <;> linarith
    have h1_le : 1 ≤ 32 / (γ * (1 - γ) * (n : ℝ)) := (one_le_div hV_pos).mpr hV.le
    exact le_trans hle1 h1_le
  · push Not at hV
    set pk : ℝ := (binPMF n γ h0.le h1.le ⟨k, by omega⟩).toReal with hpk_def
    set pk1 : ℝ := (binPMF n γ h0.le h1.le ⟨k + 1, by omega⟩).toReal with hpk1_def
    set t : ℝ := ((k + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * γ with ht_def
    have hpk_nonneg : 0 ≤ pk := ENNReal.toReal_nonneg
    have hpk1_nonneg : 0 ≤ pk1 := ENNReal.toReal_nonneg
    have hrel : ((k + 1 : ℕ) : ℝ) * (1 - γ) * pk1 = ((n - k : ℕ) : ℝ) * γ * pk :=
      binPMF_succ_mul_eq h0.le h1.le hk
    have hdiff1 : pk1 - pk = pk * (-t) / (((k + 1 : ℕ) : ℝ) * (1 - γ)) := by
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (1 - γ) := by positivity
      rw [eq_div_iff hpos.ne']
      have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      rw [ht_def]
      push_cast at hrel ⊢
      rw [hsub] at hrel
      nlinarith
    have hdiff2 : pk1 - pk = pk1 * (-t) / (((n - k : ℕ) : ℝ) * γ) := by
      have hpos : (0 : ℝ) < ((n - k : ℕ) : ℝ) * γ := by
        have : 1 ≤ n - k := by omega
        positivity
      rw [eq_div_iff hpos.ne']
      have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
      rw [ht_def]
      push_cast at hrel ⊢
      rw [hsub] at hrel ⊢
      nlinarith
    have habs1 : |pk1 - pk| = pk * |t| / (((k + 1 : ℕ) : ℝ) * (1 - γ)) := by
      rw [hdiff1, abs_div, abs_mul, abs_neg, abs_of_nonneg hpk_nonneg,
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) * (1 - γ))]
    have habs2 : |pk1 - pk| = pk1 * |t| / (((n - k : ℕ) : ℝ) * γ) := by
      have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
        have : 1 ≤ n - k := by omega
        positivity
      rw [hdiff2, abs_div, abs_mul, abs_neg, abs_of_nonneg hpk1_nonneg,
        abs_of_pos (by positivity : (0 : ℝ) < ((n - k : ℕ) : ℝ) * γ)]
    change |pk1 - pk| ≤ 32 / (γ * (1 - γ) * (n : ℝ))
    by_cases ht : |t| ≤ 2 * Real.sqrt (γ * (1 - γ) * (n : ℝ))
    · have hpk_le : pk ≤ 2 / Real.sqrt (γ * (1 - γ) * (n : ℝ)) := binPMF_point_le hn h0 h1 _
      have hpk1_le : pk1 ≤ 2 / Real.sqrt (γ * (1 - γ) * (n : ℝ)) := binPMF_point_le hn h0 h1 _
      by_cases hhalf : (n : ℝ) * γ / 2 ≤ ((k + 1 : ℕ) : ℝ)
      · rw [habs1]
        have hden : γ * (1 - γ) * (n : ℝ) / 2 ≤ ((k + 1 : ℕ) : ℝ) * (1 - γ) := by nlinarith
        have hnum : pk * |t| ≤ 4 := by
          have h1' := mul_le_mul hpk_le ht (abs_nonneg _) (by positivity)
          have h2' : 2 / Real.sqrt (γ * (1 - γ) * (n : ℝ)) *
              (2 * Real.sqrt (γ * (1 - γ) * (n : ℝ))) = 4 := by
            have hs : Real.sqrt (γ * (1 - γ) * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
            field_simp; ring
          linarith
        calc
          pk * |t| / (((k + 1 : ℕ) : ℝ) * (1 - γ)) ≤ 4 / (γ * (1 - γ) * (n : ℝ) / 2) :=
            div_le_div₀ (by norm_num) hnum (by positivity) hden
          _ = 8 / (γ * (1 - γ) * (n : ℝ)) := by field_simp; ring
          _ ≤ 32 / (γ * (1 - γ) * (n : ℝ)) := by gcongr; norm_num
      · push Not at hhalf
        rw [habs2]
        have hnk_ge : (n : ℝ) * (1 - γ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          push_cast at hhalf
          nlinarith
        have hden : γ * (1 - γ) * (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) * γ := by nlinarith
        have hnum : pk1 * |t| ≤ 4 := by
          have h1' := mul_le_mul hpk1_le ht (abs_nonneg _) (by positivity)
          have h2' : 2 / Real.sqrt (γ * (1 - γ) * (n : ℝ)) *
              (2 * Real.sqrt (γ * (1 - γ) * (n : ℝ))) = 4 := by
            have hs : Real.sqrt (γ * (1 - γ) * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hV_pos).ne'
            field_simp; ring
          linarith
        calc
          pk1 * |t| / (((n - k : ℕ) : ℝ) * γ) ≤ 4 / (γ * (1 - γ) * (n : ℝ) / 2) :=
            div_le_div₀ (by norm_num) hnum (by positivity) hden
          _ = 8 / (γ * (1 - γ) * (n : ℝ)) := by field_simp; ring
          _ ≤ 32 / (γ * (1 - γ) * (n : ℝ)) := by gcongr; norm_num
    · push Not at ht
      rcases le_or_gt 0 t with ht_pos | ht_neg
      · rw [abs_of_nonneg ht_pos] at ht
        rw [habs1, abs_of_nonneg ht_pos]
        exact abs_binPMF_succ_sub_le_right h0 h1 hk hV ht
      · rw [abs_of_neg ht_neg] at ht
        rw [habs2, abs_of_neg ht_neg]
        exact abs_binPMF_succ_sub_le_left h0 h1 hk hV ht

/-- Fact 2.7 (`clm:bin_difference`):
`|Bin(n, γ)(a) - Bin(n, γ)(b)| ≤ 32 * |b - a| / (γ (1 - γ) n)`. -/
theorem abs_binPMF_sub_le {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1)
    (a b : Fin (n + 1)) :
    |(binPMF n γ h0.le h1.le a).toReal - (binPMF n γ h0.le h1.le b).toReal| ≤
      32 * |(b : ℝ) - (a : ℝ)| / (γ * (1 - γ) * (n : ℝ)) := by
  have htele : ∀ (x y : Fin (n + 1)), (x : ℕ) ≤ (y : ℕ) →
      |(binPMF n γ h0.le h1.le x).toReal - (binPMF n γ h0.le h1.le y).toReal| ≤
        32 * ((y : ℝ) - (x : ℝ)) / (γ * (1 - γ) * (n : ℝ)) := by
    intro x y hxy
    have hstep : ∀ (s : ℕ) (hs : (x : ℕ) + s ≤ n),
        |(binPMF n γ h0.le h1.le x).toReal -
          (binPMF n γ h0.le h1.le ⟨(x : ℕ) + s, by omega⟩).toReal| ≤
          32 * (s : ℝ) / (γ * (1 - γ) * (n : ℝ)) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        have h1' := ih (by omega)
        have h2' := abs_binPMF_succ_sub_le hn h0 h1 (k := (x : ℕ) + s) (by omega)
        have hidx : (⟨(x : ℕ) + (s + 1), by omega⟩ : Fin (n + 1)) =
            ⟨(x : ℕ) + s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        have htri : |(binPMF n γ h0.le h1.le x).toReal -
            (binPMF n γ h0.le h1.le ⟨(x : ℕ) + s + 1, by omega⟩).toReal| ≤
            |(binPMF n γ h0.le h1.le x).toReal -
              (binPMF n γ h0.le h1.le ⟨(x : ℕ) + s, by omega⟩).toReal| +
            |(binPMF n γ h0.le h1.le ⟨(x : ℕ) + s + 1, by omega⟩).toReal -
              (binPMF n γ h0.le h1.le ⟨(x : ℕ) + s, by omega⟩).toReal| := by
          rw [abs_sub_comm (binPMF n γ h0.le h1.le ⟨(x : ℕ) + s + 1, by omega⟩).toReal]
          exact abs_sub_le _ _ _
        have hadd : 32 * (s : ℝ) / (γ * (1 - γ) * (n : ℝ)) +
            32 / (γ * (1 - γ) * (n : ℝ)) =
            32 * ((s + 1 : ℕ) : ℝ) / (γ * (1 - γ) * (n : ℝ)) := by
          push_cast; ring
        linarith
    have hfin : (⟨(x : ℕ) + ((y : ℕ) - (x : ℕ)), by
        have := Nat.lt_succ_iff.mp y.isLt; omega⟩ : Fin (n + 1)) = y := by
      ext; dsimp; omega
    have hcast : (((y : ℕ) - (x : ℕ) : ℕ) : ℝ) = (y : ℝ) - (x : ℝ) := Nat.cast_sub hxy
    have hres := hstep ((y : ℕ) - (x : ℕ)) (by have := Nat.lt_succ_iff.mp y.isLt; omega)
    simpa [hfin, hcast] using hres
  rcases le_total (a : ℕ) (b : ℕ) with hab | hba
  · have hnonneg : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (by exact_mod_cast hab)
    rw [abs_of_nonneg hnonneg]
    exact htele a b hab
  · have hnonneg : (0 : ℝ) ≤ (a : ℝ) - (b : ℝ) := sub_nonneg.mpr (by exact_mod_cast hba)
    rw [abs_sub_comm (binPMF n γ h0.le h1.le a).toReal, abs_sub_comm (b : ℝ),
      abs_of_nonneg hnonneg]
    exact htele b a hba


end

end Papers.arxiv_2511_14127
