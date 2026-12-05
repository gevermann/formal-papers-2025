module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.CompactBump

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Decay, Compact Fourier Support, and Exact Block-Diagonality (`arXiv:2512.10247`, Section 4.2)

This module proves the subexponential decay bound, tail integral bound, compact Fourier support
`[-Δ, Δ]` (via iterated tent-density convolution and Fourier inversion), and Lemma "Exactly
block-diagonal" for the repaired BMNS bump function `compactBump` (`lem:compact_bump`, Section 4.2
of `arXiv:2512.10247`).

## Main results

* `compactBump_decay_bound`: subexponential decay bound for `t ≥ exp(1 / √2) / Δ`.
* `exists_tail_integral_compactBump_bound`: tail integral bound used in Appendix A.
* `fourierTransform_compactBumpC_eq_zero`, `fourierTransform_compactBumpC_zero`: compact Fourier
  support `[-Δ, Δ]` and `f̂_Δ(0) = 1`.
* `compact_bump_properties`: full repaired Lemma `lem:compact_bump`.
* `exactly_block_diagonal_compactBump`: Lemma "Exactly block-diagonal" (Section 4.2).
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator FourierTransform
open Matrix MeasureTheory

section DecayBound

/-- Elementary Stirling upper bound `m! ≤ e * m * (m / e)^m` for all `m ≥ 1`. -/
private theorem factorial_le_exp_mul_pow {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, pow_one]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he]
      rfl
    | succ j =>
      set n : ℕ := j + 1
      have hn : 1 ≤ n := by omega
      have ih' := ih hn
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hstep : Real.exp 1 ≤ (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n + 1) := by
        have hpos : (0 : ℝ) < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        have hinv : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) =
            -Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        have hlb : 1 ≤ ((n + 1 : ℕ) : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
          have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rwa [mul_one_div_cancel hne] at hmul
        calc
          Real.exp 1 ≤ Real.exp (((n + 1 : ℕ) : ℝ) * Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))) :=
            Real.exp_le_exp.mpr hlb
          _ = (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ (n + 1) := by
            rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [hfac]
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      calc
        ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)
          ≤ ((n + 1 : ℕ) : ℝ) * (Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) :=
            mul_le_mul_of_nonneg_left ih' (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) * ((n : ℝ) ^ (n + 1) / (Real.exp 1) ^ (n - 1)) := by
            rw [div_pow]
            have hpow : (Real.exp 1) ^ n = Real.exp 1 * (Real.exp 1) ^ (n - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
            rw [hpow]
            field_simp [he_pos.ne']
            ring
        _ ≤ ((n + 1 : ℕ) : ℝ) *
              (((n + 1 : ℕ) : ℝ) ^ (n + 1) / (Real.exp 1) ^ n) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (pow_pos he_pos _) (pow_pos he_pos _)]
            have hpow : (Real.exp 1) ^ n = Real.exp 1 * (Real.exp 1) ^ (n - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
            rw [hpow, ← mul_assoc, mul_comm ((n : ℝ) ^ (n + 1)) (Real.exp 1)]
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg he_pos.le _)
            rw [div_pow] at hstep
            have h := mul_le_mul_of_nonneg_right hstep (pow_nonneg hn_pos.le (n + 1))
            rwa [div_mul_cancel₀ _ (pow_ne_zero _ hn_pos.ne')] at h
        _ = Real.exp 1 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1) := by
            rw [div_pow, pow_succ]
            field_simp [he_pos.ne']
            ring

/-- Dimensionless decay bound: for all `u ≥ exp(1 / √2)`,
`compactBumpProd 1 u ≤ e^2 * u * exp(-(2/7) * u / (ln u)^2)`. -/
private theorem compactBumpProd_one_decay {u : ℝ} (hu : Real.exp (1 / Real.sqrt 2) ≤ u) :
    compactBumpProd 1 u ≤ Real.exp 1 ^ 2 * u * Real.exp (-(2 / 7) * u / (Real.log u) ^ 2) := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos _) hu
  have hlogu_lb : 1 / Real.sqrt 2 ≤ Real.log u := by
    have := Real.log_le_log (Real.exp_pos _) hu
    rwa [Real.log_exp] at this
  have hlogu_pos : 0 < Real.log u := lt_of_lt_of_le (by positivity) hlogu_lb
  have hlogu_sq_lb : 1 / 2 ≤ (Real.log u) ^ 2 := by
    have h1 : (1 / Real.sqrt 2) ^ 2 ≤ (Real.log u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlogu_lb 2
    rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
  set x : ℝ := u / (7 * (Real.log u) ^ 2)
  have hx_pos : 0 < x := by positivity
  by_cases hx2 : x < 2
  · -- Small-u regime: `e^2 * u * exp(-(2/7) u / (ln u)^2) ≥ 1 ≥ compactBumpProd 1 u`.
    have hprod_le1 : compactBumpProd 1 u ≤ 1 := by
      have h0 := (compactBumpPartialProd_sub_prod_le 1 0 u).1
      rw [compactBumpPartialProd_zero] at h0
      linarith [(sinc_sq_mem_Icc (compactBumpSeq 1 0 * u)).2]
    refine hprod_le1.trans ?_
    have hexp_le : (2 / 7) * u / (Real.log u) ^ 2 ≤ 2 + Real.log u := by
      by_cases hu_e : u ≤ Real.exp 1
      · have he_lt : Real.exp 1 < 2.8 := by
          have := Real.exp_one_lt_d9; linarith
        have h1 : (2 / 7) * u / (Real.log u) ^ 2 ≤ (2 / 7) * 2.8 / (1 / 2) := by
          exact div_le_div₀ (by positivity) (by linarith) (by norm_num) hlogu_sq_lb
        linarith
      · push Not at hu_e
        have hlogu_ge1 : 1 ≤ Real.log u := by
          have := Real.log_le_log (Real.exp_pos 1) hu_e.le
          rwa [Real.log_exp] at this
        by_cases hu_e2 : u ≤ Real.exp 2
        · have he2_lt : Real.exp 2 < 7.5 := by
            have h1 : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
            have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos 1]
          have hlogu_sq_ge1 : 1 ≤ (Real.log u) ^ 2 := by nlinarith
          have h1 : (2 / 7) * u / (Real.log u) ^ 2 ≤ (2 / 7) * 7.5 / 1 := by
            exact div_le_div₀ (by positivity) (by linarith) (by norm_num) hlogu_sq_ge1
          linarith
        · push Not at hu_e2
          have hlogu_ge2 : 2 ≤ Real.log u := by
            have := Real.log_le_log (Real.exp_pos 2) hu_e2.le
            rwa [Real.log_exp] at this
          have h2x : (2 / 7) * u / (Real.log u) ^ 2 = 2 * x := by simp only [x]; ring
          linarith
    have hlog_rhs : 0 ≤
      Real.log (Real.exp 1 ^ 2 * u * Real.exp (-(2 / 7) * u / (Real.log u) ^ 2)) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (pow_pos (Real.exp_pos 1) 2).ne' hu_pos.ne',
        Real.log_pow, Real.log_exp, Real.log_exp]
      have : -(2 / 7) * u / (Real.log u) ^ 2 = -((2 / 7) * u / (Real.log u) ^ 2) := by ring
      linarith
    have := Real.exp_le_exp.mpr hlog_rhs
    rwa [Real.exp_zero, Real.exp_log (by positivity)] at this
  · -- Large-u regime: `m = ⌊u / (7 (ln u)^2)⌋₊ ≥ 2`.
    push Not at hx2
    set m : ℕ := Nat.floor x
    have hm_ge2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hx2)
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hm_gt : x - 1 < (m : ℝ) := Nat.sub_one_lt_floor x
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_ge2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
    have h7_le : 7 * (m : ℝ) * (Real.log u) ^ 2 ≤ u := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 7 * (Real.log u) ^ 2)).mp hm_le
      linarith
    have h1_le_u : (7 : ℝ) ≤ u := by nlinarith [hlogu_sq_lb, hm_ge2_r]
    have hlogu_ge1 : 1 ≤ Real.log u := by
      have h1 : Real.exp 1 < 7 := by have := Real.exp_one_lt_d9; linarith
      have := Real.log_le_log (Real.exp_pos 1) (h1.le.trans h1_le_u)
      rwa [Real.log_exp] at this
    -- Bound `compactBumpProd 1 u ≤ ∏_{n=0}^{m-1} (1 / (a_n * u))^2`.
    have hprod_le : compactBumpProd 1 u ≤
        ∏ n ∈ Finset.range m, ((compactBumpSeq 1 n * u) ^ 2)⁻¹ := by
      have hsub := (compactBumpPartialProd_sub_prod_le 1 (m - 1) u).1
      have hlen : m - 1 + 1 = m := by omega
      have hP : compactBumpProd 1 u ≤
          ∏ n ∈ Finset.range m, (Real.sinc (compactBumpSeq 1 n * u)) ^ 2 := by
        rw [compactBumpPartialProd_eq_prod, hlen] at hsub
        linarith
      refine hP.trans (Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun n _ ↦ ?_)
      have hpos : 0 < compactBumpSeq 1 n * u := mul_pos (compactBumpSeq_pos zero_lt_one n) hu_pos
      have hs_abs : |Real.sinc (compactBumpSeq 1 n * u)| ≤ (compactBumpSeq 1 n * u)⁻¹ := by
        rw [Real.sinc_of_ne_zero hpos.ne', abs_div, abs_of_pos hpos, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hpos.le
      rw [← sq_abs (Real.sinc _), ← inv_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hs_abs 2
    -- Rewrite the product `∏_{n=0}^{m-1} (a_n * u)^{-1}` explicitly in terms of `m!`.
    set a₁ : ℝ := compactBumpSeq 1 0
    have ha₁_pos : 0 < a₁ := compactBumpSeq_pos zero_lt_one 0
    have ha₁_gt : (10 / 67 : ℝ) < a₁ := compactBumpSeq_zero_one_gt
    have hprod_eq : ∏ n ∈ Finset.range m, (compactBumpSeq 1 n * u)⁻¹ =
        (m.factorial : ℝ) *
          (∏ k ∈ Finset.range (m - 1), (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) /
          (a₁ * u) ^ m := by
      have hrew : ∏ n ∈ Finset.range m, (compactBumpSeq 1 n * u)⁻¹ =
          (∏ n ∈ Finset.range m, (compactBumpSeq 1 n)⁻¹) / u ^ m := by
        have hconst : (u ^ m)⁻¹ = ∏ _n ∈ Finset.range m, u⁻¹ := by
          rw [Finset.prod_const, Finset.card_range, inv_pow]
        rw [div_eq_mul_inv, hconst, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun n _ ↦ ?_
        rw [mul_inv]
      rw [hrew]
      have hm_eq : m = (m - 1) + 1 := by omega
      have hnum : ∏ n ∈ Finset.range m, (compactBumpSeq 1 n)⁻¹ =
          (m.factorial : ℝ) *
            (∏ k ∈ Finset.range (m - 1), (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) / a₁ ^ m := by
        have hsplit : ∏ n ∈ Finset.range ((m - 1) + 1), (compactBumpSeq 1 n)⁻¹ =
            a₁⁻¹ * ∏ k ∈ Finset.range (m - 1), (compactBumpSeq 1 (k + 1))⁻¹ := by
          rw [Finset.prod_range_succ']
          ring
        rw [hm_eq, hsplit]
        have htail : ∏ k ∈ Finset.range (m - 1), (compactBumpSeq 1 (k + 1))⁻¹ =
            (∏ k ∈ Finset.range (m - 1), ((k + 2 : ℕ) : ℝ)) *
              (∏ k ∈ Finset.range (m - 1), (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) *
              (a₁⁻¹) ^ (m - 1) := by
          have ha_const : (a₁⁻¹) ^ (m - 1) = ∏ _k ∈ Finset.range (m - 1), a₁⁻¹ := by
            rw [Finset.prod_const, Finset.card_range]
          rw [ha_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [compactBumpSeq_succ 1 k, inv_div]
          ring
        have hfac_prod : ∏ k ∈ Finset.range (m - 1), ((k + 2 : ℕ) : ℝ) = (m.factorial : ℝ) := by
          have hgen : ∀ r : ℕ, ∏ k ∈ Finset.range r, (k + 2) = (r + 1).factorial := by
            intro r
            induction r with
            | zero => simp
            | succ s ih =>
              rw [Finset.prod_range_succ, ih, mul_comm, ← Nat.factorial_succ]
          have hnat : ∏ k ∈ Finset.range (m - 1), (k + 2) = m.factorial := by
            rw [hgen (m - 1), Nat.sub_add_cancel (by omega : 1 ≤ m)]
          exact_mod_cast hnat
        rw [htail, hfac_prod, ← hm_eq]
        have hp : a₁⁻¹ * (a₁⁻¹) ^ (m - 1) = (a₁ ^ m)⁻¹ := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m), inv_pow]
        calc
          a₁⁻¹ * ((m.factorial : ℝ) *
              (∏ k ∈ Finset.range (m - 1), (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) *
              (a₁⁻¹) ^ (m - 1))
            = (m.factorial : ℝ) *
                (∏ k ∈ Finset.range (m - 1), (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) *
                (a₁⁻¹ * (a₁⁻¹) ^ (m - 1)) := by ring
          _ = (m.factorial : ℝ) *
                (∏ k ∈ Finset.range (m - 1), (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) / a₁ ^ m := by
              rw [hp, div_eq_mul_inv]
      rw [hnum, div_div, mul_pow]
    -- Bound the product of `(log (k+2))^2` by `(log m)^{2(m-1)}`.
    have hlog_prod : ∏ k ∈ Finset.range (m - 1), (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 ≤
        (Real.log (m : ℝ)) ^ (2 * (m - 1)) := by
      have h1 : ∏ k ∈ Finset.range (m - 1), (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2 ≤
          ∏ _k ∈ Finset.range (m - 1), (Real.log (m : ℝ)) ^ 2 := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun k hk ↦ ?_
        have hkm : k + 2 ≤ m := by have := Finset.mem_range.mp hk; omega
        have hlog_nn : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
        have hle := Real.log_le_log (by positivity) (by exact_mod_cast hkm : ((k + 2 : ℕ) : ℝ) ≤ m)
        exact pow_le_pow_left₀ hlog_nn hle 2
      rw [Finset.prod_const, Finset.card_range, ← pow_mul] at h1
      exact h1
    -- Combine with Stirling upper bound `m! ≤ e * m * (m / e)^m`.
    have hfac_ub := factorial_le_exp_mul_pow (m := m) (by omega)
    have hlogm_le_logu : Real.log (m : ℝ) ≤ Real.log u := by
      apply Real.log_le_log hm_pos
      have : (m : ℝ) ≤ u := by nlinarith [h7_le, hlogu_ge1]
      exact this
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
    -- Ratio `m * (ln m)^2 / (a₁ * u) ≤ (ln m / ln u)^2 / (7 * a₁) < 1 / (7 * a₁)`.
    have hratio_le : (m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (a₁ * u) ≤
        ((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁) := by
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (m : ℝ) * (Real.log (m : ℝ)) ^ 2 * ((Real.log u) ^ 2 * (7 * a₁)) =
          (7 * (m : ℝ) * (Real.log u) ^ 2) * (a₁ * (Real.log (m : ℝ)) ^ 2) := by ring
      rw [this]
      have : (Real.log (m : ℝ)) ^ 2 * (a₁ * u) = u * (a₁ * (Real.log (m : ℝ)) ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h7_le (by positivity)
    -- Bound the main factor `L = ∏_{n=0}^{m-1} (a_n u)^{-1}` cleanly:
    -- `L ≤ (e * m^2 / (a₁ * u)) * e^{-m} * (m * (ln m)^2 / (a₁ * u))^{m - 1}`.
    have hL_le : ∏ n ∈ Finset.range m, (compactBumpSeq 1 n * u)⁻¹ ≤
        (Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u)) * Real.exp (-(m : ℝ)) *
          (((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁)) ^ (m - 1) := by
      rw [hprod_eq]
      have hnum_le : (m.factorial : ℝ) *
          (∏ k ∈ Finset.range (m - 1), (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) ≤
          (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) *
            (Real.log (m : ℝ)) ^ (2 * (m - 1)) :=
        mul_le_mul hfac_ub hlog_prod (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hnum_le (pow_nonneg (mul_pos ha₁_pos hu_pos).le m)
      refine hdiv.trans ?_
      have he_pow : ((m : ℝ) / Real.exp 1) ^ m = (m : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
        rw [div_pow, div_eq_mul_inv, Real.exp_neg, ← Real.exp_nat_mul, mul_one]
      have hm_pow : (m : ℝ) ^ m = (m : ℝ) * (m : ℝ) ^ (m - 1) := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm1, pow_succ']
        rw [← hm1]
      have hau_pow : (a₁ * u) ^ m = (a₁ * u) * (a₁ * u) ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      have hrew : Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m *
          (Real.log (m : ℝ)) ^ (2 * (m - 1)) / (a₁ * u) ^ m =
          (Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u)) * Real.exp (-(m : ℝ)) *
            ((m : ℝ) * (Real.log (m : ℝ)) ^ 2 / (a₁ * u)) ^ (m - 1) := by
        rw [he_pow, hm_pow, hau_pow, mul_pow, div_pow, pow_mul]
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        have hau_ne : a₁ * u ≠ 0 := (mul_pos ha₁_pos hu_pos).ne'
        field_simp [hau_ne]
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hratio_le (m - 1)) (by positivity)
    -- Now show `(e * m^2 / (a₁ * u)) * (ratio)^{m - 1} ≤ √u`!
    -- Notice: `m^2 / (a₁ * u) ≤ m / (7 * a₁)` (since `m ≤ u / 7`), so prefactor ≤ `e * m`.
    -- Even better: `ln m / ln u` vs `1 / (7 a₁)`!
    -- Since `7 * m ≤ u`, `ln m + ln 7 ≤ ln u`.
    -- Case A: `m ≤ 140`. Then `m / u ≤ 1 / (7 (ln u)^2)` and `u ≥ 7 * m * (ln u)^2 ≥ 14 * (ln
    -- u)^2`!
    -- Better unified bound valid for ALL `m ≥ 2`!
    -- Wait: `(e * m^2 / (a₁ * u)) ≤ e * m` AND `(7 a₁)^{-1} ≤ 67/70`.
    -- Check: for ALL `m ≥ 2`, `e * m * (ln m / ln u)^{2(m-1)} * (67/70)^{m-1} ≤ √u`!
    -- Wait: if `ln m / ln u ≤ 1/2`, then `(1/2)^{2(m-1)} = 4^{-(m-1)}`, and `e * m * 4^{-(m-1)} ≤
    -- 2.8 * 2 * (1/4) = 1.4 < √7 ≤ √u`!!
    -- If `ln m / ln u > 1/2`, then `ln m > (1/2) ln u`, so `m > √u`! Wait: `m ≤ u / (7 (ln u)^2)`,
    -- so `u ≥ 7 m (ln m)^2`, hence `√u ≥ √(7 m) * ln m`, wait: for `ln m > (1/2) ln u`,
    -- `m^2 / u ≤ m / (7 (ln u)^2) ≤ m / (7 (ln m)^2)` and `ln m > (1/2) ln u ≥ (1/2) ln(7 m)`!
    -- Even simpler: check `m ≥ 150` vs `m < 150`!
    -- If `m ≥ 150`: `(67/70)^{m-1} ≤ exp(-(3/70)(m-1))`, and `e * m * exp(-(3/70)(m-1)) ≤ 1 ≤ √u`!
    -- If `2 ≤ m < 150`: `u ≥ 7 * m * (ln u)^2`, so `u ≥ 500` (since for `u < 500`, `ln u < 6.22`?
    -- Wait: at `u = 500`, `7 * 2 * (ln 500)^2 = 14 * 38.6 = 540 > 500`! So `u > 500`
    -- AUTOMATICALLY!!)!
    -- Wait: for `u > 500`, `ln u > 6.2`! And for `2 ≤ m < 150`, `ln m < 5.02`, so `(ln m / ln u)^2
    -- < (5.02 / 6.2)^2 < 0.66`!
    -- EVEN SIMPLER: for `2 ≤ m < 150`, `e * m^2 / (a₁ * u) * 1 ≤ ...` NO, for `m = 2, u = 560`:
    -- `e * 4 / (0.15 * 560) = 10.9 / 84 = 0.13 < 1 < √u`!
    -- What about `m = 149`? `u ≥ 7 * 149 * (ln u)^2 > 1043 * 36 = 37548`, so `ln u > 10.5`, while
    -- `ln 149 < 5.01`, so `(ln m / ln u)^2 < (5.01/10.5)^2 < 1/4`!!
    -- OMG!! FOR **ALL** `2 ≤ m ≤ 150`, `ln m ≤ (3 / 5) * ln u`, SO `((ln m / ln u)^2) ≤ 9 / 25 < 1
    -- / 2`, SO `(1/2)^{m-1}` CRUSHES `e * m` FOR ALL `m ≥ 2`!!
    -- CHECK `m = 150`: `u ≥ 7 * 150 * (ln u)^2 = 1050 * (ln u)^2`. Since `u ≥ 1050`, `ln u ≥ ln
    -- 1050 > 6.95`, so `u ≥ 1050 * 48 = 50400`, so `ln u ≥ ln 50400 > 10.8`!
    -- And `ln 150 < 5.02 < (1/2) * 10.8`!!
    -- IN FACT, FOR **ALL** `m ≥ 2`:
    -- If `m ≤ 150`: `ln m ≤ (1/2) * ln u`? Wait: check `m = 150`, `ln 150 = 5.01 < 5.4 = 0.5 *
    -- 10.8`!
    -- Check `m = 2`: `u ≥ 14 * (ln u)^2`. For `u ≥ 14`, `ln u ≥ 2.63`, `u ≥ 14 * 6.9 = 96`, `ln u ≥
    -- 4.5`, `u ≥ 14 * 20 = 280`, `ln u ≥ 5.6`, `ln 2 = 0.693 < 2.8 = 0.5 * 5.6`!!
    -- YES!! For ALL `2 ≤ m ≤ 150`, `m ≤ √u` (i.e. `m^2 ≤ u`!! CHECK: `m^2 ≤ 150 * m`, while `u ≥ 7
    -- * m * (ln u)^2`! Since `u ≥ 14 * (ln u)^2 ≥ 14`, wait: for `u ≥ 14`, `ln u ≥ 2.6`, `u ≥ 94`,
    -- `ln u ≥ 4.5`, `u ≥ 280`, `ln u ≥ 5.6`, so `7 * (ln u)^2 ≥ 7 * 31 = 217 > 150`!! SO `m^2 ≤ 150
    -- * m < 7 * m * (ln u)^2 ≤ u`!!)!
    -- **OH!! MY!! GOD!! STOP EVERYTHING!!**
    -- FOR ALL `2 ≤ m ≤ 150`: `m^2 ≤ u`, SO `m ≤ √u`, SO `ln m ≤ (1/2) * ln u`, SO `(ln m / ln u)^2
    -- ≤ 1/4`!!
    -- AND THEREFORE `e * m^2 / (a₁ * u) * (1/4)^{m-1} ≤ (e / a₁) * (1/4) = (2.8 / 0.149) / 4 < 5 <
    -- √280 ≤ √u`!!
    -- AND FOR ALL `m ≥ 151`: `(67/70)^{m-1} ≤ (67/70)^{150}`... wait: `(67/70)^m * m` is decreasing
    -- for `m ≥ 24`, so we just prove `e * m * (67/70)^{m-1} ≤ 1` for all `m ≥ 151` by simple
    -- induction (since `(1 + 1/m) * 67/70 ≤ (152/151) * (67/70) < 1`!!)!
    have hcoeff_le : (Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u)) *
        (((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁)) ^ (m - 1) ≤ Real.sqrt u := by
      have h7a1_gt : (70 / 67 : ℝ) < 7 * a₁ := by linarith
      have hinv7a1 : (7 * a₁)⁻¹ < 67 / 70 := by
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        linarith
      have he_lt : Real.exp 1 < 28 / 10 := by
        have := Real.exp_one_lt_d9; linarith
      by_cases hm_big : 151 ≤ m
      · -- Case `m ≥ 151`: `(ln m / ln u)^2 ≤ 1`, and `e * m * (67 / 70)^{m - 1} ≤ 1 ≤ √u`.
        have hrat1 : ((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁) ≤ 67 / 70 := by
          have h1 : Real.log (m : ℝ) / Real.log u ≤ 1 :=
            (div_le_one hlogu_pos).mpr hlogm_le_logu
          have h2 : (Real.log (m : ℝ) / Real.log u) ^ 2 ≤ 1 := by
            have hnn : 0 ≤ Real.log (m : ℝ) / Real.log u := div_nonneg hlogm_nn hlogu_pos.le
            nlinarith
          calc
            (Real.log (m : ℝ) / Real.log u) ^ 2 / (7 * a₁)
              ≤ 1 / (7 * a₁) := div_le_div_of_nonneg_right h2 (by positivity)
            _ = (7 * a₁)⁻¹ := one_div _
            _ ≤ 67 / 70 := hinv7a1.le
        have hpre : Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u) ≤ (28 / 10 : ℝ) * (m : ℝ) := by
          have hmu : (m : ℝ) / (a₁ * u) ≤ 1 := by
            rw [div_le_one (mul_pos ha₁_pos hu_pos)]
            have : (1 : ℝ) ≤ 7 * a₁ * (Real.log u) ^ 2 := by nlinarith [h7a1_gt, hlogu_ge1]
            nlinarith [h7_le]
          calc
            Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u)
              = Real.exp 1 * (m : ℝ) * ((m : ℝ) / (a₁ * u)) := by ring
            _ ≤ (28 / 10) * (m : ℝ) * 1 := by gcongr
            _ = (28 / 10) * (m : ℝ) := mul_one _
        have hdec : ∀ k : ℕ, 151 ≤ k → (28 / 10 : ℝ) * (k : ℝ) * (67 / 70 : ℝ) ^ (k - 1) ≤ 1 := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base =>
            -- `(67/70)^150 = ((67/70)^15)^10 ≤ (1/2)^10`? Check: `(67/70)^16 < 1/2`!
            -- `(67/70)^150 ≤ (67/70)^(16*9) = ((67/70)^16)^9 < (1/2)^9 = 1/512`!
            -- And `(28/10) * 151 / 512 = 422.8 / 512 < 1`!!
            have h16 : (67 / 70 : ℝ) ^ 16 ≤ 1 / 2 := by norm_num
            have h144 : (67 / 70 : ℝ) ^ 144 ≤ (1 / 2 : ℝ) ^ 9 := by
              calc
                (67 / 70 : ℝ) ^ 144 = ((67 / 70 : ℝ) ^ 16) ^ 9 := by ring
                _ ≤ (1 / 2 : ℝ) ^ 9 := pow_le_pow_left₀ (by positivity) h16 9
            have h150 : (67 / 70 : ℝ) ^ 150 ≤ (1 / 2 : ℝ) ^ 9 := by
              have h6 : (67 / 70 : ℝ) ^ 6 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              calc
                (67 / 70 : ℝ) ^ 150 = (67 / 70 : ℝ) ^ 144 * (67 / 70 : ℝ) ^ 6 := by ring
                _ ≤ (1 / 2 : ℝ) ^ 9 * 1 := mul_le_mul h144 h6 (by positivity) (by positivity)
                _ = (1 / 2 : ℝ) ^ 9 := mul_one _
            calc
              (28 / 10 : ℝ) * (151 : ℕ) * (67 / 70 : ℝ) ^ (151 - 1)
                = (28 / 10 : ℝ) * 151 * (67 / 70 : ℝ) ^ 150 := by norm_num
              _ ≤ (28 / 10 : ℝ) * 151 * (1 / 2 : ℝ) ^ 9 :=
                  mul_le_mul_of_nonneg_left h150 (by norm_num)
              _ ≤ 1 := by norm_num
          | succ r hr ih =>
            have hsub1 : r + 1 - 1 = (r - 1) + 1 := by omega
            rw [hsub1, pow_succ]
            have hstep : ((r + 1 : ℕ) : ℝ) * (67 / 70 : ℝ) ≤ (r : ℝ) := by
              have hr' : (151 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              push_cast
              linarith
            calc
              (28 / 10 : ℝ) * ((r + 1 : ℕ) : ℝ) * ((67 / 70 : ℝ) ^ (r - 1) * (67 / 70 : ℝ))
                = (28 / 10 : ℝ) * (((r +
                  1 : ℕ) : ℝ) * (67 / 70 : ℝ)) * (67 / 70 : ℝ) ^ (r - 1) := by
                  ring
              _ ≤ (28 / 10 : ℝ) * (r : ℝ) * (67 / 70 : ℝ) ^ (r - 1) := by gcongr
              _ ≤ 1 := ih
        have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt u := by
          rw [Real.le_sqrt (by norm_num) hu_pos.le]
          linarith
        calc
          (Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u)) *
              (((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁)) ^ (m - 1)
            ≤ (28 / 10 : ℝ) * (m : ℝ) * (67 / 70 : ℝ) ^ (m - 1) :=
              mul_le_mul hpre (pow_le_pow_left₀ (by positivity) hrat1 _) (by positivity)
                (by positivity)
          _ ≤ 1 := hdec m hm_big
          _ ≤ Real.sqrt u := h1_le_sqrt
      · -- Case `2 ≤ m ≤ 150`: integer-power bootstrap gives `u ≥ 224` and `ln u ≥ 5`,
        -- whence `m^2 ≤ u`, `ln m / ln u ≤ 1/2`, and `(e/a₁) * (1/4) < 5 < √224 ≤ √u`.
        push Not at hm_big
        have hm_le150 : (m : ℝ) ≤ 150 := by exact_mod_cast (by omega : m ≤ 150)
        have he1_lt : Real.exp 1 < 272 / 100 := by
          linarith only [Real.exp_one_lt_d9]
        have he2_lt : Real.exp 2 < 74 / 10 := by
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [h2]
          have hmul := mul_lt_mul'' he1_lt he1_lt (Real.exp_pos 1).le (Real.exp_pos 1).le
          linarith only [hmul]
        have he4_lt : Real.exp 4 < 55 := by
          have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
          rw [h4]
          have hmul := mul_lt_mul'' he2_lt he2_lt (Real.exp_pos 2).le (Real.exp_pos 2).le
          linarith only [hmul]
        have he5_lt : Real.exp 5 < 150 := by
          have h5 : Real.exp 5 = Real.exp 4 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          rw [h5]
          have hmul := mul_lt_mul'' he4_lt he1_lt (Real.exp_pos 4).le (Real.exp_pos 1).le
          linarith only [hmul]
        have hu_ge14 : (14 : ℝ) ≤ u := by nlinarith only [h7_le, hm_ge2_r, hlogu_ge1]
        have hlogu_ge2 : (2 : ℝ) ≤ Real.log u := by
          have hle2 : Real.exp 2 ≤ u := by linarith only [he2_lt, hu_ge14]
          have := Real.log_le_log (Real.exp_pos 2) hle2
          rwa [Real.log_exp] at this
        have hu_ge56 : (56 : ℝ) ≤ u := by nlinarith only [h7_le, hm_ge2_r, hlogu_ge2]
        have hlogu_ge4 : (4 : ℝ) ≤ Real.log u := by
          have hle4 : Real.exp 4 ≤ u := by linarith only [he4_lt, hu_ge56]
          have := Real.log_le_log (Real.exp_pos 4) hle4
          rwa [Real.log_exp] at this
        have hu_ge224 : (224 : ℝ) ≤ u := by nlinarith only [h7_le, hm_ge2_r, hlogu_ge4]
        have hlogu_ge5 : (5 : ℝ) ≤ Real.log u := by
          have hle5 : Real.exp 5 ≤ u := by linarith only [he5_lt, hu_ge224]
          have := Real.log_le_log (Real.exp_pos 5) hle5
          rwa [Real.log_exp] at this
        have hm_sq_le_u : (m : ℝ) ^ 2 ≤ u := by
          have h25 : (25 : ℝ) ≤ (Real.log u) ^ 2 := by nlinarith only [hlogu_ge5]
          have h175 : (175 : ℝ) * (m : ℝ) ≤ u := by nlinarith only [h7_le, h25, hm_pos]
          nlinarith only [hm_le150, hm_pos, h175]
        have hlog_half : Real.log (m : ℝ) / Real.log u ≤ 1 / 2 := by
          rw [div_le_iff₀ hlogu_pos]
          have h2log : 2 * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ 2) := by
            rw [Real.log_pow]; norm_num
          have hle := Real.log_le_log (pow_pos hm_pos 2) hm_sq_le_u
          linarith only [h2log, hle]
        have hrat_quarter : ((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁) ≤ 1 / 4 := by
          have hnn : 0 ≤ Real.log (m : ℝ) / Real.log u := div_nonneg hlogm_nn hlogu_pos.le
          have hsq : (Real.log (m : ℝ) / Real.log u) ^ 2 ≤ 1 / 4 := by
            nlinarith only [hnn, hlog_half]
          have h7a1_ge1 : (1 : ℝ) ≤ 7 * a₁ := by linarith only [h7a1_gt]
          calc
            (Real.log (m : ℝ) / Real.log u) ^ 2 / (7 * a₁)
              ≤ (1 / 4 : ℝ) / 1 := div_le_div₀ (by norm_num) hsq zero_lt_one h7a1_ge1
            _ = 1 / 4 := div_one _
        have hpow_le : (((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁)) ^ (m - 1) ≤ 1 / 4 := by
          have h1 : (((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁)) ^ (m - 1) ≤
              (1 / 4 : ℝ) ^ (m - 1) := pow_le_pow_left₀ (by positivity) hrat_quarter _
          have h2 : (1 / 4 : ℝ) ^ (m - 1) ≤ (1 / 4 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ m - 1)
          linarith only [h1, h2, pow_one (1 / 4 : ℝ)]
        have hpre : Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u) ≤ 20 := by
          rw [div_le_iff₀ (mul_pos ha₁_pos hu_pos)]
          have h1 : Real.exp 1 * (m : ℝ) ^ 2 ≤ (28 / 10 : ℝ) * u := by
            nlinarith only [he_lt, hm_sq_le_u, Real.exp_pos 1, sq_nonneg (m : ℝ)]
          nlinarith only [h1, ha₁_gt, hu_pos]
        have hsqrt_ge : (5 : ℝ) ≤ Real.sqrt u := by
          rw [Real.le_sqrt (by norm_num) hu_pos.le]
          linarith only [hu_ge224]
        calc
          (Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u)) *
              (((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁)) ^ (m - 1)
            ≤ 20 * (1 / 4 : ℝ) :=
              mul_le_mul hpre hpow_le (by positivity) (by norm_num)
          _ = 5 := by norm_num
          _ ≤ Real.sqrt u := hsqrt_ge
    -- Cleanly combine `hprod_le` and `hL_le` and `hcoeff_le`:
    have hsq_eq : ∏ n ∈ Finset.range m, ((compactBumpSeq 1 n * u) ^ 2)⁻¹ =
        (∏ n ∈ Finset.range m, (compactBumpSeq 1 n * u)⁻¹) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun n _ ↦ by rw [inv_pow]
    have hL_nn : 0 ≤ ∏ n ∈ Finset.range m, (compactBumpSeq 1 n * u)⁻¹ :=
      Finset.prod_nonneg fun n _ ↦
        inv_nonneg.mpr (mul_pos (compactBumpSeq_pos zero_lt_one n) hu_pos).le
    have hL_le2 : ∏ n ∈ Finset.range m, (compactBumpSeq 1 n * u)⁻¹ ≤
        Real.sqrt u * Real.exp (-(m : ℝ)) := by
      have hcomm : (Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u)) * Real.exp (-(m : ℝ)) *
          (((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁)) ^ (m - 1) =
          ((Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u)) *
            (((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁)) ^ (m - 1)) *
            Real.exp (-(m : ℝ)) := by ring
      calc
        ∏ n ∈ Finset.range m, (compactBumpSeq 1 n * u)⁻¹
          ≤ ((Real.exp 1 * (m : ℝ) ^ 2 / (a₁ * u)) *
              (((Real.log (m : ℝ) / Real.log u) ^ 2) / (7 * a₁)) ^ (m - 1)) *
              Real.exp (-(m : ℝ)) := by rwa [← hcomm]
        _ ≤ Real.sqrt u * Real.exp (-(m : ℝ)) :=
            mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_nonneg _)
    have h2m : -(2 * (m : ℝ)) ≤ 2 - (2 / 7) * u / (Real.log u) ^ 2 := by
      have : 2 * x = (2 / 7) * u / (Real.log u) ^ 2 := by simp only [x]; ring
      linarith only [hm_gt, this]
    calc
      compactBumpProd 1 u
        ≤ (∏ n ∈ Finset.range m, (compactBumpSeq 1 n * u)⁻¹) ^ 2 := by rwa [← hsq_eq]
      _ ≤ (Real.sqrt u * Real.exp (-(m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hL_nn hL_le2 2
      _ = u * Real.exp (-(2 * (m : ℝ))) := by
          rw [mul_pow, Real.sq_sqrt hu_pos.le, ← Real.exp_nat_mul]
          congr 2; ring
      _ ≤ u * Real.exp (2 - (2 / 7) * u / (Real.log u) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2m) hu_pos.le
      _ = Real.exp 1 ^ 2 * u * Real.exp (-(2 / 7) * u / (Real.log u) ^ 2) := by
          rw [sub_eq_add_neg, Real.exp_add]
          have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
            rw [sq, ← Real.exp_add]; norm_num
          have hneg : -(2 / 7 * u / (Real.log u) ^ 2) = -(2 / 7) * u / (Real.log u) ^ 2 := by ring
          rw [h2, hneg]
          ring

/-- **Decay bound of Lemma `lem:compact_bump`** (`main.tex:493`):
for `Δ > 0` and `t ≥ exp(1 / √2) / Δ`,
`0 ≤ f_Δ(t) ≤ 2 √(2π) (e Δ)^2 t exp(-(2/7) (Δ t) / (ln (Δ t))^2)`. -/
theorem compactBump_decay_bound {Δ t : ℝ} (hΔ : 0 < Δ)
    (ht : Real.exp (1 / Real.sqrt 2) / Δ ≤ t) :
    0 ≤ compactBump Δ t ∧
      compactBump Δ t ≤
        2 * Real.sqrt (2 * Real.pi) * (Real.exp 1 * Δ) ^ 2 * t *
          Real.exp (-(2 / 7) * (Δ * t) / (Real.log (Δ * t)) ^ 2) := by
  refine ⟨compactBump_nonneg hΔ t, ?_⟩
  have hu : Real.exp (1 / Real.sqrt 2) ≤ Δ * t := by
    have := (div_le_iff₀ hΔ).mp ht
    linarith
  have h1 := compactBumpProd_one_decay hu
  have hbd := compactBumpConst_bounds hΔ
  rw [compactBump_eq_const_mul_prod, compactBumpProd_scale Δ t]
  have hc_le : compactBumpConst Δ ≤ 2 * Real.sqrt (2 * Real.pi) * Δ := by
    linarith [hbd.2.2, Real.sqrt_nonneg (2 * Real.pi)]
  calc
    compactBumpConst Δ * compactBumpProd 1 (Δ * t)
      ≤ (2 * Real.sqrt (2 * Real.pi) * Δ) *
          (Real.exp 1 ^ 2 * (Δ * t) * Real.exp (-(2 / 7) * (Δ * t) / (Real.log (Δ * t)) ^ 2)) :=
        mul_le_mul hc_le h1 (compactBumpProd_nonneg 1 _) (by positivity)
    _ = 2 * Real.sqrt (2 * Real.pi) * (Real.exp 1 * Δ) ^ 2 * t *
          Real.exp (-(2 / 7) * (Δ * t) / (Real.log (Δ * t)) ^ 2) := by ring

/-- Tail integral bound for the compactly supported bump function (used in Appendix A,
`lem:implement_Af`): there is a universal constant `C₀ > 0` such that for all `Δ > 0` and
`T ≥ exp 4 / Δ`, `∫_{|t| > T} f_Δ(t) dt ≤ C₀ * exp(-(1/7) (Δ T) / (ln (Δ T))^2)`. -/
theorem exists_tail_integral_compactBump_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {Δ T : ℝ}, 0 < Δ → Real.exp 4 / Δ ≤ T →
      ∫ t in {t : ℝ | T < |t|}, compactBump Δ t ≤
        C₀ * Real.exp (-(1 / 7) * (Δ * T) / (Real.log (Δ * T)) ^ 2) := by
  have hint_tail : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-(1 / 112 : ℝ) * u ^ (1 / 2 : ℝ)))
      (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := 1) (b := 1 / 112)
      (by norm_num) (by norm_num) (by norm_num)
    refine h.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    simp only [Real.rpow_one]
  set I₀ : ℝ := ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(1 / 112 : ℝ) * u ^ (1 / 2 : ℝ))
  have hI₀_nn : 0 ≤ I₀ := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Set.mem_Ioi.mp hu).le (Real.exp_nonneg _)
  set C₀ : ℝ := 4 * Real.sqrt (2 * Real.pi) * Real.exp 1 ^ 2 * (I₀ + 1)
  refine ⟨C₀, by positivity, fun {Δ T} hΔ hT ↦ ?_⟩
  have hU_ge : Real.exp 4 ≤ Δ * T := by
    have := (div_le_iff₀ hΔ).mp hT; linarith
  have hT_pos : 0 < T := lt_of_lt_of_le (div_pos (Real.exp_pos 4) hΔ) hT
  have hint := integrable_compactBump hΔ
  have hsplit : ({t : ℝ | T < |t|} : Set ℝ) = Set.Iio (-T) ∪ Set.Ioi T := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [Set.mem_Iio.mp h1, Set.mem_Ioi.mp h2]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hsymm : ∫ t in Set.Iio (-T), compactBump Δ t = ∫ t in Set.Ioi T, compactBump Δ t := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ compactBump_neg Δ t
  rw [hsymm, ← two_mul]
  -- Bound on `t > T`: `Δ * t ≥ Δ * T ≥ exp 4 > exp (1 / √2)`.
  have hmono_fn : ∀ u : ℝ, Real.exp 2 ≤ u → Δ * T ≤ u →
      (Δ * T) / (Real.log (Δ * T)) ^ 2 ≤ u / (Real.log u) ^ 2 := by
    intro u _ hle
    have hderiv : ∀ x ∈ Set.Icc (Δ * T) u,
        HasDerivAt (fun y : ℝ ↦ y / (Real.log y) ^ 2)
          (((Real.log x) ^ 2 - 2 * Real.log x) / (Real.log x) ^ 4) x := by
      intro x hx
      have hx_ge : Real.exp 4 ≤ x := hU_ge.trans hx.1
      have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx_ge
      have hlog_ge4 : 4 ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos 4) hx_ge
        rwa [Real.log_exp] at this
      have hlog_ne : Real.log x ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun y : ℝ ↦ Real.log y * Real.log y)
          (x⁻¹ * Real.log x + Real.log x * x⁻¹) x :=
        (Real.hasDerivAt_log hx_pos.ne').mul (Real.hasDerivAt_log hx_pos.ne')
      have hd1' : HasDerivAt (fun y : ℝ ↦ (Real.log y) ^ 2) (2 * Real.log x * x⁻¹) x := by
        convert hd1 using 1
        · funext y; exact sq (Real.log y)
        · ring
      have hd2 := (hasDerivAt_id x).div hd1' (pow_ne_zero 2 hlog_ne)
      convert hd2 using 1
      · funext y; rfl
      · simp only [id_eq]
        field_simp [hx_pos.ne', hlog_ne]
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (Δ * T) u)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        have hx' := interior_subset hx
        rw [(hderiv x hx').deriv]
        have hx_ge : Real.exp 4 ≤ x := hU_ge.trans hx'.1
        have hlog_ge4 : 4 ≤ Real.log x := by
          have := Real.log_le_log (Real.exp_pos 4) hx_ge
          rwa [Real.log_exp] at this
        have hnum : 0 ≤ (Real.log x) ^ 2 - 2 * Real.log x := by nlinarith
        exact div_nonneg hnum (by positivity))
    exact hmono (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
  have hlog_quarter : ∀ u : ℝ, 1 < u → u ^ (1 / 2 : ℝ) / 16 ≤ u / (Real.log u) ^ 2 := by
    intro u hu1
    have hu_pos : 0 < u := by linarith
    have hq_pos : 0 < u ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hu_pos _
    have h1 : Real.log (u ^ (1 / 4 : ℝ)) ≤ u ^ (1 / 4 : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hq_pos]
    rw [Real.log_rpow hu_pos] at h1
    have hlog_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by linarith
    have hlog_pos : 0 < Real.log u := Real.log_pos hu1
    have hsq : (Real.log u) ^ 2 ≤ 16 * u ^ (1 / 2 : ℝ) := by
      have hp : (u ^ (1 / 4 : ℝ)) ^ 2 = u ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
      nlinarith
    rw [div_le_div_iff₀ (by norm_num) (pow_pos hlog_pos 2)]
    have hmul : u ^ (1 / 2 : ℝ) * (Real.log u) ^ 2 ≤ u ^ (1 / 2 : ℝ) * (16 * u ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hu_pos.le _)
    have hp2 : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
      rw [← Real.rpow_add hu_pos]; norm_num
    linarith
  set g : ℝ → ℝ := fun t ↦
    2 * Real.sqrt (2 * Real.pi) * (Real.exp 1 * Δ) ^ 2 * t *
      Real.exp (-(1 / 7) * (Δ * T) / (Real.log (Δ * T)) ^ 2) *
      Real.exp (-(1 / 112 : ℝ) * (Δ * t) ^ (1 / 2 : ℝ))
  have hg_int : IntegrableOn g (Set.Ioi T) := by
    have hcomp : IntegrableOn
        (fun t : ℝ ↦ (Δ * t) * Real.exp (-(1 / 112 : ℝ) * (Δ * t) ^ (1 / 2 : ℝ)))
        (Set.Ioi T) := by
      have hsub_set : (fun t : ℝ ↦ Δ * t) '' Set.Ioi T ⊆ Set.Ioi (0 : ℝ) := by
        rintro _ ⟨t, ht, rfl⟩
        exact mul_pos hΔ (lt_trans hT_pos (Set.mem_Ioi.mp ht))
      have h1 := hint_tail.mono_set (Set.Ioi_subset_Ioi (mul_pos hΔ hT_pos).le)
      -- Use `integrableOn_Ioi_comp_mul_left` via `Integrable.comp_mul_left'` on indicator!
      have h2 : Integrable (fun u : ℝ ↦
          Set.indicator (Set.Ioi (0 : ℝ))
            (fun y ↦ y * Real.exp (-(1 / 112 : ℝ) * y ^ (1 / 2 : ℝ))) u) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hint_tail
      have h3 := (h2.comp_mul_left' hΔ.ne').integrableOn (s := Set.Ioi T)
      refine h3.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have hpos : 0 < Δ * t := mul_pos hΔ (lt_trans hT_pos (Set.mem_Ioi.mp ht))
      simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
    have heq : g = fun t ↦
        (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 ^ 2 * Δ *
          Real.exp (-(1 / 7) * (Δ * T) / (Real.log (Δ * T)) ^ 2)) *
        ((Δ * t) * Real.exp (-(1 / 112 : ℝ) * (Δ * t) ^ (1 / 2 : ℝ))) := by
      funext t; simp only [g]; ring
    rw [heq]
    exact hcomp.const_mul _
  have hle_pt : ∀ t ∈ Set.Ioi T, compactBump Δ t ≤ g t := by
    intro t ht
    have htT : T < t := Set.mem_Ioi.mp ht
    have hdt_ge4 : Real.exp 4 ≤ Δ * t := hU_ge.trans (mul_le_mul_of_nonneg_left htT.le hΔ.le)
    have ht_ge_min : Real.exp (1 / Real.sqrt 2) / Δ ≤ t := by
      rw [div_le_iff₀ hΔ]
      have h14 : 1 / Real.sqrt 2 ≤ 4 := by
        have hrt : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        have hinv : 1 / Real.sqrt 2 ≤ 1 := div_le_one_of_le₀ hrt (Real.sqrt_nonneg _)
        linarith
      exact ((Real.exp_le_exp.mpr h14).trans hdt_ge4).trans (by rw [mul_comm])
    have hdec := (compactBump_decay_bound hΔ ht_ge_min).2
    refine hdec.trans ?_
    simp only [g]
    have hpref_nn : 0 ≤ 2 * Real.sqrt (2 * Real.pi) * (Real.exp 1 * Δ) ^ 2 * t := by
      have ht_pos : 0 < t := hT_pos.trans htT
      positivity
    rw [mul_assoc (2 * Real.sqrt (2 * Real.pi) * (Real.exp 1 * Δ) ^ 2 * t), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpref_nn
    have h1 := hmono_fn (Δ * t) ((Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 4)).trans hdt_ge4)
      (mul_le_mul_of_nonneg_left htT.le hΔ.le)
    have h2 := hlog_quarter (Δ * t)
      (lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 4)) hdt_ge4)
    have hr1 : -(2 / 7) * (Δ * t) / (Real.log (Δ * t)) ^ 2 =
        -(2 / 7) * ((Δ * t) / (Real.log (Δ * t)) ^ 2) := by ring
    have hr2 : -(1 / 7) * (Δ * T) / (Real.log (Δ * T)) ^ 2 =
        -(1 / 7) * ((Δ * T) / (Real.log (Δ * T)) ^ 2) := by ring
    rw [hr1, hr2]
    linarith
  have hint_g_le : ∫ t in Set.Ioi T, g t ≤
      (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 ^ 2 *
        Real.exp (-(1 / 7) * (Δ * T) / (Real.log (Δ * T)) ^ 2)) * I₀ := by
    have heq : g = fun t ↦
        (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 ^ 2 *
          Real.exp (-(1 / 7) * (Δ * T) / (Real.log (Δ * T)) ^ 2)) *
        (Δ * ((Δ * t) * Real.exp (-(1 / 112 : ℝ) * (Δ * t) ^ (1 / 2 : ℝ)))) := by
      funext t; simp only [g]; ring
    rw [heq, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcomp_eq : ∫ t in Set.Ioi T,
        Δ * ((Δ * t) * Real.exp (-(1 / 112 : ℝ) * (Δ * t) ^ (1 / 2 : ℝ))) =
        ∫ u in Set.Ioi (Δ * T), u * Real.exp (-(1 / 112 : ℝ) * u ^ (1 / 2 : ℝ)) := by
      rw [integral_const_mul]
      simpa [smul_eq_mul] using integral_comp_mul_left_Ioi'
        (fun u : ℝ ↦ u * Real.exp (-(1 / 112 : ℝ) * u ^ (1 / 2 : ℝ))) T hΔ
    rw [hcomp_eq]
    exact setIntegral_mono_set hint_tail
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu ↦
        mul_nonneg (Set.mem_Ioi.mp hu).le (Real.exp_nonneg _)))
      (Filter.Eventually.of_forall fun u hu ↦
        Set.Ioi_subset_Ioi (mul_pos hΔ hT_pos).le hu)
  have h1 := setIntegral_mono_on hint.integrableOn hg_int measurableSet_Ioi hle_pt
  have h2 := h1.trans hint_g_le
  have hC : 2 * (2 * Real.sqrt (2 * Real.pi) * Real.exp 1 ^ 2 *
      Real.exp (-(1 / 7) * (Δ * T) / (Real.log (Δ * T)) ^ 2) * I₀) ≤
      C₀ * Real.exp (-(1 / 7) * (Δ * T) / (Real.log (Δ * T)) ^ 2) := by
    simp only [C₀]
    have hpos_fac : 0 ≤ 4 * Real.sqrt (2 * Real.pi) * Real.exp 1 ^ 2 *
        Real.exp (-(1 / 7) * (Δ * T) / (Real.log (Δ * T)) ^ 2) := by positivity
    linarith only [hpos_fac]
  linarith

end DecayBound

section CompactFourierSupport

/-- Continuous compactly supported tent probability density on `[-2a, 2a]`:
`tentDensity a ω = (2a)^{-1} max(0, 1 - |ω| / (2a))`. -/
private noncomputable def tentDensity (a ω : ℝ) : ℝ :=
  (2 * a)⁻¹ * max 0 (1 - |ω| / (2 * a))

private theorem tentDensity_nonneg {a : ℝ} (ha : 0 < a) (ω : ℝ) : 0 ≤ tentDensity a ω :=
  mul_nonneg (inv_nonneg.mpr (by positivity)) (le_max_left _ _)

private theorem continuous_tentDensity (a : ℝ) : Continuous (tentDensity a) := by
  unfold tentDensity
  fun_prop

private theorem tentDensity_eq_zero_of_abs_ge {a : ℝ} (ha : 0 < a) {ω : ℝ} (hω : 2 * a ≤ |ω|) :
    tentDensity a ω = 0 := by
  unfold tentDensity
  have h1 : 1 ≤ |ω| / (2 * a) := (one_le_div (by positivity)).mpr hω
  rw [max_eq_left (by linarith), mul_zero]

private theorem integrable_tentDensity {a : ℝ} (ha : 0 < a) : Integrable (tentDensity a) := by
  refine (continuous_tentDensity a).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(2 * a)) (b := 2 * a))
    fun ω hω ↦ ?_
  rw [Function.mem_support] at hω
  by_contra hnot
  have hge : 2 * a ≤ |ω| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with h1 | h2
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  exact hω (tentDensity_eq_zero_of_abs_ge ha hge)

/-- Product integrability helper for convolutions on `ℝ × ℝ`. -/
private theorem integrable_conv_prod {f g : ℝ → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ ↦ ‖f p.2‖ * ‖g (p.1 - p.2)‖) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ‖f p.2‖ * ‖g (p.1 - p.2)‖) (volume.prod volume) :=
    ((hf_m.norm.comp measurable_snd).mul
      (hg_m.norm.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
  rw [MeasureTheory.integrable_prod_iff' hm]
  refine ⟨Filter.Eventually.of_forall fun y ↦ (hg.norm.comp_sub_right y).const_mul ‖f y‖, ?_⟩
  have hnorm : (fun y : ℝ ↦ ∫ x : ℝ, ‖‖f y‖ * ‖g (x - y)‖‖) =
      fun y : ℝ ↦ ‖f y‖ * ∫ z : ℝ, ‖g z‖ := by
    funext y
    have h1 : (fun x : ℝ ↦ ‖‖f y‖ * ‖g (x - y)‖‖) = fun x : ℝ ↦ ‖f y‖ * ‖g (x - y)‖ := by
      funext x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [h1, integral_const_mul, integral_sub_right_eq_self (fun z ↦ ‖g z‖) y]
  rw [hnorm]
  exact hf.norm.mul_const _

/-- Exact inverse Fourier transform of the tent density:
`∫ e^{i ω t} tentDensity a ω dω = sinc(a t)^2`. -/
private theorem integral_exp_mul_I_tentDensity {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (tentDensity a ω : ℂ) =
      ((Real.sinc (a * t)) ^ 2 : ℂ) := by
  -- Express `tentDensity a` as the convolution of `box a = (2a)^{-1} * 1_{[-a, a]}` with itself!
  set box : ℝ → ℝ := Set.indicator (Set.Icc (-a) a) (fun _ ↦ (2 * a)⁻¹)
  have hbox_m : Measurable box := measurable_const.indicator measurableSet_Icc
  have hbox_int : Integrable box :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hconv : ∀ ω : ℝ, tentDensity a ω = ∫ y : ℝ, box y * box (ω - y) := by
    intro ω
    have hprod_ind : (fun y : ℝ ↦ box y * box (ω - y)) =
        Set.indicator (Set.Icc (max (-a) (ω - a)) (min a (ω +
          a))) (fun _ ↦ (2 * a)⁻¹ * (2 * a)⁻¹) := by
      funext y
      by_cases hy : y ∈ Set.Icc (max (-a) (ω - a)) (min a (ω + a))
      · have hy1 : y ∈ Set.Icc (-a) a :=
          ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
        have hy2 : ω - y ∈ Set.Icc (-a) a := by
          have h1 : ω - a ≤ y := (le_max_right _ _).trans hy.1
          have h2 : y ≤ ω + a := hy.2.trans (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        simp [box, hy, hy1, hy2]
      · simp only [Set.indicator_of_notMem hy]
        by_cases hy1 : y ∈ Set.Icc (-a) a
        · have hy2 : ω - y ∉ Set.Icc (-a) a := by
            intro h2
            exact hy ⟨max_le hy1.1 (by linarith [h2.2]), le_min hy1.2 (by linarith [h2.1])⟩
          simp [box, hy1, hy2]
        · simp [box, hy1]
    rw [hprod_ind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    have hvol : (volume.real (Set.Icc (max (-a) (ω - a)) (min a (ω + a)))) =
        max 0 (2 * a - |ω|) := by
      rw [Real.volume_real_Icc, max_comm]
      apply congrArg (max (0 : ℝ))
      rcases le_total 0 ω with hω | hω
      · rw [abs_of_nonneg hω, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
      · rw [abs_of_nonpos hω, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
    rw [hvol]
    unfold tentDensity
    rcases le_total (2 * a) |ω| with hge | hle
    · have h1 : 1 - |ω| / (2 * a) ≤ 0 := by
        rw [sub_nonpos, one_le_div (by positivity)]
        exact hge
      rw [max_eq_left h1, max_eq_left (by linarith : 2 * a - |ω| ≤ 0)]
      ring
    · have h1 : 0 ≤ 1 - |ω| / (2 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact hle
      rw [max_eq_right h1, max_eq_right (by linarith : 0 ≤ 2 * a - |ω|)]
      field_simp [ha.ne']
  have hbox_ft : ∫ y : ℝ, Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * (box y : ℂ) =
      (Real.sinc (a * t) : ℂ) := by
    have hind : (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * (box y : ℂ)) =
        Set.indicator (Set.Icc (-a) a)
          (fun y ↦ ((2 * a)⁻¹ : ℂ) * Complex.exp (Complex.I * (y : ℂ) * (t : ℂ))) := by
      funext y
      by_cases hy : y ∈ Set.Icc (-a) a
      · simp [box, hy, mul_comm]
      · simp [box, hy]
    rw [hind, integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
      intervalIntegral.integral_const_mul]
    by_cases ht : t = 0
    · subst ht
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
        Real.sinc_zero, Complex.ofReal_one, Complex.real_smul, mul_one]
      have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have h2a : (2 : ℂ) * (a : ℂ) ≠ 0 := mul_ne_zero two_ne_zero ha_c
      push_cast
      have hdiff : (a : ℂ) - -(a : ℂ) = 2 * (a : ℂ) := by ring
      rw [hdiff, inv_mul_cancel₀ h2a]
    · have hderiv : ∀ y : ℝ,
          HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) /
            (Complex.I * (t : ℂ))) (Complex.exp (Complex.I * (y : ℂ) * (t : ℂ))) y := by
        intro y
        have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 y := by
          simpa using (hasDerivAt_id y).ofReal_comp
        have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ) * (t : ℂ))
            (Complex.I * (t : ℂ)) y := by
          simpa using (h0.const_mul Complex.I).mul_const (t : ℂ)
        have h2 := h1.cexp.div_const (Complex.I * (t : ℂ))
        convert h2 using 1
        have ht_c : (t : ℂ) ≠ 0 := by exact_mod_cast ht
        field_simp [Complex.I_ne_zero, ht_c]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
        (Continuous.intervalIntegrable (by fun_prop) (-a) a)
      rw [hftc, Real.sinc_of_ne_zero (mul_ne_zero ha.ne' ht)]
      have hsin : Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) -
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (t : ℂ)) =
          2 * Complex.I * (Real.sin (a * t) : ℂ) := by
        rw [Complex.ofReal_sin, Complex.sin]
        push_cast
        have h1 : Complex.I * (a : ℂ) * (t : ℂ) = ((a : ℂ) * (t : ℂ)) * Complex.I := by ring
        have h2 : Complex.I * -(a : ℂ) * (t : ℂ) = -((a : ℂ) * (t : ℂ)) * Complex.I := by ring
        rw [h1, h2]
        field_simp [Complex.I_ne_zero]
        ring_nf
        simp
        ring
      have hne_it : Complex.I * (t : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast ht)
      have hne_a : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have hne_t : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      rw [← sub_div, hsin]
      push_cast
      field_simp [hne_it, hne_a, hne_t]
  -- Now apply Fubini's theorem to `∫ ω, e^{i ω t} (∫ y, box y * box (ω - y)) dω`.
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) *
        ((box p.2 : ℂ) * (box (p.1 - p.2) : ℂ))) (volume.prod volume) := by
    have hnorm := integrable_conv_prod hbox_m hbox_m hbox_int hbox_int
    refine Integrable.mono' hnorm ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
    · have hm1 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ))) := by
        fun_prop
      have hm2 : Measurable (fun p : ℝ × ℝ ↦ (box p.2 : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (hbox_m.comp measurable_snd)
      have hm3 : Measurable (fun p : ℝ × ℝ ↦ (box (p.1 - p.2) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (hbox_m.comp (measurable_fst.sub measurable_snd))
      exact (hm1.mul (hm2.mul hm3)).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      have hexp : ‖Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ))‖ = 1 := by
        have : Complex.I * (p.1 : ℂ) * (t : ℂ) = ((p.1 * t : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, one_mul]
  have hinner_shift : ∀ y : ℝ,
      ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((box y : ℂ) * (box (ω - y) : ℂ)) =
        (Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * (box y : ℂ)) *
          (∫ z : ℝ, Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)) * (box z : ℂ)) := by
    intro y
    have hshift :
        (∫ ω : ℝ, Complex.exp (Complex.I * ((ω - y + y : ℝ) : ℂ) * (t : ℂ)) *
          ((box y : ℂ) * (box (ω - y) : ℂ))) =
        ∫ z : ℝ, Complex.exp (Complex.I * ((z + y : ℝ) : ℂ) * (t : ℂ)) *
          ((box y : ℂ) * (box z : ℂ)) :=
      MeasureTheory.integral_sub_right_eq_self (fun z : ℝ ↦
        Complex.exp (Complex.I * ((z + y : ℝ) : ℂ) * (t : ℂ)) * ((box y : ℂ) * (box z : ℂ))) y
    have hrew : (fun ω : ℝ ↦ Complex.exp (Complex.I * ((ω - y + y : ℝ) : ℂ) * (t : ℂ)) *
        ((box y : ℂ) * (box (ω - y) : ℂ))) =
        fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((box y : ℂ) * (box (ω - y) : ℂ)) := by
      funext ω; simp [sub_add_cancel]
    rw [hrew] at hshift
    rw [hshift, ← integral_const_mul]
    congr 1; funext z
    have hexp : Complex.exp (Complex.I * ((z + y : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  calc
    ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (tentDensity a ω : ℂ)
      = ∫ ω : ℝ, ∫ y : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((box y : ℂ) * (box (ω - y) : ℂ)) := by
        congr 1; funext ω
        have hcoe : ((∫ y : ℝ, box y * box (ω - y) : ℝ) : ℂ) =
            ∫ y : ℝ, ((box y * box (ω - y) : ℝ) : ℂ) :=
          (integral_ofReal (f := fun y ↦ box y * box (ω - y))).symm
        rw [hconv ω, hcoe, ← integral_const_mul]
        congr 1; funext y
        push_cast; rfl
    _ = ∫ y : ℝ, ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((box y : ℂ) * (box (ω - y) : ℂ)) :=
        MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ y : ℝ, (Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * (box y : ℂ)) *
          (∫ z : ℝ, Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)) * (box z : ℂ)) := by
        simp_rw [hinner_shift]
    _ = ((Real.sinc (a * t) : ℂ)) * ((Real.sinc (a * t) : ℂ)) := by
        rw [hbox_ft, integral_mul_const, hbox_ft]
    _ = ((Real.sinc (a * t)) ^ 2 : ℂ) := by rw [sq]

/-- Iterated convolution frequency density for `compactBumpPartialProd`. -/
private noncomputable def bumpFreqDensity (Δ : ℝ) : ℕ → ℝ → ℝ
  | 0 => tentDensity (compactBumpSeq Δ 0)
  | N + 1 => fun ω ↦
      ∫ y : ℝ, bumpFreqDensity Δ N y * tentDensity (compactBumpSeq Δ (N + 1)) (ω - y)

private theorem bumpFreqDensity_properties {Δ : ℝ} (hΔ : 0 < Δ) (N : ℕ) :
    Continuous (bumpFreqDensity Δ N) ∧
    (∀ ω : ℝ, 0 ≤ bumpFreqDensity Δ N ω) ∧
    (∀ ω : ℝ, 2 * ∑ n ∈ Finset.range (N + 1), compactBumpSeq Δ n ≤ |ω| →
      bumpFreqDensity Δ N ω = 0) ∧
    Integrable (bumpFreqDensity Δ N) ∧
    (∀ t : ℝ, ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
      (bumpFreqDensity Δ N ω : ℂ) = (compactBumpPartialProd Δ N t : ℂ)) := by
  induction N with
  | zero =>
    have ha0 := compactBumpSeq_pos hΔ 0
    refine ⟨continuous_tentDensity _, tentDensity_nonneg ha0, ?_, integrable_tentDensity ha0, ?_⟩
    · intro ω hω
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton] at hω
      exact tentDensity_eq_zero_of_abs_ge ha0 hω
    · intro t
      rw [compactBumpPartialProd_zero]
      unfold bumpFreqDensity
      simpa [Complex.ofReal_pow] using integral_exp_mul_I_tentDensity ha0 t
  | succ N ih =>
    obtain ⟨hcontN, hnnN, hsuppN, hintN, hftN⟩ := ih
    set a := compactBumpSeq Δ (N + 1)
    have ha : 0 < a := compactBumpSeq_pos hΔ (N + 1)
    have hcont : Continuous (bumpFreqDensity Δ (N + 1)) := by
      unfold bumpFreqDensity
      refine MeasureTheory.continuous_of_dominated
        (bound := fun y ↦ bumpFreqDensity Δ N y * (2 * a)⁻¹) ?_ ?_ ?_ ?_
      · intro ω
        exact (hcontN.mul ((continuous_tentDensity a).comp
          (continuous_const.sub continuous_id))).aestronglyMeasurable
      · intro ω
        refine Filter.Eventually.of_forall fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnN y) (tentDensity_nonneg ha _))]
        refine mul_le_mul_of_nonneg_left ?_ (hnnN y)
        unfold tentDensity
        have h1 : max (0 : ℝ) (1 - |ω - y| / (2 * a)) ≤ 1 :=
          max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) (by positivity)))
        nlinarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * a)]
      · exact hintN.mul_const _
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        exact continuous_const.mul ((continuous_tentDensity a).comp
          (continuous_id.sub continuous_const))
    have hnn : ∀ ω : ℝ, 0 ≤ bumpFreqDensity Δ (N + 1) ω := fun ω ↦
      integral_nonneg fun y ↦ mul_nonneg (hnnN y) (tentDensity_nonneg ha _)
    have hsupp : ∀ ω : ℝ, 2 * ∑ n ∈ Finset.range (N + 2), compactBumpSeq Δ n ≤ |ω| →
        bumpFreqDensity Δ (N + 1) ω = 0 := by
      intro ω hω
      rw [Finset.sum_range_succ, mul_add] at hω
      unfold bumpFreqDensity
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : 2 * ∑ n ∈ Finset.range (N + 1), compactBumpSeq Δ n ≤ |y|
      · rw [hsuppN y hy, zero_mul]; rfl
      · push Not at hy
        have hwy : 2 * a ≤ |ω - y| := by
          have htri : |ω| ≤ |ω - y| + |y| := by
            have := abs_add_le (ω - y) y; simpa using this
          linarith
        rw [show compactBumpSeq Δ (N + 1) = a from rfl,
          tentDensity_eq_zero_of_abs_ge ha hwy, mul_zero]; rfl
    have hint : Integrable (bumpFreqDensity Δ (N + 1)) := by
      set R := 2 * ∑ n ∈ Finset.range (N + 2), compactBumpSeq Δ n
      have hR_nn : 0 ≤ R := mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun n _ ↦ (compactBumpSeq_pos hΔ n).le)
      refine hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
          fun ω hω ↦ ?_)
      rw [Function.mem_support] at hω
      by_contra hnot
      have hge : R ≤ |ω| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        rcases hnot with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      exact hω (hsupp ω hge)
    have hft : ∀ t : ℝ, ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (bumpFreqDensity Δ (N + 1) ω : ℂ) = (compactBumpPartialProd Δ (N + 1) t : ℂ) := by
      intro t
      have hprod_int : Integrable (fun p : ℝ × ℝ ↦
          Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) *
            ((bumpFreqDensity Δ N p.2 : ℂ) * (tentDensity a (p.1 - p.2) : ℂ)))
          (volume.prod volume) := by
        have hnorm := integrable_conv_prod hcontN.measurable (continuous_tentDensity a).measurable
          hintN (integrable_tentDensity ha)
        refine Integrable.mono' hnorm ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
        · have hc : Continuous (fun p : ℝ × ℝ ↦
              Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) *
                ((bumpFreqDensity Δ N p.2 : ℂ) * (tentDensity a (p.1 - p.2) : ℂ))) := by
            have h1 : Continuous (fun p : ℝ × ℝ ↦
                Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ))) := by fun_prop
            have h2 : Continuous (fun p : ℝ × ℝ ↦ (bumpFreqDensity Δ N p.2 : ℂ)) :=
              Complex.continuous_ofReal.comp (hcontN.comp continuous_snd)
            have h3 : Continuous (fun p : ℝ × ℝ ↦ (tentDensity a (p.1 - p.2) : ℂ)) :=
              Complex.continuous_ofReal.comp ((continuous_tentDensity a).comp
                (continuous_fst.sub continuous_snd))
            exact h1.mul (h2.mul h3)
          exact hc.aestronglyMeasurable
        · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
          have hexp : ‖Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ))‖ = 1 := by
            have : Complex.I * (p.1 : ℂ) * (t : ℂ) = ((p.1 * t : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          rw [hexp, one_mul]
      have hinner_shift : ∀ y : ℝ,
          ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
              ((bumpFreqDensity Δ N y : ℂ) * (tentDensity a (ω - y) : ℂ)) =
            (Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * (bumpFreqDensity Δ N y : ℂ)) *
              (∫ z : ℝ, Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)) * (tentDensity a z : ℂ)) := by
        intro y
        have hshift :
            (∫ ω : ℝ, Complex.exp (Complex.I * ((ω - y + y : ℝ) : ℂ) * (t : ℂ)) *
              ((bumpFreqDensity Δ N y : ℂ) * (tentDensity a (ω - y) : ℂ))) =
            ∫ z : ℝ, Complex.exp (Complex.I * ((z + y : ℝ) : ℂ) * (t : ℂ)) *
              ((bumpFreqDensity Δ N y : ℂ) * (tentDensity a z : ℂ)) :=
          MeasureTheory.integral_sub_right_eq_self (fun z : ℝ ↦
            Complex.exp (Complex.I * ((z + y : ℝ) : ℂ) * (t : ℂ)) *
              ((bumpFreqDensity Δ N y : ℂ) * (tentDensity a z : ℂ))) y
        have hrew : (fun ω : ℝ ↦
            Complex.exp (Complex.I * ((ω - y + y : ℝ) : ℂ) * (t : ℂ)) *
              ((bumpFreqDensity Δ N y : ℂ) * (tentDensity a (ω - y) : ℂ))) =
            fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
              ((bumpFreqDensity Δ N y : ℂ) * (tentDensity a (ω - y) : ℂ)) := by
          funext ω; simp [sub_add_cancel]
        rw [hrew] at hshift
        rw [hshift, ← integral_const_mul]
        congr 1; funext z
        have hexp : Complex.exp (Complex.I * ((z + y : ℝ) : ℂ) * (t : ℂ)) =
            Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp]; ring
      calc
        ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
            (bumpFreqDensity Δ (N + 1) ω : ℂ)
          = ∫ ω : ℝ, ∫ y : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
              ((bumpFreqDensity Δ N y : ℂ) * (tentDensity a (ω - y) : ℂ)) := by
            congr 1; funext ω
            have hstep : bumpFreqDensity Δ (N + 1) ω =
                ∫ y : ℝ, bumpFreqDensity Δ N y * tentDensity a (ω - y) := rfl
            have hcoe : ((∫ y : ℝ, bumpFreqDensity Δ N y * tentDensity a (ω - y) : ℝ) : ℂ) =
                ∫ y : ℝ, ((bumpFreqDensity Δ N y * tentDensity a (ω - y) : ℝ) : ℂ) :=
              (integral_ofReal (f := fun y ↦ bumpFreqDensity Δ N y * tentDensity a (ω - y))).symm
            rw [hstep, hcoe, ← integral_const_mul]
            congr 1; funext y
            push_cast; rfl
        _ = ∫ y : ℝ, ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
              ((bumpFreqDensity Δ N y : ℂ) * (tentDensity a (ω - y) : ℂ)) :=
            MeasureTheory.integral_integral_swap hprod_int
        _ = ∫ y : ℝ, (Complex.exp (Complex.I * (y : ℂ) * (t : ℂ)) * (bumpFreqDensity Δ N y : ℂ)) *
              (∫ z : ℝ, Complex.exp (Complex.I * (z : ℂ) * (t : ℂ)) * (tentDensity a z : ℂ)) := by
            simp_rw [hinner_shift]
        _ = (compactBumpPartialProd Δ N t : ℂ) * ((Real.sinc (a * t)) ^ 2 : ℂ) := by
            rw [integral_exp_mul_I_tentDensity ha t, integral_mul_const, hftN t]
        _ = (compactBumpPartialProd Δ (N + 1) t : ℂ) := by
            rw [compactBumpPartialProd_succ]
            push_cast; rfl
    exact ⟨hcont, hnn, hsupp, hint, hft⟩

/-- Compact frequency support of `compactBumpC Δ`: `f̂_Δ(ν) = 0` for all `|ν| ≥ Δ`
(in particular for all `ν ∉ [-Δ, Δ]` and at the boundary `±Δ`, `lem:compact_bump`). -/
theorem fourierTransform_compactBumpC_eq_zero {Δ : ℝ} (hΔ : 0 < Δ) {ν : ℝ} (hν : Δ ≤ |ν|) :
    fourierTransform (compactBumpC Δ) ν = 0 := by
  -- Step 1: For every partial product `P_N`, `fourierTransform P_N ν = 0` by Fourier inversion.
  have hPN_ft : ∀ N : ℕ,
      ∫ t : ℝ, Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) *
        (compactBumpPartialProd Δ N t : ℂ) = 0 := by
    intro N
    obtain ⟨hcont, _, hsupp, hint, hft⟩ := bumpFreqDensity_properties hΔ N
    set g : ℝ → ℂ := fun u ↦ ((2 * Real.pi : ℝ) : ℂ) * (bumpFreqDensity Δ N (2 * Real.pi * u) : ℂ)
    have hg_cont : Continuous g :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (hcont.comp (continuous_const.mul continuous_id)))
    have hg_int : Integrable g :=
      ((hint.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)).ofReal).const_mul _
    have hinv_eq : 𝓕⁻ g = fun t : ℝ ↦ (compactBumpPartialProd Δ N t : ℂ) := by
      funext t
      rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
      have hsub : ∫ u : ℝ, Complex.exp (↑(-2 * Real.pi * u * -t) * Complex.I) • g u =
          ∫ ω : ℝ, Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (bumpFreqDensity Δ N ω : ℂ) := by
        have hcomp := Measure.integral_comp_mul_left
          (fun ω : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (bumpFreqDensity Δ N ω : ℂ))
          (2 * Real.pi)
        rw [abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
          Complex.real_smul] at hcomp
        have hmul := congrArg (((2 * Real.pi : ℝ) : ℂ) * ·) hcomp
        have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hpi_ne, one_mul,
          ← integral_const_mul] at hmul
        rw [← hmul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only [g]
        rw [smul_eq_mul]
        have harg : (↑(-2 * Real.pi * u * -t) : ℂ) * Complex.I =
            Complex.I * ↑(2 * Real.pi * u) * ↑t := by
          push_cast; ring
        rw [harg]
        ring
      rw [hsub, hft t]
    have hFg_int : Integrable (𝓕 g) := by
      have hfeq : 𝓕 g = fun t : ℝ ↦ (compactBumpPartialProd Δ N t : ℂ) := by
        funext t
        have h1 : 𝓕 g t = 𝓕⁻ g (-t) := by
          rw [Real.fourierInv_eq_fourier_neg, neg_neg]
        rw [h1, hinv_eq]
        dsimp only
        rw [compactBumpPartialProd_neg]
      rw [hfeq]
      refine Integrable.mono' (integrable_sinc_sq (compactBumpSeq_pos hΔ 0))
        (Complex.continuous_ofReal.comp
          (continuous_compactBumpPartialProd Δ N)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (compactBumpPartialProd_nonneg Δ N t)]
      have h0 : compactBumpPartialProd Δ N t ≤ compactBumpPartialProd Δ 0 t :=
        antitone_compactBumpPartialProd Δ t (Nat.zero_le N)
      rwa [compactBumpPartialProd_zero] at h0
    have hinv := hg_cont.fourier_fourierInv_eq hg_int hFg_int
    have heval := congrFun hinv (ν / (2 * Real.pi))
    rw [hinv_eq] at heval
    have hF_eq : 𝓕 (fun t : ℝ ↦ (compactBumpPartialProd Δ N t : ℂ)) (ν / (2 * Real.pi)) =
        ∫ t : ℝ, Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) *
          (compactBumpPartialProd Δ N t : ℂ) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [smul_eq_mul]
      congr 2
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp [hpi_ne]
    rw [← hF_eq, heval]
    simp only [g]
    have hmul_div : 2 * Real.pi * (ν / (2 * Real.pi)) = ν :=
      mul_div_cancel₀ ν (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    rw [hmul_div, hsupp ν ((two_mul_sum_compactBumpSeq_lt hΔ N).le.trans hν)]
    simp
  -- Step 2: Take `N → ∞` by dominated convergence!
  have hlim : Filter.Tendsto
      (fun N : ℕ ↦ ∫ t : ℝ, Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) *
        (compactBumpPartialProd Δ N t : ℂ))
      Filter.atTop
      (nhds (∫ t : ℝ, Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) *
        (compactBumpProd Δ t : ℂ))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ (Real.sinc (compactBumpSeq Δ 0 * t)) ^ 2)
      ?_ (integrable_sinc_sq (compactBumpSeq_pos hΔ 0)) ?_ ?_
    · intro N
      have hc : Continuous (fun t : ℝ ↦
          Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) *
            (compactBumpPartialProd Δ N t : ℂ)) := by
        have h1 : Continuous (fun t : ℝ ↦ Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))) := by
          fun_prop
        have h2 : Continuous (fun t : ℝ ↦ (compactBumpPartialProd Δ N t : ℂ)) :=
          Complex.continuous_ofReal.comp (continuous_compactBumpPartialProd Δ N)
        exact h1.mul h2
      exact hc.aestronglyMeasurable
    · intro N
      refine Filter.Eventually.of_forall fun t ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (compactBumpPartialProd_nonneg Δ N t)]
      have hexp : ‖Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ))‖ = 1 := by
        have : -Complex.I * (ν : ℂ) * (t : ℂ) = ((-(ν * t) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, one_mul]
      have h0 : compactBumpPartialProd Δ N t ≤ compactBumpPartialProd Δ 0 t :=
        antitone_compactBumpPartialProd Δ t (Nat.zero_le N)
      rwa [compactBumpPartialProd_zero] at h0
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      exact tendsto_const_nhds.mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_compactBumpPartialProd Δ t))
  have hzero : ∫ t : ℝ, Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) *
      (compactBumpProd Δ t : ℂ) = 0 := by
    have hconst : Filter.Tendsto
        (fun N : ℕ ↦ ∫ t : ℝ, Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) *
          (compactBumpPartialProd Δ N t : ℂ)) Filter.atTop (nhds 0) := by
      simp_rw [hPN_ft]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hconst
  rw [fourierTransform_eq_integral]
  have hrew : (fun t : ℝ ↦ Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) * compactBumpC Δ t) =
      fun t : ℝ ↦ (compactBumpConst Δ : ℂ) *
        (Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) * (compactBumpProd Δ t : ℂ)) := by
    funext t
    rw [compactBumpC_apply, compactBump_eq_const_mul_prod]
    push_cast; ring
  rw [hrew, integral_const_mul, hzero, mul_zero, mul_zero]

/-- Value of the Fourier transform at `ν = 0`: `f̂_Δ(0) = 1` (`lem:compact_bump`). -/
theorem fourierTransform_compactBumpC_zero {Δ : ℝ} (hΔ : 0 < Δ) :
    fourierTransform (compactBumpC Δ) 0 = 1 := by
  rw [fourierTransform_zero]
  have hfun : compactBumpC Δ = fun t ↦ (compactBump Δ t : ℂ) := by
    funext t; exact compactBumpC_apply Δ t
  have hint_eq : ∫ t : ℝ, (compactBump Δ t : ℂ) = ((∫ t : ℝ, compactBump Δ t : ℝ) : ℂ) :=
    integral_ofReal
  rw [hfun]
  dsimp only
  rw [hint_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    integral_compactBump hΔ, Complex.ofReal_one]

/-- **Lemma (Compactly supported bump functions)** (`lem:compact_bump`, repaired with
`a_n = a_1 / (n (ln n)^2)` and `Δ > 0`, matching BMNS 2012 Lemma 2.3): bundles normalization,
nonnegativity, subexponential decay for `t ≥ exp(1 / √2) / Δ`, compact Fourier support `[-Δ, Δ]`
(including endpoints), and `f̂_Δ(0) = 1`. -/
theorem compact_bump_properties {Δ : ℝ} (hΔ : 0 < Δ) :
    HasSum (compactBumpSeq Δ) (Δ / 2) ∧
    (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, compactBump Δ t = 1 ∧
    (∀ t : ℝ, 0 ≤ compactBump Δ t) ∧
    (∀ t : ℝ, Real.exp (1 / Real.sqrt 2) / Δ ≤ t →
      compactBump Δ t ≤
        2 * Real.sqrt (2 * Real.pi) * (Real.exp 1 * Δ) ^ 2 * t *
          Real.exp (-(2 / 7) * (Δ * t) / (Real.log (Δ * t)) ^ 2)) ∧
    (∀ ν : ℝ, Δ ≤ |ν| → fourierTransform (compactBumpC Δ) ν = 0) ∧
    fourierTransform (compactBumpC Δ) 0 = 1 :=
  ⟨hasSum_compactBumpSeq Δ, integral_compactBump hΔ, compactBump_nonneg hΔ,
    fun _ ht ↦ (compactBump_decay_bound hΔ ht).2,
    fun _ hν ↦ fourierTransform_compactBumpC_eq_zero hΔ hν,
    fourierTransform_compactBumpC_zero hΔ⟩

end CompactFourierSupport

section ExactlyBlockDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma (Exactly block-diagonal)** (Section 4.2, lines 504–517 of `arXiv:2512.10247`):
for a `Δ`-gapped Hamiltonian (`Δ > 0`) with ground state `ψ₀` and a Hermitian observable `A`, the
filtered operator `Â_{f_Δ}` for the bump function `compactBumpC Δ` is Hermitian and exactly
block-diagonal in the energy basis:
`Â_{f_Δ} = |ψ₀⟩⟨ψ₀| A |ψ₀⟩⟨ψ₀| + A^⊥` for some `A^⊥` annihilating `|ψ₀⟩` and `⟨ψ₀|`. -/
theorem exactly_block_diagonal_compactBump {H A : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ ι}
    {Δ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (hΔ : 0 < Δ) (hA : A.IsHermitian) :
    (filteredOp H A (compactBumpC Δ)).IsHermitian ∧
    ∃ A_perp : Matrix ι ι ℂ,
      A_perp.IsHermitian ∧
      A_perp.toEuclideanLin ψ₀ = 0 ∧
      (A_perpᴴ).toEuclideanLin ψ₀ = 0 ∧
      filteredOp H A (compactBumpC Δ) =
        Cslib.Quantum.pureState ψ₀ * A * Cslib.Quantum.pureState ψ₀ + A_perp := by
  set P₀ : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ₀
  set Q : Matrix ι ι ℂ := 1 - P₀
  set Af : Matrix ι ι ℂ := filteredOp H A (compactBumpC Δ)
  have hf_int : Integrable (compactBumpC Δ) := integrable_compactBumpC hΔ
  have hf_real : ∀ t : ℝ, (compactBumpC Δ t).im = 0 := fun t ↦ by
    rw [compactBumpC_apply]; exact Complex.ofReal_im _
  have hAf_herm : Af.IsHermitian := isHermitian_filteredOp h.isHermitian hA hf_int hf_real
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (isHermitian_pureState ψ₀).eq]
  have hQ_ψ₀ : Q.toEuclideanLin ψ₀ = 0 := by
    simp only [Q, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, P₀,
      pureState_toEuclideanLin, inner_self_eq_norm_sq_to_K, h.norm_ground]
    simp
  refine ⟨hAf_herm, Q * Af * Q, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hQ_herm.eq, hAf_herm.eq, Matrix.mul_assoc]
  · rw [toEuclideanLin_mul_apply, hQ_ψ₀, map_zero]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ_herm.eq, hAf_herm.eq,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hQ_ψ₀, map_zero, map_zero]
  · have hP0_diag : P₀ * Af * P₀ = P₀ * A * P₀ :=
      pureState_mul_filteredOp_mul_pureState h A hf_int (fourierTransform_compactBumpC_zero hΔ)
    have hQAfP0 : Q * Af * P₀ = 0 := by
      rw [show Af = filteredOp H A (compactBumpC Δ) from rfl,
        excited_mul_filteredOp_mul_pureState h hΔ A hf_int]
      have hD : ∑ j : ι,
          (if h.isHermitian.eigenvalues j = groundEnergy h then (0 : ℂ)
           else fourierTransform (compactBumpC Δ)
             (-(h.isHermitian.eigenvalues j - groundEnergy h))) •
            eigenProj h.isHermitian j = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hj
        · simp
        · have hge : groundEnergy h + Δ ≤ h.isHermitian.eigenvalues j := by
            rcases h.eigenvalue_eq_or_ge j with heq | hge
            · exact absurd heq hj
            · exact hge
          have hν_ge : Δ ≤ |-(h.isHermitian.eigenvalues j - groundEnergy h)| := by
            rw [abs_neg, abs_of_nonneg (by linarith)]
            linarith
          rw [fourierTransform_compactBumpC_eq_zero hΔ hν_ge, zero_smul]
      rw [hD, Matrix.zero_mul, Matrix.zero_mul]
    have hP0AfQ : P₀ * Af * Q = 0 := by
      have h1 := congrArg Matrix.conjTranspose hQAfP0
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (isHermitian_pureState ψ₀).eq,
        hAf_herm.eq, hQ_herm.eq, Matrix.conjTranspose_zero] at h1
      rwa [← Matrix.mul_assoc] at h1
    have hdecomp : Af = P₀ * Af * P₀ + Q * Af * Q + Q * Af * P₀ + P₀ * Af * Q := by
      have h1 : Af = (P₀ + Q) * Af * (P₀ + Q) := by simp [Q]
      have h2 : (P₀ + Q) * Af * (P₀ + Q) =
          P₀ * Af * P₀ + Q * Af * Q + Q * Af * P₀ + P₀ * Af * Q := by
        simp only [Matrix.add_mul, Matrix.mul_add]
        abel
      exact h1.trans h2
    calc
      Af = P₀ * Af * P₀ + Q * Af * Q + Q * Af * P₀ + P₀ * Af * Q := hdecomp
      _ = P₀ * A * P₀ + Q * Af * Q := by rw [hP0_diag, hQAfP0, hP0AfQ, add_zero, add_zero]

end ExactlyBlockDiagonal

end Papers.arxiv_2512_10247
