module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalle Leppälä, "On raw moments of the
   binomial distribution", arXiv:2504.05766, https://arxiv.org/abs/2504.05766. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05766.SaddleChi
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import PaperLib.Combinatorics.MatroidHodge.LogConcave
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Uniform Log-Asymptotics for Stirling Numbers and Weights

This module proves the uniform log-asymptotics from `moments.tex:186-206` under standard Lean
axioms without external megatheorems:
- Knuth's effective Stirling bounds (`knuth_factorial_bounds`, `abs_log_factorial_sub_le`).
- Saddle-point upper bound (`stirlingSecond_le_saddle`) from the exponential generating series.
- Uniform saddle-point lower bound (`exists_stirlingSecond_saddle_lower`) via log-concavity,
  unimodality, and fourth-moment anticoncentration of sums of i.i.d. zero-truncated Poisson
  variables.
- Uniform log-asymptotics for `S(k, j)` (`stirlingSecond_log_asymptotic`), falling factorials
  `(n)_j` (`descFactorial_log_asymptotic`), and Stirling weights `S(k, j) (n)_j p^j`
  (`stirlingWeight_log_asymptotic`).
-/

namespace Papers.arxiv_2504_05766

public section

open Finset Filter

/-! ### 1. Knuth's Effective Stirling Bounds -/

/-- Knuth's effective Stirling bounds `k^k / e^(k - 1) ≤ k! ≤ k^(k + 1) / e^(k - 1)` for all
`k ≥ 1` (`moments.tex:189`). -/
theorem knuth_factorial_bounds {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ k / Real.exp ((k : ℝ) - 1) ≤ (k.factorial : ℝ) ∧
      (k.factorial : ℝ) ≤ (k : ℝ) ^ (k + 1) / Real.exp ((k : ℝ) - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hexp_split : Real.exp (m : ℝ) = Real.exp ((m : ℝ) - 1) * Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; ring
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
    rw [hcast, add_sub_cancel_right, hfac]
    constructor
    · have h1 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
        have hle : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (m : ℝ))]
        have hpow := pow_le_pow_left₀ (by positivity) hle m
        rw [← Real.exp_nat_mul, show (m : ℝ) * (1 / (m : ℝ)) = 1 by field_simp] at hpow
        exact hpow
      have hratio : ((m : ℝ) + 1) ^ m ≤ (m : ℝ) ^ m * Real.exp 1 := by
        rw [show 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) by field_simp, div_pow,
          div_le_iff₀ (pow_pos hmpos m)] at h1
        linarith
      have hnum : ((m : ℝ) + 1) ^ (m + 1) / Real.exp (m : ℝ) ≤
          ((m : ℝ) + 1) * ((m : ℝ) ^ m / Real.exp ((m : ℝ) - 1)) := by
        rw [hexp_split, div_le_iff₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _)), pow_succ']
        have hcancel : ((m : ℝ) + 1) * ((m : ℝ) ^ m / Real.exp ((m : ℝ) - 1)) *
            (Real.exp ((m : ℝ) - 1) * Real.exp 1) =
            ((m : ℝ) + 1) * ((m : ℝ) ^ m * Real.exp 1) := by
          have := (Real.exp_pos ((m : ℝ) - 1)).ne'; field_simp
        rw [hcancel]; exact mul_le_mul_of_nonneg_left hratio hm1pos.le
      exact hnum.trans (mul_le_mul_of_nonneg_left ih.1 hm1pos.le)
    · have h1 : ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) ≤ Real.exp (-1) := by
        have hle : (m : ℝ) / ((m : ℝ) + 1) ≤ Real.exp (-1 / ((m : ℝ) + 1)) := by
          have := Real.add_one_le_exp (-1 / ((m : ℝ) + 1))
          have hrew : -1 / ((m : ℝ) + 1) + 1 = (m : ℝ) / ((m : ℝ) + 1) := by field_simp; ring
          linarith
        have hpow := pow_le_pow_left₀ (by positivity) hle (m + 1)
        rw [← Real.exp_nat_mul, show ((m + 1 : ℕ) : ℝ) * (-1 / ((m : ℝ) + 1)) = -1 by
          push_cast; field_simp] at hpow
        exact hpow
      have hratio : (m : ℝ) ^ (m + 1) * Real.exp 1 ≤ ((m : ℝ) + 1) ^ (m + 1) := by
        rw [div_pow, div_le_iff₀ (pow_pos hm1pos (m + 1))] at h1
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
        have hcancel : Real.exp (-1) * ((m : ℝ) + 1) ^ (m + 1) * Real.exp 1 =
            ((m : ℝ) + 1) ^ (m + 1) := by
          calc _ = (Real.exp (-1) * Real.exp 1) * ((m : ℝ) + 1) ^ (m + 1) := by ring
            _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        linarith
      have hnum : ((m : ℝ) + 1) * ((m : ℝ) ^ (m + 1) / Real.exp ((m : ℝ) - 1)) ≤
          ((m : ℝ) + 1) ^ (m + 1 + 1) / Real.exp (m : ℝ) := by
        rw [hexp_split, le_div_iff₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
          pow_succ' ((m : ℝ) + 1) (m + 1)]
        have hcancel : ((m : ℝ) + 1) * ((m : ℝ) ^ (m + 1) / Real.exp ((m : ℝ) - 1)) *
            (Real.exp ((m : ℝ) - 1) * Real.exp 1) =
            ((m : ℝ) + 1) * ((m : ℝ) ^ (m + 1) * Real.exp 1) := by
          have := (Real.exp_pos ((m : ℝ) - 1)).ne'; field_simp
        rw [hcancel]; exact mul_le_mul_of_nonneg_left hratio hm1pos.le
      exact (mul_le_mul_of_nonneg_left ih.2 hm1pos.le).trans hnum

/-- Logarithmic consequence of Knuth's factorial bounds (`moments.tex:189`). -/
theorem abs_log_factorial_sub_le {k : ℕ} (hk : 1 ≤ k) :
    |Real.log (k.factorial : ℝ) - ((k : ℝ) * Real.log k - k)| ≤ Real.log k + 1 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hfacpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have ⟨hlo, hhi⟩ := knuth_factorial_bounds hk
  have h1 := Real.log_le_log (div_pos (pow_pos hkpos k) (Real.exp_pos _)) hlo
  rw [Real.log_div (pow_pos hkpos k).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at h1
  have h2 := Real.log_le_log hfacpos hhi
  rw [Real.log_div (pow_pos hkpos (k + 1)).ne' (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp] at h2
  push_cast at h2
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  rw [abs_le]; constructor <;> linarith

/-! ### 2. Saddle-Point Upper Bound on Stirling Numbers of the Second Kind -/

/-- Saddle-point upper bound `S(k, j) ≤ (k! / j!) (e^x - 1)^j / x^k` for any `x > 0`. -/
theorem stirlingSecond_le_saddle {k j : ℕ} {x : ℝ} (hx : 0 < x) :
    (Nat.stirlingSecond k j : ℝ) ≤
      (k.factorial : ℝ) / (j.factorial : ℝ) * (Real.exp x - 1) ^ j / x ^ k := by
  have hsum := Real.hasSum_stirlingSecond_div_factorial j x
  have hterm : (Nat.stirlingSecond k j : ℝ) * x ^ k / (k.factorial : ℝ) ≤
      (Real.exp x - 1) ^ j / (j.factorial : ℝ) := by
    have hle := hsum.summable.le_tsum k (fun n _ ↦ by positivity)
    rwa [hsum.tsum_eq] at hle
  have hkfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hkfac] at hterm
  refine (le_div_iff₀ (pow_pos hx k)).mpr ?_
  calc (Nat.stirlingSecond k j : ℝ) * x ^ k
      ≤ (Real.exp x - 1) ^ j / (j.factorial : ℝ) * (k.factorial : ℝ) := hterm
    _ = (k.factorial : ℝ) / (j.factorial : ℝ) * (Real.exp x - 1) ^ j := by ring

/-! ### 3. Zero-Truncated Poisson Unimodality, Moments, and Saddle-Point Lower Bound -/

private noncomputable def ztpSingle (x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else x ^ m / ((m.factorial : ℝ) * (Real.exp x - 1))

private noncomputable def ztpPmf (x : ℝ) (j m : ℕ) : ℝ :=
  (j.factorial : ℝ) / (Real.exp x - 1) ^ j * (Nat.stirlingSecond m j : ℝ) * x ^ m /
    (m.factorial : ℝ)

private noncomputable def ztpMean (x : ℝ) : ℝ := x * Real.exp x / (Real.exp x - 1)

private noncomputable def ztpVar (x : ℝ) : ℝ :=
  x * Real.exp x * (Real.exp x - 1 - x) / (Real.exp x - 1) ^ 2

private noncomputable def ztpM4 (x : ℝ) : ℝ :=
  (x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 + x) * Real.exp x / (Real.exp x - 1) -
    4 * ztpMean x * ((x ^ 3 + 3 * x ^ 2 + x) * Real.exp x / (Real.exp x - 1)) +
    6 * (ztpMean x) ^ 2 * ((x ^ 2 + x) * Real.exp x / (Real.exp x - 1)) -
    3 * (ztpMean x) ^ 4

private lemma exp_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)

private lemma ztpSingle_nonneg {x : ℝ} (hx : 0 < x) (m : ℕ) : 0 ≤ ztpSingle x m := by
  unfold ztpSingle; split_ifs
  · exact le_rfl
  · have := exp_sub_one_pos hx; positivity

private lemma ztpSingle_pos {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) : 0 < ztpSingle x m := by
  unfold ztpSingle; simp only [show m ≠ 0 by omega, ↓reduceIte]
  have := exp_sub_one_pos hx
  have : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  positivity

private lemma ztpPmf_nonneg {x : ℝ} (hx : 0 < x) (j m : ℕ) : 0 ≤ ztpPmf x j m := by
  unfold ztpPmf; have := exp_sub_one_pos hx; positivity

private lemma ztpPmf_zero (x : ℝ) (m : ℕ) : ztpPmf x 0 m = if m = 0 then 1 else 0 := by
  unfold ztpPmf; cases m with
  | zero => simp
  | succ m => simp [Nat.stirlingSecond_succ_zero]

private lemma ztpPmf_one {x : ℝ} (hx : 0 < x) (m : ℕ) : ztpPmf x 1 m = ztpSingle x m := by
  unfold ztpPmf ztpSingle; cases m with
  | zero => simp
  | succ m =>
    have hE := (exp_sub_one_pos hx).ne'
    have hfac : ((m + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, Nat.stirlingSecond_one_right,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    field_simp

private lemma ztpPmf_succ_eq_conv {x : ℝ} (hx : 0 < x) (j m : ℕ) :
    ztpPmf x (j + 1) m = ∑ p ∈ Finset.antidiagonal m, ztpSingle x p.1 * ztpPmf x j p.2 := by
  have hps := congrArg (PowerSeries.coeff m) (PowerSeries.stirlingSecondPow_mul (R := ℝ) 1 j)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_smul, smul_eq_mul] at hps
  simp only [PowerSeries.coeff_stirlingSecondPow, eq_ratCast, Rat.cast_div, Rat.cast_natCast] at hps
  have hch : ((1 + j).choose 1 : ℝ) = (j : ℝ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  rw [hch, show 1 + j = j + 1 by omega] at hps
  have hE : Real.exp x - 1 ≠ 0 := (exp_sub_one_pos hx).ne'
  have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  unfold ztpPmf; rw [hfac, pow_succ']
  have hlhs :
      (((j : ℝ) + 1) * (j.factorial : ℝ)) / ((Real.exp x - 1) * (Real.exp x - 1) ^ j) *
        (Nat.stirlingSecond m (j + 1) : ℝ) * x ^ m / (m.factorial : ℝ) =
      (j.factorial : ℝ) / ((Real.exp x - 1) * (Real.exp x - 1) ^ j) * x ^ m *
        (((j : ℝ) + 1) * ((Nat.stirlingSecond m (j + 1) : ℝ) / (m.factorial : ℝ))) := by ring
  rw [hlhs, ← hps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [show x ^ m = x ^ p.1 * x ^ p.2 by rw [← hp, pow_add]]
  rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
  · simp [h0, ztpSingle]
  · unfold ztpSingle; simp only [hpos.ne', ↓reduceIte]
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hr, Nat.stirlingSecond_one_right]
    have h1 : ((r.succ).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h2 : (p.2.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have h3 : (Real.exp x - 1) ^ j ≠ 0 := pow_ne_zero j hE
    push_cast; field_simp

private noncomputable def ztpPoly (x : ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (N + 1), Polynomial.C (ztpSingle x r) * Polynomial.X ^ r

private lemma coeff_ztpPoly (x : ℝ) (N r : ℕ) :
    (ztpPoly x N).coeff r = if r ≤ N then ztpSingle x r else 0 := by
  change (Polynomial.lcoeff ℝ r) (ztpPoly x N) = _
  unfold ztpPoly; rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (N + 1)) r (ztpSingle x)]
  simp

private lemma ztpPoly_hasLogConcaveCoeffsAt {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (ztpPoly x N).HasLogConcaveCoeffsAt N := by
  refine ⟨?_, fun i ↦ ?_, ?_, ?_⟩
  · refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun r hr ↦ ?_)
    have hrle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    calc (Polynomial.C (ztpSingle x r) * Polynomial.X ^ r).degree
        ≤ (Polynomial.C (ztpSingle x r)).degree + (Polynomial.X ^ r).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (r : WithBot ℕ) :=
          add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le r)
      _ = (r : WithBot ℕ) := zero_add _
      _ ≤ (N : WithBot ℕ) := WithBot.coe_le_coe.mpr hrle
  · simp only [coeff_ztpPoly, Nat.lt_succ_iff.mp i.2, ↓reduceIte]; exact ztpSingle_nonneg hx i.1
  · intro i j k hij _ hai _
    dsimp only at hai ⊢
    simp only [coeff_ztpPoly, Nat.lt_succ_iff.mp i.2, Nat.lt_succ_iff.mp j.2, ↓reduceIte] at hai ⊢
    have hi1 : 1 ≤ i.1 := by
      by_contra h0; have : i.1 = 0 := by omega
      simp [this, ztpSingle] at hai
    exact ztpSingle_pos hx (le_trans hi1 (Fin.le_iff_val_le_val.mp hij))
  · intro r hr
    dsimp only
    simp only [coeff_ztpPoly, show r ≤ N by omega, show r + 2 ≤ N by omega,
      show r + 1 ≤ N by omega, ↓reduceIte]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [ztpSingle, ↓reduceIte, zero_mul]; exact sq_nonneg _
    · unfold ztpSingle
      simp only [hrpos.ne', show r + 2 ≠ 0 by omega, show r + 1 ≠ 0 by omega, ↓reduceIte]
      have hE := exp_sub_one_pos hx
      have hfac : ((r + 1).factorial : ℝ) ^ 2 ≤ (r.factorial : ℝ) * ((r + 2).factorial : ℝ) := by
        rw [Nat.factorial_succ (r + 1), sq, Nat.factorial_succ r]; push_cast
        have : (0 : ℝ) ≤ r.factorial := by positivity
        nlinarith
      have hlhs : x ^ r / ((r.factorial : ℝ) * (Real.exp x - 1)) *
          (x ^ (r + 2) / (((r + 2).factorial : ℝ) * (Real.exp x - 1))) =
          x ^ (2 * r + 2) / ((r.factorial : ℝ) * ((r + 2).factorial : ℝ) *
            (Real.exp x - 1) ^ 2) := by
        rw [div_mul_div_comm, ← pow_add]; congr 1 <;> ring
      have hrhs : (x ^ (r + 1) / (((r + 1).factorial : ℝ) * (Real.exp x - 1))) ^ 2 =
          x ^ (2 * r + 2) / (((r + 1).factorial : ℝ) ^ 2 * (Real.exp x - 1) ^ 2) := by
        rw [div_pow, ← pow_mul, mul_pow]; congr 1; ring
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hfac (sq_nonneg _))

private lemma coeff_ztpPoly_pow {x : ℝ} (hx : 0 < x) (N j : ℕ) :
    ∀ m ≤ N, ((ztpPoly x N) ^ j).coeff m = ztpPmf x j m := by
  induction j with
  | zero =>
    intro m _; rw [pow_zero, Polynomial.coeff_one, ztpPmf_zero]
  | succ j ih =>
    intro m hm; rw [pow_succ', Polynomial.coeff_mul, ztpPmf_succ_eq_conv hx]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    simp only [coeff_ztpPoly, show p.1 ≤ N by omega, ↓reduceIte, ih p.2 (by omega)]

private lemma ztpPmf_unimodal_min_le {x : ℝ} (hx : 0 < x) {j a k b : ℕ}
    (hj : 1 ≤ j) (hak : a ≤ k) (hkb : k ≤ b) :
    min (ztpPmf x j a) (ztpPmf x j b) ≤ ztpPmf x j k := by
  have hpow_lc : ∀ r : ℕ, ((ztpPoly x b) ^ r).HasLogConcaveCoeffsAt (r * b) := fun r ↦ by
    induction r with
    | zero =>
      rw [pow_zero, zero_mul]
      exact (Polynomial.hasUltraLogConcaveCoeffsAt_zero_one (R := ℝ)).hasLogConcaveCoeffsAt
    | succ r ihr =>
      rw [pow_succ', show (r + 1) * b = b + r * b by ring]
      exact (ztpPoly_hasLogConcaveCoeffsAt hx b).mul ihr
  obtain ⟨_, hc0, hnoz, hlc⟩ := hpow_lc j
  obtain ⟨mode, hmode⟩ := hlc.isUnimodalFin (Nat.succ_pos (j * b)) hc0 hnoz
  have hjb : b ≤ j * b := Nat.le_mul_of_pos_left b (by omega)
  have ha_eq := coeff_ztpPoly_pow hx b j a (hak.trans hkb)
  have hk_eq := coeff_ztpPoly_pow hx b j k hkb
  have hb_eq := coeff_ztpPoly_pow hx b j b le_rfl
  rcases le_total (⟨k, by omega⟩ : Fin (j * b + 1)) mode with hkm | hmk
  · have hle := hmode.mono_left (i := ⟨a, by omega⟩) (Fin.mk_le_mk.mpr hak) hkm
    rw [ha_eq, hk_eq] at hle; exact (min_le_left _ _).trans hle
  · have hle := hmode.anti_right hmk (j := ⟨b, by omega⟩) (Fin.mk_le_mk.mpr hkb)
    rw [hb_eq, hk_eq] at hle; exact (min_le_right _ _).trans hle

private lemma summable_pow_mul_ztpPmf {x : ℝ} (hx : 0 < x) (j r : ℕ) :
    Summable fun m : ℕ ↦ (m : ℝ) ^ r * ztpPmf x j m := by
  have hE := exp_sub_one_pos hx
  have hdom := ((Real.hasSum_stirlingSecond_div_factorial j (Real.exp 1 * x)).summable).mul_left
    ((r.factorial : ℝ) * ((j.factorial : ℝ) / (Real.exp x - 1) ^ j))
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) (ztpPmf_nonneg hx j m))
    (fun m ↦ ?_) hdom
  have hbound : (m : ℝ) ^ r ≤ (r.factorial : ℝ) * (Real.exp 1) ^ m := by
    have hsum := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (m : ℝ)
    have hterm := hsum.summable.le_tsum r (fun n _ ↦ by positivity)
    rw [hsum.tsum_eq, ← Real.exp_eq_exp_ℝ, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos r),
      show Real.exp (m : ℝ) = (Real.exp 1) ^ m by rw [← Real.exp_nat_mul, mul_one]] at hterm
    linarith
  unfold ztpPmf; rw [mul_pow]
  calc (m : ℝ) ^ r * ((j.factorial : ℝ) / (Real.exp x - 1) ^ j * (Nat.stirlingSecond m j : ℝ) *
        x ^ m / (m.factorial : ℝ))
      ≤ ((r.factorial : ℝ) * (Real.exp 1) ^ m) * ((j.factorial : ℝ) / (Real.exp x - 1) ^ j *
          (Nat.stirlingSecond m j : ℝ) * x ^ m / (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = _ := by ring

private lemma summable_norm_sub_pow_mul_ztpPmf {x : ℝ} (hx : 0 < x) (c : ℝ) (j r : ℕ) :
    Summable fun m : ℕ ↦ ‖((m : ℝ) - c) ^ r * ztpPmf x j m‖ := by
  have hdom : Summable fun m : ℕ ↦
      (2 : ℝ) ^ r * ((m : ℝ) ^ r * ztpPmf x j m) +
        (2 : ℝ) ^ r * |c| ^ r * ((m : ℝ) ^ 0 * ztpPmf x j m) :=
    ((summable_pow_mul_ztpPmf hx j r).mul_left _).add
      ((summable_pow_mul_ztpPmf hx j 0).mul_left _)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (ztpPmf_nonneg hx j m), pow_zero, one_mul]
  have h1 : |(m : ℝ) - c| ^ r ≤ (2 : ℝ) ^ r * (m : ℝ) ^ r + (2 : ℝ) ^ r * |c| ^ r := by
    have htri : |(m : ℝ) - c| ≤ (m : ℝ) + |c| := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using abs_sub (m : ℝ) c
    have hmax : (m : ℝ) + |c| ≤ 2 * max (m : ℝ) |c| := by
      linarith [le_max_left (m : ℝ) |c|, le_max_right (m : ℝ) |c|]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) (htri.trans hmax) r
    rw [mul_pow] at hpow
    rcases le_total (m : ℝ) |c| with hle | hle
    · rw [max_eq_right hle] at hpow; linarith [show 0 ≤ (2 : ℝ) ^ r * (m : ℝ) ^ r by positivity]
    · rw [max_eq_left hle] at hpow; linarith [show 0 ≤ (2 : ℝ) ^ r * |c| ^ r by positivity]
  calc |(m : ℝ) - c| ^ r * ztpPmf x j m
      ≤ ((2 : ℝ) ^ r * (m : ℝ) ^ r + (2 : ℝ) ^ r * |c| ^ r) * ztpPmf x j m :=
        mul_le_mul_of_nonneg_right h1 (ztpPmf_nonneg hx j m)
    _ = _ := by ring

private lemma hasSum_descFactorial_ztpSingle {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : 1 ≤ r) :
    HasSum (fun m : ℕ ↦ (m.descFactorial r : ℝ) * ztpSingle x m)
      (x ^ r * Real.exp x / (Real.exp x - 1)) := by
  have hscaled : HasSum (fun n : ℕ ↦ (x ^ r / (Real.exp x - 1)) * (x ^ n / (n.factorial : ℝ)))
      (x ^ r * Real.exp x / (Real.exp x - 1)) := by
    convert (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x).mul_left
      (x ^ r / (Real.exp x - 1)) using 1
    rw [← Real.exp_eq_exp_ℝ]; ring
  rw [← hasSum_nat_add_iff' r]
  have hzero : ∑ i ∈ Finset.range r, (i.descFactorial r : ℝ) * ztpSingle x i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul]
  rw [hzero, sub_zero]
  refine hscaled.congr_fun fun n ↦ ?_
  unfold ztpSingle; simp only [show n + r ≠ 0 by omega, ↓reduceIte]
  have hfac : ((n + r).descFactorial r : ℝ) * (n.factorial : ℝ) = ((n + r).factorial : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (n := n + r) (k := r) (by omega)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast (mul_comm n.factorial _ ▸ h)
  have hnr : ((n + r).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + r)).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hdiv : ((n + r).descFactorial r : ℝ) / ((n + r).factorial : ℝ) = 1 / (n.factorial : ℝ) := by
    rw [div_eq_div_iff hnr hn, one_mul, hfac]
  symm
  calc (x ^ r / (Real.exp x - 1)) * (x ^ n / (n.factorial : ℝ))
      = x ^ (n + r) / (Real.exp x - 1) * (1 / (n.factorial : ℝ)) := by rw [pow_add]; ring
    _ = x ^ (n + r) / (Real.exp x - 1) *
          (((n + r).descFactorial r : ℝ) / ((n + r).factorial : ℝ)) := by rw [← hdiv]
    _ = _ := by
        have hE : Real.exp x - 1 ≠ 0 := (exp_sub_one_pos hx).ne'
        field_simp

private lemma hasSum_ztpSingle_zero {x : ℝ} (hx : 0 < x) : HasSum (ztpSingle x) 1 := by
  have hE := (exp_sub_one_pos hx).ne'
  have hscaled := (Real.hasSum_stirlingSecond_div_factorial 1 x).mul_left (1 / (Real.exp x - 1))
  rw [show 1 / (Real.exp x - 1) * ((Real.exp x - 1) ^ 1 / ((1 : ℕ).factorial : ℝ)) = 1 by
    simp [hE]] at hscaled
  refine hscaled.congr_fun fun m ↦ ?_
  rw [← ztpPmf_one hx m]; unfold ztpPmf; simp [div_eq_mul_inv]; ring

private lemma ztpSingle_central_moments {x : ℝ} (hx : 0 < x) :
    HasSum (fun m : ℕ ↦ ((m : ℝ) - ztpMean x) * ztpSingle x m) 0 ∧
      HasSum (fun m : ℕ ↦ ((m : ℝ) - ztpMean x) ^ 2 * ztpSingle x m) (ztpVar x) ∧
      HasSum (fun m : ℕ ↦ ((m : ℝ) - ztpMean x) ^ 4 * ztpSingle x m) (ztpM4 x) := by
  have h0 := hasSum_ztpSingle_zero hx
  have hd1 := hasSum_descFactorial_ztpSingle hx (r := 1) le_rfl
  have hd2 := hasSum_descFactorial_ztpSingle hx (r := 2) (by omega)
  have hd3 := hasSum_descFactorial_ztpSingle hx (r := 3) (by omega)
  have hd4 := hasSum_descFactorial_ztpSingle hx (r := 4) (by omega)
  have hm1 : HasSum (fun m : ℕ ↦ (m : ℝ) * ztpSingle x m) (ztpMean x) := by
    convert hd1 using 1 <;> [ext m; skip] <;> simp [ztpMean]
  have hdesc2 : ∀ m : ℕ, (m.descFactorial 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := fun m ↦ by
    cases m with
    | zero => simp
    | succ m => simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]; push_cast; ring
  have hdesc3 : ∀ m : ℕ, (m.descFactorial 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) :=
    fun m ↦ by
      rcases m with _ | _ | m <;>
        [simp; simp; (simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]; push_cast; ring)]
  have hdesc4 : ∀ m : ℕ, (m.descFactorial 4 : ℝ) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) := fun m ↦ by
    rcases m with _ | _ | _ | m <;>
      [simp; simp; simp;
        (simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]; push_cast; ring)]
  have hm2 : HasSum (fun m : ℕ ↦ (m : ℝ) ^ 2 * ztpSingle x m)
      ((x ^ 2 + x) * Real.exp x / (Real.exp x - 1)) := by
    convert hd2.add hd1 using 1
    · ext m; rw [hdesc2 m, Nat.descFactorial_one]; ring
    · ring
  have hm3 : HasSum (fun m : ℕ ↦ (m : ℝ) ^ 3 * ztpSingle x m)
      ((x ^ 3 + 3 * x ^ 2 + x) * Real.exp x / (Real.exp x - 1)) := by
    convert (hd3.add (hd2.mul_left 3)).add hd1 using 1
    · ext m; rw [hdesc3 m, hdesc2 m, Nat.descFactorial_one]; ring
    · ring
  have hm4 : HasSum (fun m : ℕ ↦ (m : ℝ) ^ 4 * ztpSingle x m)
      ((x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 + x) * Real.exp x / (Real.exp x - 1)) := by
    convert ((hd4.add (hd3.mul_left 6)).add (hd2.mul_left 7)).add hd1 using 1
    · ext m; rw [hdesc4 m, hdesc3 m, hdesc2 m, Nat.descFactorial_one]; ring
    · ring
  refine ⟨?_, ?_, ?_⟩
  · convert hm1.sub (h0.mul_left (ztpMean x)) using 1 <;> [ext m; skip] <;> ring
  · convert (hm2.sub (hm1.mul_left (2 * ztpMean x))).add (h0.mul_left ((ztpMean x) ^ 2)) using 1
    · ext m; ring
    · have hE := (exp_sub_one_pos hx).ne'; unfold ztpMean ztpVar; field_simp; ring
  · convert (((hm4.sub (hm3.mul_left (4 * ztpMean x))).add
        (hm2.mul_left (6 * (ztpMean x) ^ 2))).sub
        (hm1.mul_left (4 * (ztpMean x) ^ 3))).add (h0.mul_left ((ztpMean x) ^ 4)) using 1
    · ext m; ring
    · unfold ztpM4; ring

private lemma hasSum_antidiagonal_mul {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g n‖) :
    HasSum (fun m : ℕ ↦ ∑ p ∈ Finset.antidiagonal m, f p.1 * g p.2) (a * b) := by
  have hrange := hasSum_sum_range_mul_of_summable_norm hfn hgn
  rw [hf.tsum_eq, hg.tsum_eq] at hrange
  exact hrange.congr_fun fun m ↦
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i * g j) m

private lemma ztpPmf_moments {x : ℝ} (hx : 0 < x) (j : ℕ) :
    HasSum (ztpPmf x j) 1 ∧
      HasSum (fun m : ℕ ↦ ((m : ℝ) - j * ztpMean x) * ztpPmf x j m) 0 ∧
      HasSum (fun m : ℕ ↦ ((m : ℝ) - j * ztpMean x) ^ 2 * ztpPmf x j m) (j * ztpVar x) ∧
      HasSum (fun m : ℕ ↦ ((m : ℝ) - j * ztpMean x) ^ 4 * ztpPmf x j m)
        (j * ztpM4 x + 3 * (j : ℝ) * ((j : ℝ) - 1) * (ztpVar x) ^ 2) := by
  set μ := ztpMean x; set v := ztpVar x; set m4 := ztpM4 x
  have h1_0 := hasSum_ztpSingle_zero hx
  have ⟨h1_1, h1_2, h1_4⟩ := ztpSingle_central_moments hx
  have h1_norm : ∀ r : ℕ, Summable fun n : ℕ ↦ ‖((n : ℝ) - μ) ^ r * ztpSingle x n‖ := fun r ↦ by
    simpa only [ztpPmf_one hx] using summable_norm_sub_pow_mul_ztpPmf hx μ 1 r
  have h1_3 : HasSum (fun n : ℕ ↦ ((n : ℝ) - μ) ^ 3 * ztpSingle x n)
      (∑' n : ℕ, ((n : ℝ) - μ) ^ 3 * ztpSingle x n) := (h1_norm 3).of_norm.hasSum
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hasSum_ite_eq 0 (1 : ℝ)).congr_fun fun m ↦ ztpPmf_zero x m
    · exact (hasSum_ite_eq 0 (0 : ℝ)).congr_fun fun m ↦ by rw [ztpPmf_zero]; cases m <;> simp
    · simp only [Nat.cast_zero, zero_mul]
      exact (hasSum_ite_eq 0 (0 : ℝ)).congr_fun fun m ↦ by rw [ztpPmf_zero]; cases m <;> simp
    · simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      exact (hasSum_ite_eq 0 (0 : ℝ)).congr_fun fun m ↦ by rw [ztpPmf_zero]; cases m <;> simp
  | succ j ih =>
    obtain ⟨hj0, hj1, hj2, hj4⟩ := ih
    have hj_norm : ∀ r : ℕ, Summable fun n : ℕ ↦ ‖((n : ℝ) - j * μ) ^ r * ztpPmf x j n‖ :=
      fun r ↦ summable_norm_sub_pow_mul_ztpPmf hx (j * μ) j r
    have hj3 : HasSum (fun n : ℕ ↦ ((n : ℝ) - j * μ) ^ 3 * ztpPmf x j n)
        (∑' n : ℕ, ((n : ℝ) - j * μ) ^ 3 * ztpPmf x j n) := (hj_norm 3).of_norm.hasSum
    have hsplit : ∀ (m : ℕ) (p : ℕ × ℕ), p ∈ Finset.antidiagonal m →
        ((m : ℝ) - ((j + 1 : ℕ) : ℝ) * μ) = ((p.1 : ℝ) - μ) + ((p.2 : ℝ) - j * μ) := by
      intro m p hp; rw [Finset.mem_antidiagonal] at hp
      have : (m : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast hp.symm
      push_cast; linarith
    have h1n0 : Summable fun n : ℕ ↦ ‖ztpSingle x n‖ := by simpa using h1_norm 0
    have h1n1 : Summable fun n : ℕ ↦ ‖((n : ℝ) - μ) * ztpSingle x n‖ := by simpa using h1_norm 1
    have hjn0 : Summable fun n : ℕ ↦ ‖ztpPmf x j n‖ := by simpa using hj_norm 0
    have hjn1 : Summable fun n : ℕ ↦ ‖((n : ℝ) - j * μ) * ztpPmf x j n‖ := by simpa using hj_norm 1
    have hc00 := hasSum_antidiagonal_mul h1_0 hj0 h1n0 hjn0
    have hc10 := hasSum_antidiagonal_mul h1_1 hj0 h1n1 hjn0
    have hc01 := hasSum_antidiagonal_mul h1_0 hj1 h1n0 hjn1
    have hc20 := hasSum_antidiagonal_mul h1_2 hj0 (h1_norm 2) hjn0
    have hc11 := hasSum_antidiagonal_mul h1_1 hj1 h1n1 hjn1
    have hc02 := hasSum_antidiagonal_mul h1_0 hj2 h1n0 (hj_norm 2)
    have hc40 := hasSum_antidiagonal_mul h1_4 hj0 (h1_norm 4) hjn0
    have hc31 := hasSum_antidiagonal_mul h1_3 hj1 (h1_norm 3) hjn1
    have hc22 := hasSum_antidiagonal_mul h1_2 hj2 (h1_norm 2) (hj_norm 2)
    have hc13 := hasSum_antidiagonal_mul h1_1 hj3 h1n1 (hj_norm 3)
    have hc04 := hasSum_antidiagonal_mul h1_0 hj4 h1n0 (hj_norm 4)
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hc00 using 1
      · ext m; exact ztpPmf_succ_eq_conv hx j m
      · ring
    · convert hc10.add hc01 using 1
      · ext m; rw [ztpPmf_succ_eq_conv hx, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp ↦ by rw [hsplit m p hp]; ring
      · ring
    · convert (hc20.add (hc11.mul_left 2)).add hc02 using 1
      · ext m; rw [ztpPmf_succ_eq_conv hx, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp ↦ by rw [hsplit m p hp]; ring
      · push_cast; ring
    · convert (((hc40.add (hc31.mul_left 4)).add (hc22.mul_left 6)).add
          (hc13.mul_left 4)).add hc04 using 1
      · ext m; rw [ztpPmf_succ_eq_conv hx, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p hp ↦ by rw [hsplit m p hp]; ring
      · push_cast; ring

private lemma tsum_cauchy_schwarz {f g : ℕ → ℝ}
    (hf : Summable fun m ↦ f m ^ 2) (hg : Summable fun m ↦ g m ^ 2)
    (hfg : Summable fun m ↦ f m * g m) :
    (∑' m, f m * g m) ^ 2 ≤ (∑' m, f m ^ 2) * (∑' m, g m ^ 2) := by
  set A := ∑' m, f m ^ 2; set B := ∑' m, f m * g m; set D := ∑' m, g m ^ 2
  have hA : 0 ≤ A := tsum_nonneg fun m ↦ sq_nonneg (f m)
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hf0 : ∀ m, f m = 0 := fun m ↦ by
      have hle : f m ^ 2 ≤ A := hf.le_tsum m (fun n _ ↦ sq_nonneg (f n))
      rw [← hA0] at hle; exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    have hB0 : B = 0 := by simp [B, hf0]
    rw [hB0, ← hA0]; norm_num
  · have hnn : 0 ≤ ∑' m, (A * g m - B * f m) ^ 2 := tsum_nonneg fun m ↦ sq_nonneg _
    have heq : (fun m ↦ (A * g m - B * f m) ^ 2) =
        fun m ↦ A ^ 2 * g m ^ 2 - 2 * A * B * (f m * g m) + B ^ 2 * f m ^ 2 := by
      ext m; ring
    rw [heq, Summable.tsum_add ((hg.mul_left _).sub (hfg.mul_left _)) (hf.mul_left _),
      Summable.tsum_sub (hg.mul_left _) (hfg.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_mul_left] at hnn
    have hfac : A * (A * D - B ^ 2) =
        A ^ 2 * D - 2 * A * B * B + B ^ 2 * A := by ring
    linarith [nonneg_of_mul_nonneg_right (hfac.symm ▸ hnn) hApos]

private lemma ztpVar_pos {x : ℝ} (hx : 0 < x) : 0 < ztpVar x := by
  unfold ztpVar
  have : 0 < Real.exp x - 1 - x := by linarith [Real.add_one_lt_exp hx.ne']
  have := exp_sub_one_pos hx; positivity

private lemma ztpM4_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ ztpM4 x := by
  rw [← (ztpSingle_central_moments hx).2.2.tsum_eq]
  exact tsum_nonneg fun m ↦ mul_nonneg (by positivity) (ztpSingle_nonneg hx m)

private lemma side_mass_lower {p : ℕ → ℝ} {k : ℕ} {V : ℝ}
    (hp_nn : ∀ m, 0 ≤ p m) (hp0 : Summable p)
    (hp2 : HasSum (fun m : ℕ ↦ ((m : ℝ) - k) ^ 2 * p m) V)
    (habs1 : Summable fun m : ℕ ↦ |(m : ℝ) - k| * p m)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑' m : ℕ, if P m then |(m : ℝ) - k| * p m else 0) ^ 2 ≤
      (∑' m : ℕ, if P m then p m else 0) * V := by
  have hind : Summable fun m : ℕ ↦ if P m then p m else 0 :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact hp_nn m; exact le_rfl])
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact hp_nn m]) hp0
  have hprod : Summable fun m : ℕ ↦ if P m then |(m : ℝ) - k| * p m else 0 :=
    Summable.of_nonneg_of_le
      (fun m ↦ by split_ifs <;> [exact mul_nonneg (abs_nonneg _) (hp_nn m); exact le_rfl])
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (abs_nonneg _) (hp_nn m)]) habs1
  have hg2 : Summable fun m : ℕ ↦ (if P m then |(m : ℝ) - k| * Real.sqrt (p m) else 0) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ by
      split_ifs
      · rw [mul_pow, sq_abs, Real.sq_sqrt (hp_nn m)]
      · rw [zero_pow two_ne_zero]; exact mul_nonneg (sq_nonneg _) (hp_nn m)) hp2.summable
  have h := tsum_cauchy_schwarz
    (f := fun m ↦ if P m then Real.sqrt (p m) else 0)
    (g := fun m ↦ if P m then |(m : ℝ) - k| * Real.sqrt (p m) else 0)
    (hind.congr fun m ↦ by split_ifs <;> [exact (Real.sq_sqrt (hp_nn m)).symm; simp]) hg2
    (hprod.congr fun m ↦ by
      split_ifs
      · rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt (hp_nn m)]
      · simp)
  have h1 : (∑' m : ℕ, (if P m then Real.sqrt (p m) else 0) *
      (if P m then |(m : ℝ) - k| * Real.sqrt (p m) else 0)) =
      ∑' m : ℕ, if P m then |(m : ℝ) - k| * p m else 0 := tsum_congr fun m ↦ by
    split_ifs
    · rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt (hp_nn m)]
    · simp
  have h2 : (∑' m : ℕ, (if P m then Real.sqrt (p m) else 0) ^ 2) =
      ∑' m : ℕ, if P m then p m else 0 :=
    tsum_congr fun m ↦ by split_ifs <;> [exact Real.sq_sqrt (hp_nn m); simp]
  have h3 : (∑' m : ℕ, (if P m then |(m : ℝ) - k| * Real.sqrt (p m) else 0) ^ 2) ≤ V := by
    rw [← hp2.tsum_eq]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) hg2 hp2.summable
    split_ifs
    · rw [mul_pow, sq_abs, Real.sq_sqrt (hp_nn m)]
    · rw [zero_pow two_ne_zero]; exact mul_nonneg (sq_nonneg _) (hp_nn m)
  rw [h1, h2] at h
  exact h.trans (mul_le_mul_of_nonneg_left h3
    (tsum_nonneg fun m ↦ by split_ifs <;> [exact hp_nn m; exact le_rfl]))

private lemma tail_mass_upper {p : ℕ → ℝ} {k M : ℕ} {V : ℝ}
    (hp_nn : ∀ m, 0 ≤ p m) (hp0 : Summable p)
    (hp2 : HasSum (fun m : ℕ ↦ ((m : ℝ) - k) ^ 2 * p m) V)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ m, P m → (M : ℝ) ≤ |(m : ℝ) - k|) :
    (M : ℝ) ^ 2 * (∑' m : ℕ, if P m then p m else 0) ≤ V := by
  have hind : Summable fun m : ℕ ↦ if P m then p m else 0 :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact hp_nn m; exact le_rfl])
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact hp_nn m]) hp0
  rw [← tsum_mul_left, ← hp2.tsum_eq]
  refine Summable.tsum_le_tsum (fun m ↦ ?_) (hind.mul_left _) hp2.summable
  split_ifs with h
  · have hsq : (M : ℝ) ^ 2 ≤ ((m : ℝ) - k) ^ 2 := by
      rw [← sq_abs ((m : ℝ) - k)]; exact pow_le_pow_left₀ (Nat.cast_nonneg M) (hP m h) 2
    exact mul_le_mul_of_nonneg_right hsq (hp_nn m)
  · rw [mul_zero]; exact mul_nonneg (sq_nonneg _) (hp_nn m)

private lemma exists_ge_of_window_sum {p : ℕ → ℝ} {S : Finset ℕ} {M : ℕ} {C : ℝ}
    (hp_nn : ∀ m, 0 ≤ p m) (hC : 0 < C) (hM : 1 ≤ M) (hS_ne : S.Nonempty)
    (hcard : S.card ≤ M) (hsum : 1 / (8 * C) ≤ ∑ m ∈ S, p m) :
    ∃ a ∈ S, 1 / (8 * C * M) ≤ p a := by
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image S p hS_ne
  refine ⟨a, ha_mem, ?_⟩
  have hsum_le : ∑ m ∈ S, p m ≤ (M : ℝ) * p a := by
    calc ∑ m ∈ S, p m ≤ ∑ _m ∈ S, p a := Finset.sum_le_sum fun m hm ↦ ha_max m hm
      _ = (S.card : ℝ) * p a := by simp
      _ ≤ (M : ℝ) * p a := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hp_nn a)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  rw [div_le_iff₀ (by positivity)]
  have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * C)).mp hsum
  nlinarith

private lemma tsum_ite_finset_eq_sum (S : Finset ℕ) (p : ℕ → ℝ) :
    (∑' m : ℕ, if m ∈ S then p m else 0) = ∑ m ∈ S, p m := by
  rw [tsum_eq_sum (s := S) (fun m hm ↦ by simp [hm])]
  exact Finset.sum_congr rfl fun m hm ↦ by simp [hm]

private lemma ztpPmf_lower_at_mean {x : ℝ} (hx : 0 < x) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hmean : (j : ℝ) * ztpMean x = (k : ℝ)) :
    1 / (8 * (ztpM4 x / (ztpVar x) ^ 2 + 3) *
      ((Nat.ceil (Real.sqrt (8 * (ztpM4 x / (ztpVar x) ^ 2 + 3) * ((j : ℝ) * ztpVar x))) + 1 : ℕ) :
        ℝ)) ≤ ztpPmf x j k := by
  set p := ztpPmf x j; set v := ztpVar x; set V := (j : ℝ) * v
  set C := ztpM4 x / v ^ 2 + 3; set M : ℕ := Nat.ceil (Real.sqrt (8 * C * V)) + 1
  have hv_pos : 0 < v := ztpVar_pos hx
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hV_pos : 0 < V := mul_pos hj_pos hv_pos
  have hC_pos : 0 < C := by
    have : 0 ≤ ztpM4 x / v ^ 2 := div_nonneg (ztpM4_nonneg hx) (sq_nonneg _); linarith
  have hp_nn : ∀ m, 0 ≤ p m := ztpPmf_nonneg hx j
  have ⟨hp0, hp1, hp2, hp4⟩ := ztpPmf_moments hx j
  rw [hmean] at hp1 hp2 hp4
  have hE4_le : ∑' m : ℕ, ((m : ℝ) - k) ^ 4 * p m ≤ C * V ^ 2 := by
    rw [hp4.tsum_eq]
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hv0 : ztpVar x ≠ 0 := (ztpVar_pos hx).ne'
    have hCV : C * V ^ 2 = (j : ℝ) ^ 2 * ztpM4 x + 3 * (j : ℝ) ^ 2 * (ztpVar x) ^ 2 := by
      dsimp only [C, V, v]; field_simp
    have h1 : (j : ℝ) * ztpM4 x ≤ (j : ℝ) ^ 2 * ztpM4 x :=
      mul_le_mul_of_nonneg_right (by nlinarith) (ztpM4_nonneg hx)
    have h2 : 3 * (j : ℝ) * ((j : ℝ) - 1) * (ztpVar x) ^ 2 ≤
        3 * (j : ℝ) ^ 2 * (ztpVar x) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith
  have hs_abs : ∀ r : ℕ, Summable fun m : ℕ ↦ |(m : ℝ) - k| ^ r * p m := fun r ↦
    (summable_norm_sub_pow_mul_ztpPmf hx (k : ℝ) j r).congr fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hp_nn m)]
  have hs_abs1 : Summable fun m : ℕ ↦ |(m : ℝ) - k| * p m := by simpa [pow_one] using hs_abs 1
  have hCS1 : V ^ 2 ≤ (∑' m : ℕ, |(m : ℝ) - k| * p m) * (∑' m : ℕ, |(m : ℝ) - k| ^ 3 * p m) := by
    have h := tsum_cauchy_schwarz
      (f := fun m ↦ Real.sqrt (|(m : ℝ) - k| * p m))
      (g := fun m ↦ |(m : ℝ) - k| * Real.sqrt (|(m : ℝ) - k| * p m))
      (hs_abs1.congr fun m ↦ (Real.sq_sqrt (mul_nonneg (abs_nonneg _) (hp_nn m))).symm)
      ((hs_abs 3).congr fun m ↦ by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (abs_nonneg _) (hp_nn m))]; ring)
      (hp2.summable.congr fun m ↦ by
        rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc,
          Real.mul_self_sqrt (mul_nonneg (abs_nonneg _) (hp_nn m)), ← mul_assoc, ← sq, sq_abs])
    have heq1 : (∑' m : ℕ, Real.sqrt (|(m : ℝ) - k| * p m) *
        (|(m : ℝ) - k| * Real.sqrt (|(m : ℝ) - k| * p m))) = V := by
      change _ = (j : ℝ) * ztpVar x
      rw [← hp2.tsum_eq]; refine tsum_congr fun m ↦ ?_
      rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc,
        Real.mul_self_sqrt (mul_nonneg (abs_nonneg _) (hp_nn m)), ← mul_assoc, ← sq, sq_abs]
    have heq2 : (∑' m : ℕ, Real.sqrt (|(m : ℝ) - k| * p m) ^ 2) =
        ∑' m : ℕ, |(m : ℝ) - k| * p m :=
      tsum_congr fun m ↦ Real.sq_sqrt (mul_nonneg (abs_nonneg _) (hp_nn m))
    have heq3 : (∑' m : ℕ, (|(m : ℝ) - k| * Real.sqrt (|(m : ℝ) - k| * p m)) ^ 2) =
        ∑' m : ℕ, |(m : ℝ) - k| ^ 3 * p m :=
      tsum_congr fun m ↦ by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (abs_nonneg _) (hp_nn m))]; ring
    rwa [heq1, heq2, heq3] at h
  have hCS2 : (∑' m : ℕ, |(m : ℝ) - k| ^ 3 * p m) ^ 2 ≤ V * (C * V ^ 2) := by
    have h := tsum_cauchy_schwarz
      (f := fun m ↦ |(m : ℝ) - k| * Real.sqrt (p m))
      (g := fun m ↦ ((m : ℝ) - k) ^ 2 * Real.sqrt (p m))
      (hp2.summable.congr fun m ↦ by rw [mul_pow, sq_abs, Real.sq_sqrt (hp_nn m)])
      (hp4.summable.congr fun m ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn m)]; ring)
      ((hs_abs 3).congr fun m ↦ by
        calc |(m : ℝ) - k| ^ 3 * p m = |(m : ℝ) - k| * ((m : ℝ) - k) ^ 2 * p m := by
              rw [← sq_abs]; ring
          _ = |(m : ℝ) - k| * Real.sqrt (p m) * (((m : ℝ) - k) ^ 2 * Real.sqrt (p m)) := by
              rw [show |(m : ℝ) - k| * Real.sqrt (p m) * (((m : ℝ) - k) ^ 2 * Real.sqrt (p m)) =
                |(m : ℝ) - k| * ((m : ℝ) - k) ^ 2 * (Real.sqrt (p m) * Real.sqrt (p m)) by ring,
                Real.mul_self_sqrt (hp_nn m)])
    have heq1 : (∑' m : ℕ, |(m : ℝ) - k| * Real.sqrt (p m) *
        (((m : ℝ) - k) ^ 2 * Real.sqrt (p m))) = ∑' m : ℕ, |(m : ℝ) - k| ^ 3 * p m :=
      tsum_congr fun m ↦ by
        calc _ = |(m : ℝ) - k| * ((m : ℝ) - k) ^ 2 * (Real.sqrt (p m) * Real.sqrt (p m)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (hp_nn m), ← sq_abs]; ring
    have heq2 : (∑' m : ℕ, (|(m : ℝ) - k| * Real.sqrt (p m)) ^ 2) = V := by
      change _ = (j : ℝ) * ztpVar x
      rw [← hp2.tsum_eq]; exact tsum_congr fun m ↦ by rw [mul_pow, sq_abs, Real.sq_sqrt (hp_nn m)]
    have heq3 : (∑' m : ℕ, (((m : ℝ) - k) ^ 2 * Real.sqrt (p m)) ^ 2) =
        ∑' m : ℕ, ((m : ℝ) - k) ^ 4 * p m :=
      tsum_congr fun m ↦ by rw [mul_pow, Real.sq_sqrt (hp_nn m)]; ring
    rw [heq1, heq2, heq3] at h
    exact h.trans (mul_le_mul_of_nonneg_left hE4_le hV_pos.le)
  have hAbs_sq : V / C ≤ (∑' m : ℕ, |(m : ℝ) - k| * p m) ^ 2 := by
    have h4 : V ^ 4 ≤ (∑' m : ℕ, |(m : ℝ) - k| * p m) ^ 2 * (V * (C * V ^ 2)) :=
      calc V ^ 4 = (V ^ 2) ^ 2 := by ring
        _ ≤ ((∑' m : ℕ, |(m : ℝ) - k| * p m) * (∑' m : ℕ, |(m : ℝ) - k| ^ 3 * p m)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hCS1 2
        _ = (∑' m : ℕ, |(m : ℝ) - k| * p m) ^ 2 * (∑' m : ℕ, |(m : ℝ) - k| ^ 3 * p m) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hCS2 (sq_nonneg _)
    rw [div_le_iff₀ hC_pos]
    exact le_of_mul_le_mul_right (by linarith [show V * V ^ 3 = V ^ 4 by ring,
      show (∑' m : ℕ, |(m : ℝ) - k| * p m) ^ 2 * (V * (C * V ^ 2)) =
        (∑' m : ℕ, |(m : ℝ) - k| * p m) ^ 2 * C * V ^ 3 by ring]) (pow_pos hV_pos 3)
  let posPart : ℕ → ℝ := fun m ↦ if k < m then |(m : ℝ) - k| * p m else 0
  let negPart : ℕ → ℝ := fun m ↦ if m < k then |(m : ℝ) - k| * p m else 0
  have hpos_sum : Summable posPart :=
    Summable.of_nonneg_of_le
      (fun m ↦ by
        dsimp [posPart]; split_ifs <;> [exact mul_nonneg (abs_nonneg _) (hp_nn m); exact le_rfl])
      (fun m ↦ by
        dsimp [posPart]; split_ifs <;> [exact le_rfl; exact mul_nonneg (abs_nonneg _) (hp_nn m)])
      hs_abs1
  have hneg_sum : Summable negPart :=
    Summable.of_nonneg_of_le
      (fun m ↦ by
        dsimp [negPart]; split_ifs <;> [exact mul_nonneg (abs_nonneg _) (hp_nn m); exact le_rfl])
      (fun m ↦ by
        dsimp [negPart]; split_ifs <;> [exact le_rfl; exact mul_nonneg (abs_nonneg _) (hp_nn m)])
      hs_abs1
  have hpos_eq_neg : ∑' m : ℕ, posPart m = ∑' m : ℕ, negPart m := by
    have hsub : ∑' m : ℕ, (posPart m - negPart m) = 0 := by
      rw [← hp1.tsum_eq]; refine tsum_congr fun m ↦ ?_
      dsimp [posPart, negPart]
      rcases lt_trichotomy m k with h | rfl | h
      · have hlt : (m : ℝ) < k := by exact_mod_cast h
        simp only [not_lt.mpr h.le, h, ↓reduceIte, zero_sub]
        rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      · simp
      · have hlt : (k : ℝ) < m := by exact_mod_cast h
        simp only [h, not_lt.mpr h.le, ↓reduceIte, sub_zero]
        rw [abs_of_pos (sub_pos.mpr hlt)]
    rw [hpos_sum.tsum_sub hneg_sum] at hsub; linarith
  have hpos_val : ∑' m : ℕ, posPart m = (∑' m : ℕ, |(m : ℝ) - k| * p m) / 2 := by
    have hadd : ∑' m : ℕ, (posPart m + negPart m) = ∑' m : ℕ, |(m : ℝ) - k| * p m :=
      tsum_congr fun m ↦ by
        dsimp [posPart, negPart]
        rcases lt_trichotomy m k with h | rfl | h
        · simp [h, not_lt.mpr h.le]
        · simp
        · simp [h, not_lt.mpr h.le]
    rw [hpos_sum.tsum_add hneg_sum, ← hpos_eq_neg] at hadd; linarith
  have h_side_ge : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∑' m : ℕ, if P m then |(m : ℝ) - k| * p m else 0) =
        (∑' m : ℕ, |(m : ℝ) - k| * p m) / 2 →
      1 / (4 * C) ≤ ∑' m : ℕ, if P m then p m else 0 := by
    intro P _ hPeq
    have hcs := side_mass_lower hp_nn hp0.summable hp2 hs_abs1 P
    rw [hPeq] at hcs
    have hle : (1 / (4 * C)) * V ≤ (∑' m : ℕ, if P m then p m else 0) * V :=
      calc (1 / (4 * C)) * V = (V / C) / 4 := by field_simp
        _ ≤ (∑' m : ℕ, |(m : ℝ) - k| * p m) ^ 2 / 4 :=
            div_le_div_of_nonneg_right hAbs_sq (by norm_num)
        _ = ((∑' m : ℕ, |(m : ℝ) - k| * p m) / 2) ^ 2 := by ring
        _ ≤ _ := hcs
    exact le_of_mul_le_mul_right hle hV_pos
  have h_gt_lower := h_side_ge (fun m ↦ k < m) hpos_val
  have h_lt_lower := h_side_ge (fun m ↦ m < k) (by linarith)
  have hM_sq : 8 * C * V ≤ (M : ℝ) ^ 2 := by
    have h1 : Real.sqrt (8 * C * V) ≤ (M : ℝ) := by
      have := Nat.le_ceil (Real.sqrt (8 * C * V))
      dsimp [M]; push_cast; linarith
    calc 8 * C * V = (Real.sqrt (8 * C * V)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ (M : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have h_tail : ∀ (P : ℕ → Prop) [DecidablePred P],
      (∀ m, P m → (M : ℝ) ≤ |(m : ℝ) - k|) →
      (∑' m : ℕ, if P m then p m else 0) ≤ 1 / (8 * C) := by
    intro P _ hP
    have hle := tail_mass_upper hp_nn hp0.summable hp2 P hP
    have hnn : 0 ≤ ∑' m : ℕ, if P m then p m else 0 :=
      tsum_nonneg fun m ↦ by split_ifs <;> [exact hp_nn m; exact le_rfl]
    have hle2 : 8 * C * V * (∑' m : ℕ, if P m then p m else 0) ≤ V :=
      (mul_le_mul_of_nonneg_right hM_sq hnn).trans hle
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C)]
    exact le_of_mul_le_mul_right (by linarith) hV_pos
  have h_right_tail := h_tail (fun m ↦ k + M < m) fun m hm ↦ by
    have h1 : (k : ℝ) + M < m := by exact_mod_cast hm
    rw [abs_of_pos (by linarith)]; linarith
  have h_left_tail := h_tail (fun m ↦ m + M < k) fun m hm ↦ by
    have h1 : (m : ℝ) + M < k := by exact_mod_cast hm
    rw [abs_of_neg (by linarith)]; linarith
  have h_ind_sum : ∀ (P : ℕ → Prop) [DecidablePred P],
      Summable fun m : ℕ ↦ if P m then p m else 0 := fun P _ ↦
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> [exact hp_nn m; exact le_rfl])
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact hp_nn m]) hp0.summable
  have h_half_C : 1 / (4 * C) - 1 / (8 * C) = 1 / (8 * C) := by
    have hCne : C ≠ 0 := hC_pos.ne'
    field_simp; ring
  have h_right_win : 1 / (8 * C) ≤ ∑ m ∈ Finset.Icc (k + 1) (k + M), p m := by
    have hdecomp : (∑ m ∈ Finset.Icc (k + 1) (k + M), p m) +
        (∑' m : ℕ, if k + M < m then p m else 0) = ∑' m : ℕ, if k < m then p m else 0 := by
      rw [← tsum_ite_finset_eq_sum,
        ← Summable.tsum_add (h_ind_sum (· ∈ Finset.Icc (k + 1) (k + M)))
          (h_ind_sum (fun m ↦ k + M < m))]
      refine tsum_congr fun m ↦ ?_
      simp only [Finset.mem_Icc]
      split_ifs <;> first | (exfalso; omega) | simp
    linarith
  have h_left_win : 1 / (8 * C) ≤ ∑ m ∈ Finset.Icc (k - M) (k - 1), p m := by
    have hdecomp : (∑ m ∈ Finset.Icc (k - M) (k - 1), p m) +
        (∑' m : ℕ, if m + M < k then p m else 0) = ∑' m : ℕ, if m < k then p m else 0 := by
      rw [← tsum_ite_finset_eq_sum,
        ← Summable.tsum_add (h_ind_sum (· ∈ Finset.Icc (k - M) (k - 1)))
          (h_ind_sum (fun m ↦ m + M < k))]
      refine tsum_congr fun m ↦ ?_
      simp only [Finset.mem_Icc]
      split_ifs <;> first | (exfalso; omega) | simp
    linarith
  obtain ⟨b, hb_mem, hb_ge⟩ := exists_ge_of_window_sum hp_nn hC_pos (by omega : 1 ≤ M)
    ⟨k + 1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (by simp) h_right_win
  obtain ⟨a, ha_mem, ha_ge⟩ := exists_ge_of_window_sum hp_nn hC_pos (by omega : 1 ≤ M)
    ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩ (by rw [Nat.card_Icc]; omega) h_left_win
  exact (le_min ha_ge hb_ge).trans (ztpPmf_unimodal_min_le hx hj
    (by have := (Finset.mem_Icc.mp ha_mem).2; omega)
    (by have := (Finset.mem_Icc.mp hb_mem).1; omega))

private lemma continuousOn_ztpVar : ContinuousOn ztpVar (Set.Ioi 0) := fun x hx ↦ by
  have h1 : ContinuousAt (fun t : ℝ ↦ t * Real.exp t * (Real.exp t - 1 - t)) x := by fun_prop
  have h2 : ContinuousAt (fun t : ℝ ↦ (Real.exp t - 1) ^ 2) x := by fun_prop
  exact (h1.div h2 (pow_ne_zero 2 (exp_sub_one_pos hx).ne')).continuousWithinAt

private lemma continuousOn_ztpM4 : ContinuousOn ztpM4 (Set.Ioi 0) := fun x hx ↦ by
  have hE := (exp_sub_one_pos hx).ne'
  have hmean : ContinuousAt ztpMean x := ContinuousAt.div (by fun_prop) (by fun_prop) hE
  have h1 : ContinuousAt (fun t : ℝ ↦
      (t ^ 4 + 6 * t ^ 3 + 7 * t ^ 2 + t) * Real.exp t / (Real.exp t - 1)) x :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hE
  have h2 : ContinuousAt (fun t : ℝ ↦
      4 * ztpMean t * ((t ^ 3 + 3 * t ^ 2 + t) * Real.exp t / (Real.exp t - 1))) x :=
    (continuousAt_const.mul hmean).mul (ContinuousAt.div (by fun_prop) (by fun_prop) hE)
  have h3 : ContinuousAt (fun t : ℝ ↦
      6 * (ztpMean t) ^ 2 * ((t ^ 2 + t) * Real.exp t / (Real.exp t - 1))) x :=
    (continuousAt_const.mul (hmean.pow 2)).mul (ContinuousAt.div (by fun_prop) (by fun_prop) hE)
  exact (((h1.sub h2).add h3).sub (continuousAt_const.mul (hmean.pow 4))).continuousWithinAt

/-- Uniform saddle-point lower bound on `S(k, j)` for `δ k ≤ j ≤ (1 - δ) k`. -/
theorem exists_stirlingSecond_saddle_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, 1 ≤ j → δ * k ≤ j → (j : ℝ) ≤ (1 - δ) * k →
      c / Real.sqrt k *
        ((k.factorial : ℝ) / (j.factorial : ℝ) *
          (Real.exp (saddleChi ((j : ℝ) / k)) - 1) ^ j / (saddleChi ((j : ℝ) / k)) ^ k) ≤
        (Nat.stirlingSecond k j : ℝ) := by
  set xlo := saddleChi (1 - δ); set xhi := saddleChi δ
  have hxlo_pos : 0 < xlo := saddleChi_pos (by linarith) (by linarith)
  have hxlo_le : xlo ≤ xhi :=
    (saddleChi_strictAntiOn ⟨hδ0, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)).le
  set K := Set.Icc xlo xhi
  have hK_ne : K.Nonempty := ⟨xlo, Set.left_mem_Icc.mpr hxlo_le⟩
  have hK_sub : K ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le hxlo_pos hx.1
  obtain ⟨xv_min, hxv_min_mem, hxv_min⟩ :=
    isCompact_Icc.exists_isMinOn hK_ne (continuousOn_ztpVar.mono hK_sub)
  obtain ⟨xv_max, hxv_max_mem, hxv_max⟩ :=
    isCompact_Icc.exists_isMaxOn hK_ne (continuousOn_ztpVar.mono hK_sub)
  obtain ⟨xm_max, hxm_max_mem, hxm_max⟩ :=
    isCompact_Icc.exists_isMaxOn hK_ne (continuousOn_ztpM4.mono hK_sub)
  set vmin := ztpVar xv_min; set vmax := ztpVar xv_max; set m4max := ztpM4 xm_max
  have hvmin_pos := ztpVar_pos (hK_sub hxv_min_mem)
  have hvmax_pos := ztpVar_pos (hK_sub hxv_max_mem)
  have hm4max_nn := ztpM4_nonneg (hK_sub hxm_max_mem)
  set Cmax := m4max / vmin ^ 2 + 3
  have hCmax_pos : 0 < Cmax := by
    have : 0 ≤ m4max / vmin ^ 2 := div_nonneg hm4max_nn (sq_nonneg _); linarith
  set A := 8 * Cmax * (Real.sqrt (8 * Cmax * vmax) + 2)
  refine ⟨1 / A, one_div_pos.mpr (by positivity), fun k hk j hj hlo hhi ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set τ : ℝ := (j : ℝ) / k
  have hτ_lo : δ ≤ τ := (le_div_iff₀ hk_pos).mpr hlo
  have hτ_hi : τ ≤ 1 - δ := (div_le_iff₀ hk_pos).mpr hhi
  have hτ0 : 0 < τ := lt_of_lt_of_le hδ0 hτ_lo
  have hτ1 : τ < 1 := lt_of_le_of_lt hτ_hi (by linarith)
  set x := saddleChi τ
  have hx_pos := saddleChi_pos hτ0 hτ1
  have hx_mem : x ∈ K := ⟨by
    rcases eq_or_lt_of_le hτ_hi with heq | hlt
    · simp [x, xlo, heq]
    · exact (saddleChi_strictAntiOn ⟨hτ0, hτ1⟩ ⟨by linarith, by linarith⟩ hlt).le, by
    rcases eq_or_lt_of_le hτ_lo with heq | hlt
    · simp [x, xhi, heq]
    · exact (saddleChi_strictAntiOn ⟨hδ0, by linarith⟩ ⟨hτ0, hτ1⟩ hlt).le⟩
  have hmean : (j : ℝ) * ztpMean x = (k : ℝ) := by
    unfold ztpMean; rw [saddleChi_eq hτ0 hτ1]; simp only [τ]; field_simp
  have hztp := ztpPmf_lower_at_mean hx_pos hj hk hmean
  set Cx := ztpM4 x / (ztpVar x) ^ 2 + 3
  have hCx_pos : 0 < Cx := by
    have : 0 ≤ ztpM4 x / (ztpVar x) ^ 2 := div_nonneg (ztpM4_nonneg hx_pos) (sq_nonneg _); linarith
  have hCx_le : Cx ≤ Cmax := by
    have := div_le_div₀ hm4max_nn (hxm_max hx_mem) (sq_pos_of_pos hvmin_pos)
      (pow_le_pow_left₀ hvmin_pos.le (hxv_min hx_mem) 2)
    linarith
  have hV_le : (j : ℝ) * ztpVar x ≤ (k : ℝ) * vmax :=
    mul_le_mul (by nlinarith) (hxv_max hx_mem) (ztpVar_pos hx_pos).le hk_pos.le
  have hsqrt_le : Real.sqrt (8 * Cx * ((j : ℝ) * ztpVar x)) ≤
      Real.sqrt (8 * Cmax * vmax) * Real.sqrt k := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hCx_le (by norm_num : (0 : ℝ) ≤ 8)) hV_le
      (mul_nonneg hj_pos.le (ztpVar_pos hx_pos).le) (by positivity)
    linarith
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) hk_pos.le]; exact_mod_cast hk
  have hM_le : ((Nat.ceil (Real.sqrt (8 * Cx * ((j : ℝ) * ztpVar x))) + 1 : ℕ) : ℝ) ≤
      (Real.sqrt (8 * Cmax * vmax) + 2) * Real.sqrt k := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (8 * Cx * ((j : ℝ) * ztpVar x)))
    push_cast; nlinarith
  have hden_le : 8 * Cx *
      ((Nat.ceil (Real.sqrt (8 * Cx * ((j : ℝ) * ztpVar x))) + 1 : ℕ) : ℝ) ≤ A * Real.sqrt k := by
    calc _ ≤ 8 * Cmax * ((Real.sqrt (8 * Cmax * vmax) + 2) * Real.sqrt k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCx_le (by norm_num : (0 : ℝ) ≤ 8)) hM_le
            (by positivity) (by positivity)
      _ = A * Real.sqrt k := by ring
  have hpmf_ge : 1 / A / Real.sqrt k ≤ ztpPmf x j k :=
    calc 1 / A / Real.sqrt k = 1 / (A * Real.sqrt k) := by rw [div_div]
      _ ≤ 1 / (8 * Cx * ((Nat.ceil (Real.sqrt (8 * Cx * ((j : ℝ) * ztpVar x))) + 1 : ℕ) : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hden_le
      _ ≤ ztpPmf x j k := hztp
  unfold ztpPmf at hpmf_ge
  have hE : 0 < Real.exp x - 1 := exp_sub_one_pos hx_pos
  have hkfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hjfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hmul := mul_le_mul_of_nonneg_right hpmf_ge
    (by positivity : 0 ≤ (k.factorial : ℝ) / (j.factorial : ℝ) * (Real.exp x - 1) ^ j / x ^ k)
  have hcancel : (j.factorial : ℝ) / (Real.exp x - 1) ^ j * (Nat.stirlingSecond k j : ℝ) * x ^ k /
      (k.factorial : ℝ) *
      ((k.factorial : ℝ) / (j.factorial : ℝ) * (Real.exp x - 1) ^ j / x ^ k) =
      (Nat.stirlingSecond k j : ℝ) := by
    have hEj : (Real.exp x - 1) ^ j ≠ 0 := (pow_pos hE j).ne'
    have hxk : x ^ k ≠ 0 := (pow_pos hx_pos k).ne'
    field_simp
  linarith

/-! ### 4. Uniform Log-Asymptotics for Stirling Numbers, Falling Factorials, and Weights -/

private lemma log_le_two_mul_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← Real.sq_sqrt ht.le]
    rw [Real.log_pow]; norm_num
  linarith

private lemma eventually_const_mul_sqrt_le {C ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k ∧ C * Real.sqrt k ≤ ε * k := by
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (C / ε) ^ 2 + 1, fun k hk ↦ ⟨by omega, ?_⟩⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_ge : C / ε ≤ Real.sqrt k :=
    (Nat.le_ceil (C / ε)).trans ((Real.le_sqrt (Nat.cast_nonneg _) hk_pos.le).mpr
      (by exact_mod_cast (by omega : Nat.ceil (C / ε) ^ 2 ≤ k)))
  have h1 : C ≤ Real.sqrt k * ε := (div_le_iff₀ hε).mp hsqrt_ge
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg k)
  have hsq : Real.sqrt k * ε * Real.sqrt k = ε * k := by
    calc _ = ε * (Real.sqrt k * Real.sqrt k) := by ring
      _ = ε * k := by rw [Real.mul_self_sqrt hk_pos.le]
  linarith

/-- Uniform log-asymptotic for Stirling numbers of the second kind (`moments.tex:190-194`). -/
theorem stirlingSecond_log_asymptotic {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ j : ℕ, δ * k ≤ j → (j : ℝ) ≤ (1 - δ) * k →
      |Real.log (Nat.stirlingSecond k j : ℝ) -
        ((1 - (j : ℝ) / k) * k * Real.log k +
          (-((j : ℝ) / k) * Real.log ((j : ℝ) / k) - (1 - (j : ℝ) / k) +
            ((j : ℝ) / k) * Real.log (Real.exp (saddleChi ((j : ℝ) / k)) - 1) -
            Real.log (saddleChi ((j : ℝ) / k))) * k)| ≤ ε * k := by
  obtain ⟨c, hc_pos, hc_lower⟩ := exists_stirlingSecond_saddle_lower hδ0 hδ1
  set B : ℝ := |Real.log c| + 2
  have hbig := eventually_const_mul_sqrt_le (C := 5 + B) hε
  have hδk : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) ≤ δ * k := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (1 / δ) + 1, fun k hk ↦ ?_⟩
    have h1 : 1 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / δ) ≤ k))
    have := mul_le_mul_of_nonneg_left h1 hδ0.le
    have : δ * (1 / δ) = 1 := by field_simp
    linarith
  filter_upwards [hbig, hδk] with k ⟨hk1, hBk⟩ hδk1
  intro j hlo hhi
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hj1 : 1 ≤ j := by exact_mod_cast (by linarith : (1 : ℝ) ≤ j)
  have hjk : j ≤ k := by exact_mod_cast (by nlinarith : (j : ℝ) ≤ k)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set τ : ℝ := (j : ℝ) / k
  have hτ0 : 0 < τ := div_pos hj_pos hk_pos
  have hτ1 : τ < 1 := by linarith [(div_le_iff₀ hk_pos).mpr hhi]
  set x := saddleChi τ
  have hx_pos := saddleChi_pos hτ0 hτ1
  have hE_pos := exp_sub_one_pos hx_pos
  have hS_pos : (0 : ℝ) < Nat.stirlingSecond k j := by exact_mod_cast stirlingSecond_pos hj1 hjk
  set Q : ℝ := (k.factorial : ℝ) / (j.factorial : ℝ) * (Real.exp x - 1) ^ j / x ^ k
  have hkfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hjfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hQ_pos : 0 < Q := by positivity
  have hlogQ : Real.log Q = Real.log (k.factorial : ℝ) - Real.log (j.factorial : ℝ) +
      (j : ℝ) * Real.log (Real.exp x - 1) - (k : ℝ) * Real.log x := by
    dsimp only [Q]
    rw [Real.log_div (mul_pos (div_pos hkfac hjfac) (pow_pos hE_pos j)).ne' (pow_pos hx_pos k).ne',
      Real.log_mul (div_pos hkfac hjfac).ne' (pow_pos hE_pos j).ne',
      Real.log_div hkfac.ne' hjfac.ne', Real.log_pow, Real.log_pow]
  have hlog_hi := Real.log_le_log hS_pos (stirlingSecond_le_saddle (k := k) (j := j) hx_pos)
  have hlog_lo : Real.log c - Real.log k / 2 + Real.log Q ≤
      Real.log (Nat.stirlingSecond k j : ℝ) := by
    have h := Real.log_le_log (mul_pos (div_pos hc_pos (Real.sqrt_pos.mpr hk_pos)) hQ_pos)
      (hc_lower k hk1 j hj1 hlo hhi)
    rw [Real.log_mul (div_pos hc_pos (Real.sqrt_pos.mpr hk_pos)).ne' hQ_pos.ne',
      Real.log_div hc_pos.ne' (Real.sqrt_pos.mpr hk_pos).ne', Real.log_sqrt hk_pos.le] at h
    exact h
  have hdiff1 : |Real.log (Nat.stirlingSecond k j : ℝ) - Real.log Q| ≤
      |Real.log c| + Real.log k / 2 := by
    have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    rw [abs_le]; constructor <;> linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log c)]
  have hmain_eq : ((k : ℝ) * Real.log k - k) - ((j : ℝ) * Real.log j - j) +
      (j : ℝ) * Real.log (Real.exp x - 1) - (k : ℝ) * Real.log x =
      (1 - τ) * k * Real.log k +
        (-τ * Real.log τ - (1 - τ) + τ * Real.log (Real.exp x - 1) - Real.log x) * k := by
    have hj_eq : (j : ℝ) = τ * k := by simp only [τ]; field_simp
    have hlogj : Real.log (j : ℝ) = Real.log τ + Real.log k := by
      rw [hj_eq, Real.log_mul hτ0.ne' hk_pos.ne']
    rw [hlogj, hj_eq]; ring
  have hdiff2 : |Real.log Q - ((1 - τ) * k * Real.log k +
      (-τ * Real.log τ - (1 - τ) + τ * Real.log (Real.exp x - 1) - Real.log x) * k)| ≤
      2 * Real.log k + 2 := by
    rw [hlogQ, ← hmain_eq, show (Real.log (k.factorial : ℝ) - Real.log (j.factorial : ℝ) +
        (j : ℝ) * Real.log (Real.exp x - 1) - (k : ℝ) * Real.log x) -
        (((k : ℝ) * Real.log k - k) - ((j : ℝ) * Real.log j - j) +
        (j : ℝ) * Real.log (Real.exp x - 1) - (k : ℝ) * Real.log x) =
        (Real.log (k.factorial : ℝ) - ((k : ℝ) * Real.log k - k)) -
        (Real.log (j.factorial : ℝ) - ((j : ℝ) * Real.log j - j)) by ring]
    have hlogj_le := Real.log_le_log hj_pos (by exact_mod_cast hjk : (j : ℝ) ≤ k)
    calc _ ≤ |Real.log (k.factorial : ℝ) - ((k : ℝ) * Real.log k - k)| +
          |Real.log (j.factorial : ℝ) - ((j : ℝ) * Real.log j - j)| := abs_sub _ _
      _ ≤ (Real.log k + 1) + (Real.log j + 1) :=
          add_le_add (abs_log_factorial_sub_le hk1) (abs_log_factorial_sub_le hj1)
      _ ≤ 2 * Real.log k + 2 := by linarith
  have htri := abs_sub_le (Real.log (Nat.stirlingSecond k j : ℝ)) (Real.log Q)
    ((1 - τ) * k * Real.log k +
      (-τ * Real.log τ - (1 - τ) + τ * Real.log (Real.exp x - 1) - Real.log x) * k)
  have hlog_sq := log_le_two_mul_sqrt hk_pos
  have h1_sq : (1 : ℝ) ≤ Real.sqrt k := by
    rw [Real.le_sqrt (by norm_num) hk_pos.le]; exact_mod_cast hk1
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  nlinarith

private lemma abs_mul_log_sub_le {a b u v : ℝ} (ha : 0 < a) (hu : u ∈ Set.Icc a b)
    (hv : v ∈ Set.Icc a b) :
    |u * Real.log u - v * Real.log v| ≤ (max |Real.log a + 1| |Real.log b + 1|) * |u - v| := by
  rcases eq_or_ne u v with rfl | hne
  · simp
  · have hdiff : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t :=
      fun t ht ↦ by
        have htpos : 0 < t := lt_of_lt_of_le ha ht.1
        convert (hasDerivAt_id' t).mul (Real.hasDerivAt_log htpos.ne') using 1
        field_simp
    have hstep : ∀ x y : ℝ, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x < y →
        |y * Real.log y - x * Real.log x| ≤
          (max |Real.log a + 1| |Real.log b + 1|) * (y - x) := fun x y hx hy hxy ↦ by
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ s * Real.log s)
        (fun s ↦ Real.log s + 1) hxy
        (fun s hs ↦ (hdiff s ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩).continuousAt.continuousWithinAt)
        (fun s hs ↦ hdiff s ⟨hx.1.trans hs.1.le, hs.2.le.trans hy.2⟩)
      have hca : a ≤ c := hx.1.trans hc.1.le
      have hcb : c ≤ b := hc.2.le.trans hy.2
      have hbound : |Real.log c + 1| ≤ max |Real.log a + 1| |Real.log b + 1| := by
        rw [abs_le]
        have hlo := Real.log_le_log ha hca
        have hhi := Real.log_le_log (lt_of_lt_of_le ha hca) hcb
        constructor
        · linarith [neg_abs_le (Real.log a + 1), le_max_left |Real.log a + 1| |Real.log b + 1|]
        · linarith [le_abs_self (Real.log b + 1), le_max_right |Real.log a + 1| |Real.log b + 1|]
      have heq : y * Real.log y - x * Real.log x = (Real.log c + 1) * (y - x) := by
        have := sub_ne_zero.mpr hxy.ne'; field_simp at hslope; linarith
      rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
      exact mul_le_mul_of_nonneg_right hbound (sub_pos.mpr hxy).le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_sub_comm (u * Real.log u), abs_sub_comm u, abs_of_pos (sub_pos.mpr hlt)]
      exact hstep u v hu hv hlt
    · rw [abs_of_pos (sub_pos.mpr hgt)]
      exact hstep v u hv hu hgt

/-- Uniform log-asymptotic for falling factorials `(n_k)_j` (`moments.tex:195-199`). -/
theorem descFactorial_log_asymptotic {β : ℝ} (hβ : 0 < β) {n : ℕ → ℕ}
    (hn : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β))
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ j : ℕ, δ * k ≤ j → (j : ℝ) ≤ (1 - δ) * min 1 β * k →
      |Real.log ((n k).descFactorial j : ℝ) -
        (((j : ℝ) / k) * k * Real.log k +
          (β * Real.log β - (β - (j : ℝ) / k) * Real.log (β - (j : ℝ) / k) -
            (j : ℝ) / k) * k)| ≤ ε * k := by
  set a : ℝ := δ * β / 2; set b : ℝ := 2 * β
  have ha_pos : 0 < a := by positivity
  set L : ℝ := max |Real.log a + 1| |Real.log b + 1|
  have hL_nn : 0 ≤ L := le_trans (abs_nonneg _) (le_max_left _ _)
  set η : ℝ := min (min (δ * β / 2) β) (ε / (4 * L + 1))
  have hclose : ∀ᶠ k : ℕ in Filter.atTop, |(n k : ℝ) / k - β| < η := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hn) η (by positivity)
    rw [Filter.eventually_atTop]
    exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
  have ha_big : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) ≤ a * k := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (1 / a) + 1, fun k hk ↦ ?_⟩
    have h1 : 1 / a ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / a) ≤ k))
    have := mul_le_mul_of_nonneg_left h1 ha_pos.le
    have : a * (1 / a) = 1 := by field_simp
    linarith
  set C0 : ℝ := 2 * (|Real.log (2 * β)| + 1)
  have hlog_big := eventually_const_mul_sqrt_le (C := 4 + C0) (half_pos hε)
  filter_upwards [hclose, ha_big, hlog_big] with k hck hak1 ⟨hk1, hC0k⟩
  intro j _ hhi
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set βk : ℝ := (n k : ℝ) / k; set τ : ℝ := (j : ℝ) / k
  have hη1 : |βk - β| < δ * β / 2 :=
    lt_of_lt_of_le hck ((min_le_left _ _).trans (min_le_left _ _))
  have hη2 : |βk - β| < β := lt_of_lt_of_le hck ((min_le_left _ _).trans (min_le_right _ _))
  have hη3 : |βk - β| < ε / (4 * L + 1) := lt_of_lt_of_le hck (min_le_right _ _)
  have hτ_hi_β : τ ≤ (1 - δ) * β := (div_le_iff₀ hk_pos).mpr
    (hhi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right 1 β) (by linarith)) hk_pos.le))
  have hτ_nn : 0 ≤ τ := div_nonneg (Nat.cast_nonneg j) hk_pos.le
  have hβ_sub_ge : a ≤ β - τ := by
    have : δ * β ≤ β - τ := by linarith
    have : 0 < δ * β := by positivity
    dsimp [a]; linarith
  have hβk_sub_ge : a ≤ βk - τ := by
    have := (abs_lt.mp hη1).1; dsimp [a]; linarith
  have hβk_le : βk ≤ b := by have := (abs_lt.mp hη2).2; dsimp [b]; linarith
  have hβk_mem : βk ∈ Set.Icc a b := ⟨by linarith, hβk_le⟩
  have hβ_mem : β ∈ Set.Icc a b := ⟨by dsimp [a]; nlinarith, by dsimp [b]; linarith⟩
  have hβk_sub_mem : βk - τ ∈ Set.Icc a b := ⟨hβk_sub_ge, by linarith⟩
  have hβ_sub_mem : β - τ ∈ Set.Icc a b := ⟨hβ_sub_ge, by dsimp [b]; linarith⟩
  have hnj_real : a * k ≤ (n k : ℝ) - j := by
    rw [show (n k : ℝ) - j = (βk - τ) * k by simp only [βk, τ]; field_simp]
    exact mul_le_mul_of_nonneg_right hβk_sub_ge hk_pos.le
  have hjn : j ≤ n k := by exact_mod_cast (by linarith : (j : ℝ) ≤ n k)
  have hnj1 : 1 ≤ n k - j := by
    have : (1 : ℝ) ≤ ((n k - j : ℕ) : ℝ) := by rw [Nat.cast_sub hjn]; linarith
    exact_mod_cast this
  have hnk1 : 1 ≤ n k := by omega
  have hlog_desc : Real.log ((n k).descFactorial j : ℝ) =
      Real.log ((n k).factorial : ℝ) - Real.log (((n k - j).factorial : ℝ)) := by
    have hdesc_eq : ((n k).descFactorial j : ℝ) =
        ((n k).factorial : ℝ) / (((n k - j).factorial : ℝ)) := by
      rw [eq_div_iff (by exact_mod_cast (Nat.factorial_pos _).ne')]
      have h := Nat.factorial_mul_descFactorial hjn
      exact_mod_cast (mul_comm ((n k).descFactorial j) ((n k - j).factorial) ▸ h)
    rw [hdesc_eq, Real.log_div (by exact_mod_cast (Nat.factorial_pos _).ne')
      (by exact_mod_cast (Nat.factorial_pos _).ne')]
  have hnk_le_2βk : (n k : ℝ) ≤ 2 * β * k := by
    rw [show (n k : ℝ) = βk * k by simp only [βk]; field_simp]
    exact mul_le_mul_of_nonneg_right hβk_le hk_pos.le
  have hlog_eps : 2 * (Real.log (2 * β * k) + 1) ≤ (ε / 2) * k := by
    rw [Real.log_mul (by positivity) hk_pos.ne']
    have hlogk := log_le_two_mul_sqrt hk_pos
    have h1_sq : (1 : ℝ) ≤ Real.sqrt k := by
      rw [Real.le_sqrt (by norm_num) hk_pos.le]; exact_mod_cast hk1
    have := le_abs_self (Real.log (2 * β))
    have : 0 ≤ C0 := by dsimp [C0]; positivity
    nlinarith
  have hstirling_main :
      ((n k : ℝ) * Real.log (n k : ℝ) - n k) -
        (((n k - j : ℕ) : ℝ) * Real.log ((n k - j : ℕ) : ℝ) - ((n k - j : ℕ) : ℝ)) =
      τ * k * Real.log k + (βk * Real.log βk - (βk - τ) * Real.log (βk - τ) - τ) * k := by
    have hnk_eq : (n k : ℝ) = βk * k := by simp only [βk]; field_simp
    have hnj_eq : ((n k - j : ℕ) : ℝ) = (βk - τ) * k := by
      rw [Nat.cast_sub hjn]; simp only [βk, τ]; field_simp
    rw [hnk_eq, hnj_eq, Real.log_mul (lt_of_lt_of_le ha_pos hβk_mem.1).ne' hk_pos.ne',
      Real.log_mul (lt_of_lt_of_le ha_pos hβk_sub_mem.1).ne' hk_pos.ne']
    ring
  have hpart1 : |Real.log ((n k).descFactorial j : ℝ) -
      (τ * k * Real.log k + (βk * Real.log βk - (βk - τ) * Real.log (βk - τ) - τ) * k)| ≤
      (ε / 2) * k := by
    rw [hlog_desc, ← hstirling_main,
      show (Real.log ((n k).factorial : ℝ) - Real.log (((n k - j).factorial : ℝ))) -
        (((n k : ℝ) * Real.log (n k : ℝ) - n k) -
          (((n k - j : ℕ) : ℝ) * Real.log ((n k - j : ℕ) : ℝ) - ((n k - j : ℕ) : ℝ))) =
        (Real.log ((n k).factorial : ℝ) - ((n k : ℝ) * Real.log (n k : ℝ) - n k)) -
        (Real.log (((n k - j).factorial : ℝ)) -
          (((n k - j : ℕ) : ℝ) * Real.log ((n k - j : ℕ) : ℝ) - ((n k - j : ℕ) : ℝ))) by ring]
    have hlog_nk := Real.log_le_log (by exact_mod_cast (by omega : 0 < n k)) hnk_le_2βk
    have hlog_nj := Real.log_le_log
      (by exact_mod_cast (by omega : 0 < n k - j) : (0 : ℝ) < ((n k - j : ℕ) : ℝ))
      (le_trans (by exact_mod_cast Nat.sub_le (n k) j : ((n k - j : ℕ) : ℝ) ≤ n k) hnk_le_2βk)
    calc _ ≤ |Real.log ((n k).factorial : ℝ) - ((n k : ℝ) * Real.log (n k : ℝ) - n k)| +
          |Real.log (((n k - j).factorial : ℝ)) -
            (((n k - j : ℕ) : ℝ) * Real.log ((n k - j : ℕ) : ℝ) - ((n k - j : ℕ) : ℝ))| :=
          abs_sub _ _
      _ ≤ (Real.log (n k : ℝ) + 1) + (Real.log ((n k - j : ℕ) : ℝ) + 1) :=
          add_le_add (abs_log_factorial_sub_le hnk1) (abs_log_factorial_sub_le hnj1)
      _ ≤ (ε / 2) * k := by linarith
  have hpart2 : |(τ * k * Real.log k + (βk * Real.log βk - (βk - τ) * Real.log (βk - τ) - τ) * k) -
      (τ * k * Real.log k + (β * Real.log β - (β - τ) * Real.log (β - τ) - τ) * k)| ≤
      (ε / 2) * k := by
    rw [show (τ * k * Real.log k + (βk * Real.log βk - (βk - τ) * Real.log (βk - τ) - τ) * k) -
        (τ * k * Real.log k + (β * Real.log β - (β - τ) * Real.log (β - τ) - τ) * k) =
        ((βk * Real.log βk - β * Real.log β) -
          ((βk - τ) * Real.log (βk - τ) - (β - τ) * Real.log (β - τ))) * k by ring,
      abs_mul, abs_of_pos hk_pos]
    have hlip1 := abs_mul_log_sub_le ha_pos hβk_mem hβ_mem
    have hlip2 := abs_mul_log_sub_le ha_pos hβk_sub_mem hβ_sub_mem
    rw [show (βk - τ) - (β - τ) = βk - β by ring] at hlip2
    have h3 : 2 * L * (ε / (4 * L + 1)) ≤ ε / 2 := by
      rw [show 2 * L * (ε / (4 * L + 1)) = (2 * L * ε) / (4 * L + 1) by ring,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hcoef : |(βk * Real.log βk - β * Real.log β) -
        ((βk - τ) * Real.log (βk - τ) - (β - τ) * Real.log (β - τ))| ≤ ε / 2 :=
      calc _ ≤ |βk * Real.log βk - β * Real.log β| +
            |(βk - τ) * Real.log (βk - τ) - (β - τ) * Real.log (β - τ)| := abs_sub _ _
        _ ≤ L * |βk - β| + L * |βk - β| := add_le_add hlip1 hlip2
        _ = 2 * L * |βk - β| := by ring
        _ ≤ 2 * L * (ε / (4 * L + 1)) := mul_le_mul_of_nonneg_left hη3.le (by positivity)
        _ ≤ ε / 2 := h3
    exact mul_le_mul_of_nonneg_right hcoef hk_pos.le
  calc _ ≤ _ + _ := abs_sub_le _ _ _
    _ ≤ (ε / 2) * k + (ε / 2) * k := add_le_add hpart1 hpart2
    _ = ε * k := by ring

/-- Uniform log-asymptotic for the Stirling weight `S(k, j) (n_k)_j p^j` (`moments.tex:202-206`). -/
theorem stirlingWeight_log_asymptotic {β p : ℝ} (hβ : 0 < β) (hp : 0 < p) {n : ℕ → ℕ}
    (hn : Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) / k) Filter.atTop (nhds β))
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ j : ℕ, δ * k ≤ j → (j : ℝ) ≤ (1 - δ) * min 1 β * k →
      |Real.log (stirlingWeight k (n k) p j) -
        ((k : ℝ) * Real.log k + psiLog β p ((j : ℝ) / k) * k)| ≤ ε * k := by
  have hS := stirlingSecond_log_asymptotic hδ0 hδ1 (half_pos hε)
  have hD := descFactorial_log_asymptotic hβ hn hδ0 hδ1 (half_pos hε)
  have hclose : ∀ᶠ k : ℕ in Filter.atTop, |(n k : ℝ) / k - β| < δ * β / 2 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hn) (δ * β / 2) (by positivity)
    rw [Filter.eventually_atTop]
    exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq] using hN k hk⟩
  have hk_large : ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ k ∧ (1 : ℝ) ≤ δ * k := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (1 / δ) + 1, fun k hk ↦ ⟨by omega, ?_⟩⟩
    have h1 : 1 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / δ) ≤ k))
    have := mul_le_mul_of_nonneg_left h1 hδ0.le
    have : δ * (1 / δ) = 1 := by field_simp
    linarith
  filter_upwards [hS, hD, hclose, hk_large] with k hSk hDk hck ⟨hk1, hδk1⟩
  intro j hlo hhi
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hhi1 : (j : ℝ) ≤ (1 - δ) * k := hhi.trans (by
    have := mul_le_mul_of_nonneg_left (min_le_left 1 β) (by linarith : 0 ≤ 1 - δ); nlinarith)
  have hhiβ : (j : ℝ) ≤ (1 - δ) * β * k := hhi.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (min_le_right 1 β) (by linarith)) hk_pos.le)
  have hj1 : 1 ≤ j := by exact_mod_cast (by linarith : (1 : ℝ) ≤ j)
  have hjk : j ≤ k := by exact_mod_cast (by nlinarith : (j : ℝ) ≤ k)
  have hjn : j ≤ n k := by
    have hβk : β - δ * β / 2 < (n k : ℝ) / k := by linarith [(abs_lt.mp hck).1]
    have hnk := (lt_div_iff₀ hk_pos).mp hβk
    exact_mod_cast (by nlinarith : (j : ℝ) ≤ n k)
  have hS_pos : (0 : ℝ) < Nat.stirlingSecond k j := by exact_mod_cast stirlingSecond_pos hj1 hjk
  have hD_pos : (0 : ℝ) < (n k).descFactorial j := by
    exact_mod_cast Nat.descFactorial_pos.mpr hjn
  have hlogW : Real.log (stirlingWeight k (n k) p j) =
      Real.log (Nat.stirlingSecond k j : ℝ) + Real.log ((n k).descFactorial j : ℝ) +
        (j : ℝ) * Real.log p := by
    rw [stirlingWeight_def, Real.log_mul (mul_pos hS_pos hD_pos).ne' (pow_pos hp j).ne',
      Real.log_mul hS_pos.ne' hD_pos.ne', Real.log_pow]
  set τ : ℝ := (j : ℝ) / k
  have hτ0 : 0 < τ := div_pos (by exact_mod_cast (by omega : 0 < j)) hk_pos
  have hτβ : τ < β := by nlinarith [(div_le_iff₀ hk_pos).mpr hhiβ]
  have hpsi_eq :
      ((1 - τ) * k * Real.log k +
        (-τ * Real.log τ - (1 - τ) + τ * Real.log (Real.exp (saddleChi τ) - 1) -
          Real.log (saddleChi τ)) * k) +
      (τ * k * Real.log k +
        (β * Real.log β - (β - τ) * Real.log (β - τ) - τ) * k) +
      (j : ℝ) * Real.log p = (k : ℝ) * Real.log k + psiLog β p τ * k := by
    have hj_eq : (j : ℝ) = τ * k := by simp only [τ]; field_simp
    have hlog1 : Real.log (β / τ - 1) = Real.log (β - τ) - Real.log τ := by
      rw [show β / τ - 1 = (β - τ) / τ by field_simp, Real.log_div (sub_pos.mpr hτβ).ne' hτ0.ne']
    have hlog2 : Real.log (1 - τ / β) = Real.log (β - τ) - Real.log β := by
      rw [show 1 - τ / β = (β - τ) / β by field_simp, Real.log_div (sub_pos.mpr hτβ).ne' hβ.ne']
    rw [psiLog_def, hj_eq, hlog1, hlog2]; ring
  rw [hlogW, ← hpsi_eq]
  have hrew : (Real.log (Nat.stirlingSecond k j : ℝ) + Real.log ((n k).descFactorial j : ℝ) +
      (j : ℝ) * Real.log p) -
      (((1 - τ) * k * Real.log k +
        (-τ * Real.log τ - (1 - τ) + τ * Real.log (Real.exp (saddleChi τ) - 1) -
          Real.log (saddleChi τ)) * k) +
      (τ * k * Real.log k + (β * Real.log β - (β - τ) * Real.log (β - τ) - τ) * k) +
      (j : ℝ) * Real.log p) =
      (Real.log (Nat.stirlingSecond k j : ℝ) -
        ((1 - τ) * k * Real.log k +
          (-τ * Real.log τ - (1 - τ) + τ * Real.log (Real.exp (saddleChi τ) - 1) -
            Real.log (saddleChi τ)) * k)) +
      (Real.log ((n k).descFactorial j : ℝ) -
        (τ * k * Real.log k + (β * Real.log β - (β - τ) * Real.log (β - τ) - τ) * k)) := by ring
  rw [hrew]
  calc _ ≤ _ + _ := abs_add_le _ _
    _ ≤ (ε / 2) * k + (ε / 2) * k := add_le_add (hSk j hlo hhi1) (hDk j hlo hhi)
    _ = ε * k := by ring

end

end Papers.arxiv_2504_05766
