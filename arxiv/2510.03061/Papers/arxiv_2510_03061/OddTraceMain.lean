module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral
public import Papers.arxiv_2510_03061.OddWalks
public import Papers.arxiv_2510_03061.OddTraceEnc
public import Papers.arxiv_2510_03061.OddTrace

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.Pow

/-!
# Theorem 1.4: Sharp Spectral Norm Bound for Odd-`r` Kikuchi Matrices

This module deduces `thm_main_odd_exp_tail` (`Remark`, `main.tex:375-377`) and
`thm_main_odd` (`Theorem 1.4`, `main.tex:370-373`) from `odd_sharp_trace_moment_bound`.
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff

section SharpOddTraceBound

/-- **Exponential-tail strengthening of Theorem 1.4** (`Remark`, `main.tex:375-377`):
for any odd `r ≥ 3`, with `δ = 1 / 6` and `C_r = 2 · (2^r + 4 · 2^{(r-1)/2} + r + 4)`,
for sufficiently large `n` and all `1 ≤ ℓ ≤ n^{1/6}`,
`P[‖M_ℓ(G)‖_{sp} > C_r · (√(n · ℓ))^r] ≤ exp(-n^{1/16})`. -/
theorem thm_main_odd_exp_tail {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, 1 ≤ ℓ → (ℓ : ℝ) ≤ (n : ℝ) ^ (1 / 6 : ℝ) →
      (gaussianTensorMeasure n r).real
        {G | 2 * ((2 ^ r + 4 * 2 ^ (r / 2) + r + 4 : ℕ) : ℝ) *
            (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r <
          matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} ≤
        Real.exp (-((n : ℝ) ^ (1 / 16 : ℝ))) := by
  have hlog_bound : ∀ m : ℕ, (m : ℝ) ≤ 48 * (2 : ℝ) ^ ((m : ℝ) / 24) := by
    intro m
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have h1 := Real.add_one_le_exp ((m : ℝ) / 24 * Real.log 2)
    have h2 : Real.exp ((m : ℝ) / 24 * Real.log 2) = (2 : ℝ) ^ ((m : ℝ) / 24) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h2] at h1
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  let M : ℝ := 16 * (r : ℝ) ^ 2 * (52 : ℝ) ^ 2
  let N₀ : ℕ := max 16 (Nat.ceil (M ^ 12) + 1)
  refine ⟨N₀, fun n hn ℓ hℓ1 hℓ_le ↦ ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let q : ℕ := ℓ * (Nat.log 2 n + 1) + Nat.ceil ((n : ℝ) ^ (1 / 16 : ℝ)) + 1
  have hq1 : 1 ≤ q := by omega
  have hlog_n : (Nat.log 2 n : ℝ) ≤ 48 * (n : ℝ) ^ (1 / 24 : ℝ) := by
    have hpow : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h1 : (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / 24) ≤ (n : ℝ) ^ (1 / 24 : ℝ) := by
      have hpow' : (2 : ℝ) ^ (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
        simpa [Real.rpow_natCast] using hpow
      calc (2 : ℝ) ^ ((Nat.log 2 n : ℝ) / 24)
          = ((2 : ℝ) ^ (Nat.log 2 n : ℝ)) ^ (1 / 24 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
        _ ≤ (n : ℝ) ^ (1 / 24 : ℝ) := Real.rpow_le_rpow (by positivity) hpow' (by norm_num)
    linarith [hlog_bound (Nat.log 2 n)]
  have hn_12_geM : M ≤ (n : ℝ) ^ (1 / 12 : ℝ) := by
    have hM_nn : 0 ≤ M := by positivity
    have hN : M ^ 12 ≤ (n : ℝ) := by
      have h1 : M ^ 12 ≤ (Nat.ceil (M ^ 12) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (M ^ 12) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
      linarith
    calc M = (M ^ 12) ^ (1 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn]; norm_num
      _ ≤ (n : ℝ) ^ (1 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hN (by norm_num)
  have hqr : 16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
    have hceil : (Nat.ceil ((n : ℝ) ^ (1 / 16 : ℝ)) : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h124_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 24 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have h524_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (5 / 24 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have h116_le : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (5 / 24 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
    have hq_le : (q : ℝ) ≤ 52 * (n : ℝ) ^ (5 / 24 : ℝ) := by
      have h1 : (q : ℝ) = (ℓ : ℝ) * ((Nat.log 2 n : ℝ) + 1) +
          (Nat.ceil ((n : ℝ) ^ (1 / 16 : ℝ)) : ℝ) + 1 := by
        dsimp only [q]; push_cast; ring
      have h2 : (Nat.log 2 n : ℝ) + 1 ≤ 49 * (n : ℝ) ^ (1 / 24 : ℝ) := by linarith
      have h3 : (ℓ : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤
          (n : ℝ) ^ (1 / 6 : ℝ) * (49 * (n : ℝ) ^ (1 / 24 : ℝ)) :=
        mul_le_mul hℓ_le h2 (by positivity) (by positivity)
      have h4 : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 24 : ℝ) = (n : ℝ) ^ (5 / 24 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      linarith
    have hq2 : (q : ℝ) ^ 2 ≤ (52 : ℝ) ^ 2 * (n : ℝ) ^ (5 / 12 : ℝ) := by
      have h1 := pow_le_pow_left₀ (by positivity) hq_le 2
      have h2 : ((n : ℝ) ^ (5 / 24 : ℝ)) ^ 2 = (n : ℝ) ^ (5 / 12 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      rw [mul_pow, h2] at h1
      exact h1
    have h512 : (n : ℝ) ^ (5 / 12 : ℝ) * (n : ℝ) ^ (1 / 12 : ℝ) = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
    calc 16 * (r : ℝ) ^ 2 * (q : ℝ) ^ 2
        ≤ 16 * (r : ℝ) ^ 2 * ((52 : ℝ) ^ 2 * (n : ℝ) ^ (5 / 12 : ℝ)) := by gcongr
      _ = M * (n : ℝ) ^ (5 / 12 : ℝ) := by dsimp only [M]; ring
      _ ≤ (n : ℝ) ^ (1 / 12 : ℝ) * (n : ℝ) ^ (5 / 12 : ℝ) :=
          mul_le_mul_of_nonneg_right hn_12_geM (by positivity)
      _ = Real.sqrt (n : ℝ) := by rw [mul_comm, h512]
  let B₀ := ((2 ^ r + 4 * 2 ^ (r / 2) + r + 4 : ℕ) : ℝ) *
    (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r
  have hB₀_pos : 0 < B₀ := by positivity
  have hint : Integrable (fun G : SymTensor n r ↦ (kikuchiMatrixOdd n r ℓ G ^ (2 * q)).trace)
      (gaussianTensorMeasure n r) := by
    have h2q : 2 * q ≠ 0 := by omega
    simp_rw [Matrix.trace_pow_eq_sum_prod _ h2q]
    refine MeasureTheory.integrable_finsetSum _ fun w _ ↦ ?_
    by_cases hw : ∀ t, Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2
    · have hstep : ∀ G : SymTensor n r,
          (∏ t : Fin (2 * q), kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t))) =
          ∑ c : ∀ t : Fin (2 * q),
              {cfg // cfg ∈ kikuchiOddStepSet (r := r) (w t) (w (finRotate (2 * q) t))},
            ∏ p : Fin (2 * q) × Bool,
              G (if p.2 then
                  ⟨kikuchiOddEdge₂ (w p.1) (w (finRotate (2 * q) p.1)) (c p.1).1,
                    card_kikuchiOddEdge₂ (hw p.1).1 (hw p.1).2 (c p.1).2⟩
                else
                  ⟨kikuchiOddEdge₁ (c p.1).1,
                    card_kikuchiOddEdge₁ (hw p.1).1 (hw p.1).2 (c p.1).2⟩) := by
        intro G
        have h1 : ∀ t : Fin (2 * q),
            kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t)) =
              ∑ cfg : {cfg // cfg ∈ kikuchiOddStepSet (r := r) (w t) (w (finRotate (2 * q) t))},
                G ⟨kikuchiOddEdge₁ cfg.1, card_kikuchiOddEdge₁ (hw t).1 (hw t).2 cfg.2⟩ *
                  G ⟨kikuchiOddEdge₂ (w t) (w (finRotate (2 * q) t)) cfg.1,
                    card_kikuchiOddEdge₂ (hw t).1 (hw t).2 cfg.2⟩ := fun t ↦ by
          change (if h : Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2 then _
            else 0) = _
          rw [dite_eq_left (hw t)]
          exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
        simp_rw [h1, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun t _ ↦ by
          rw [Fintype.prod_bool, mul_comm]
          simp
      simp_rw [hstep]
      refine MeasureTheory.integrable_finsetSum _ fun c _ ↦ ?_
      rw [gaussianTensorMeasure_eq_pi]
      exact integrable_prod_pi (fun _ m _ ↦ integrable_pow_gaussianReal_std m) _
    · have hfun : (fun G : SymTensor n r ↦
          ∏ t : Fin (2 * q), kikuchiMatrixOdd n r ℓ G (w t) (w (finRotate (2 * q) t))) = 0 := by
        ext G; push Not at hw; rcases hw with ⟨t, ht⟩
        have hnot : ¬ (Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2) :=
          fun hc ↦ ht hc.1 hc.2
        exact Finset.prod_eq_zero (Finset.mem_univ t) (by
          change (if h : Odd r ∧ ((w t).1 ∆ (w (finRotate (2 * q) t)).1).card = 2 * r - 2 then _
            else 0) = 0
          rw [dite_eq_right hnot])
      rw [hfun]; exact integrable_zero _ _ _
  have htrace := odd_sharp_trace_moment_bound hr hr3 hℓ1 hn1 hq1 hqr
    (μ := fun _ ↦ ProbabilityTheory.gaussianReal 0 1)
    (fun _ k ↦ gaussian_moment_odd_eq_zero k)
    (fun _ ↦ gaussian_moment_two.le)
    (fun _ t ht ↦ by
      rcases ht with ⟨k, rfl⟩
      rw [← two_mul]
      refine ⟨by rw [gaussian_moment_eq_doubleFactorial]; positivity, ?_⟩
      exact (le_abs_self _).trans (abs_gaussian_moment_le (2 * k)))
    (fun _ m _ ↦ integrable_pow_gaussianReal_std m)
  have hmarkov := measureReal_spectralNorm_ge_le_of_trace_bound
    (kikuchiMatrixOdd_isHermitian n r ℓ) hq1 hint (show 0 < 2 * B₀ by positivity)
  have hfinal : (gaussianTensorMeasure n r).real
      {G | 2 * B₀ < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} ≤
      (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) := by
    calc (gaussianTensorMeasure n r).real
          {G | 2 * B₀ < matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)}
        ≤ (gaussianTensorMeasure n r).real
            {G | 2 * B₀ ≤ matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} :=
          measureReal_mono fun _ (h : 2 * B₀ < _) ↦ le_of_lt h
      _ ≤ (∫ G, (kikuchiMatrixOdd n r ℓ G ^ (2 * q)).trace ∂(gaussianTensorMeasure n r)) /
            (2 * B₀) ^ (2 * q) := hmarkov
      _ ≤ ((n.choose ℓ : ℝ) * B₀ ^ (2 * q)) / (2 * B₀) ^ (2 * q) := by
          rw [gaussianTensorMeasure_eq_pi]; gcongr
      _ = (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) := by
          rw [show (2 * B₀) ^ (2 * q) = (2 : ℝ) ^ (2 * q) * B₀ ^ (2 * q) from mul_pow _ _ _,
            mul_div_mul_right _ _ (by positivity)]
  have htail : (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q) ≤ Real.exp (-((n : ℝ) ^ (1 / 16 : ℝ))) := by
    have hch : (n.choose ℓ : ℝ) ≤ (n : ℝ) ^ ℓ := by exact_mod_cast Nat.choose_le_pow n ℓ
    have hpow2 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
    have hpow_ℓ : (n : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := by
      rw [mul_comm ℓ, pow_mul]; exact pow_le_pow_left₀ hn_pos.le hpow2 ℓ
    let K := Nat.ceil ((n : ℝ) ^ (1 / 16 : ℝ))
    have hden : (2 : ℝ) ^ (2 * q) =
        (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) *
          (4 : ℝ) ^ (K + 1) := by
      have h4 : (4 : ℝ) ^ (K + 1) = (2 : ℝ) ^ (2 * (K + 1)) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      rw [h4, ← pow_add, ← pow_add]
      congr 1; dsimp only [q, K]; omega
    have hexp_le : Real.exp ((n : ℝ) ^ (1 / 16 : ℝ)) ≤ (4 : ℝ) ^ K := by
      have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
        have h2 := Real.log_two_gt_d9
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        linarith
      have hKge : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (K : ℝ) := Nat.le_ceil _
      calc Real.exp ((n : ℝ) ^ (1 / 16 : ℝ))
          ≤ Real.exp ((K : ℝ) * Real.log 4) := Real.exp_le_exp.mpr (by nlinarith)
        _ = (4 : ℝ) ^ K := by
            rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast]
    calc (n.choose ℓ : ℝ) / (2 : ℝ) ^ (2 * q)
        ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) / (2 : ℝ) ^ (2 * q) := by
          gcongr; exact hch.trans hpow_ℓ
      _ = 1 / ((2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (K + 1)) := by
          rw [hden]
          have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := by positivity
          field_simp [hpos1.ne']
      _ ≤ 1 / (4 : ℝ) ^ K := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) := one_le_pow₀ (by norm_num)
          have h2 : (4 : ℝ) ^ K ≤ (4 : ℝ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : (4 : ℝ) ^ K ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (K + 1) :=
            calc (4 : ℝ) ^ K = 1 * (4 : ℝ) ^ K := (one_mul _).symm
              _ ≤ (2 : ℝ) ^ (ℓ * (Nat.log 2 n + 1)) * (4 : ℝ) ^ (K + 1) :=
                  mul_le_mul h1 h2 (by positivity) (by positivity)
          exact one_div_le_one_div_of_le (by positivity) h3
      _ ≤ 1 / Real.exp ((n : ℝ) ^ (1 / 16 : ℝ)) :=
          one_div_le_one_div_of_le (Real.exp_pos _) hexp_le
      _ = Real.exp (-((n : ℝ) ^ (1 / 16 : ℝ))) := by rw [Real.exp_neg, one_div]
  have hEq : 2 * ((2 ^ r + 4 * 2 ^ (r / 2) + r + 4 : ℕ) : ℝ) *
      (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r = 2 * B₀ := by
    dsimp only [B₀]; ring
  rw [hEq]
  exact hfinal.trans htail

/-- **Theorem 1.4 (`thm:main-thm-odd`, `main.tex:370-373`) — Improved Spectral Norm Bound for
Kikuchi Matrix for Odd-`r`**: for any odd `r ≥ 3`, there exist `δ > 0` (specifically
`δ = 1 / 6`) and `C_r > 0` (specifically `C_r = 2 · (2^r + 4 · 2^{(r-1)/2} + r + 4)`) such that
for every `ℓ ≤ n^δ`, with probability at least `1 - o_n(1)` (with exponential tail bound
`≤ exp(-n^{1/16})` for `ℓ ≥ 1`), the level-`ℓ` odd-`r` Kikuchi matrix `M_ℓ(G)` of an i.i.d.
standard Gaussian order-`r` symmetric tensor satisfies `‖M_ℓ(G)‖_{sp} ≤ C_r · (√(n · ℓ))^r`. -/
theorem thm_main_odd {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) :
    ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
      ∀ (ε : ℝ), 0 < ε →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (n : ℝ) ^ δ →
          (gaussianTensorMeasure n r).real
            {G | C * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ r <
              matrixSpectralNorm (kikuchiMatrixOdd n r ℓ G)} ≤ ε := by
  refine ⟨1 / 6, 2 * ((2 ^ r + 4 * 2 ^ (r / 2) + r + 4 : ℕ) : ℝ), by norm_num, by positivity, ?_⟩
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := thm_main_odd_exp_tail hr hr3
  obtain ⟨N₂, hN₂⟩ : ∃ N₂ : ℕ, 1 ≤ N₂ ∧ Real.exp (-((N₂ : ℝ) ^ (1 / 16 : ℝ))) ≤ ε := by
    let T := max (0 : ℝ) (Real.log (1 / ε))
    let N₂ := max 1 (Nat.ceil (T ^ 16) + 1)
    refine ⟨N₂, le_max_left _ _, ?_⟩
    have hT_nn : 0 ≤ T := le_max_left _ _
    have hT16 : T ^ 16 ≤ (N₂ : ℝ) := by
      have h1 : T ^ 16 ≤ (Nat.ceil (T ^ 16) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (T ^ 16) : ℝ) ≤ (N₂ : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 1 _)
      linarith
    have hT_le : T ≤ (N₂ : ℝ) ^ (1 / 16 : ℝ) := by
      calc T = (T ^ 16) ^ (1 / 16 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT_nn]; norm_num
        _ ≤ (N₂ : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hT16 (by norm_num)
    have hlog_le : Real.log (1 / ε) ≤ (N₂ : ℝ) ^ (1 / 16 : ℝ) :=
      (le_max_right _ _).trans hT_le
    calc Real.exp (-((N₂ : ℝ) ^ (1 / 16 : ℝ)))
        ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hε), one_div, inv_inv]
  refine ⟨max N₁ N₂, fun n hn ℓ hℓ_le ↦ ?_⟩
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hzero : ∀ G : SymTensor n r, kikuchiMatrixOdd n r 0 G = 0 := by
      intro G; ext I J
      simp only [kikuchiMatrixOdd_apply, Matrix.zero_apply]
      have hsd : (I.1 ∆ J.1).card = 0 := by
        have hI0 : I.1 = ∅ := Finset.card_eq_zero.mp I.2
        have hJ0 : J.1 = ∅ := Finset.card_eq_zero.mp J.2
        simp [hI0, hJ0]
      rw [dite_eq_right (by omega)]
    have hempty : {G : SymTensor n r |
        2 * ((2 ^ r + 4 * 2 ^ (r / 2) + r + 4 : ℕ) : ℝ) *
          (Real.sqrt ((n : ℝ) * (0 : ℕ))) ^ r <
          matrixSpectralNorm (kikuchiMatrixOdd n r 0 G)} = ∅ := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hzero G,
        matrixSpectralNorm_zero]
      positivity
    rw [hempty, measureReal_empty]
    exact hε.le
  · have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero hℓ0
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn) ℓ hℓ1 hℓ_le
    have h2 : Real.exp (-((n : ℝ) ^ (1 / 16 : ℝ))) ≤ Real.exp (-((N₂ : ℝ) ^ (1 / 16 : ℝ))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      exact Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast le_trans (le_max_right _ _) hn) (by norm_num)
    exact h1.trans (h2.trans hN₂.2)

end SharpOddTraceBound

end Papers.arxiv_2510_03061
