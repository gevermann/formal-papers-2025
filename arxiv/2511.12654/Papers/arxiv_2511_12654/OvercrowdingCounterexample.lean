module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.OvercrowdingProbability

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Counterexample to the Hole-Factor Normalization in Theorem 1.1

This module complements `OvercrowdingProbability` by proving
`overcrowding_theorem_1_1_asymptotic_counterexample`: at $c = 2/3$ and $R = 3/5$
($R^2 = 9/25 > 1/3 = 1 - c$), replacing the ground-state outer product
`groundOuterProd N (overcrowdingCount c N) R` in Equation (3.3) and Theorem 1.1 with the
$N_c$-rescaled hole probability $\mathbb{P}_{\mathcal{G}_{N_c}}(\forall \lambda : |\lambda| > R)$
causes the quotient to diverge to $+\infty$ as $N \to \infty$ (specifically, taking arbitrarily
large values along $N = 12M$).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Filter Set
open scoped BigOperators

namespace Papers.arxiv_2511_12654

public section

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    x ^ j / (j.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (j + 1)
  have hmem : x ^ j / (j.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (j + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ x ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  exact hmem.trans hsum

private lemma regularizedUpperGamma_le_of_le_half {j : ℕ} {z : ℝ} (hj : 1 ≤ j)
    (hzj : 2 * (j : ℝ) ≤ z) :
    Real.regularizedUpperGamma ((j : ℝ) + 1) z ≤
      2 * Real.exp (-z) * (z ^ j / (j.factorial : ℝ)) := by
  have hz_pos : 0 < z := by
    have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    linarith
  rw [show (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) by push_cast; ring,
    series_rep_of_incomplete (by omega : 1 ≤ j + 1) hz_pos]
  have hratio : ∀ (d r : ℕ), r + d = j → z ^ r / (r.factorial : ℝ) ≤
      (1 / 2 : ℝ) ^ d * (z ^ j / (j.factorial : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro r hr
      subst hr
      simp
    | succ d ih =>
      intro r hr
      have hr1_le : r + 1 ≤ j := by omega
      have hstep : z ^ r / (r.factorial : ℝ) ≤
          (1 / 2 : ℝ) * (z ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hr1_real : ((r + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hr1_le
        have h2r1 : 2 * ((r : ℝ) + 1) ≤ z := by
          push_cast at hr1_real
          linarith
        have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
        have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        calc z ^ r / (r.factorial : ℝ)
            = (((r : ℝ) + 1) / z) * (z ^ r * z / (((r : ℝ) + 1) * (r.factorial : ℝ))) := by
              field_simp [hz_pos.ne', hfac, hr1_pos.ne']
          _ ≤ (1 / 2 : ℝ) * (z ^ r * z / (((r : ℝ) + 1) * (r.factorial : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_div_iff₀ hz_pos (by norm_num)]
              linarith
      have ih' := ih (r + 1) (by omega)
      calc z ^ r / (r.factorial : ℝ)
          ≤ (1 / 2 : ℝ) * (z ^ (r + 1) / ((r + 1).factorial : ℝ)) := hstep
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ d * (z ^ j / (j.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left ih' (by norm_num)
        _ = (1 / 2 : ℝ) ^ (d + 1) * (z ^ j / (j.factorial : ℝ)) := by
            rw [pow_succ']; ring
  have hsum_le :
      (∑ k ∈ Finset.range (j + 1), z ^ k / (k.factorial : ℝ)) ≤
        (∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - k)) * (z ^ j / (j.factorial : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact hratio (j - k) k (by omega)
  have hgeom : (∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - k)) ≤ 2 := by
    have href : (∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - k)) =
        ∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j + 1 - 1 - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ rfl
    rw [href, Finset.sum_range_reflect (fun k ↦ (1 / 2 : ℝ) ^ k) (j + 1)]
    have hsum_eq : (∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ k) =
        2 * (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
      rw [geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (j + 1)]
      ring
    rw [hsum_eq]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ (j + 1) := by positivity
    linarith
  calc Real.exp (-z) * ∑ k ∈ Finset.range (j + 1), z ^ k / (k.factorial : ℝ)
      ≤ Real.exp (-z) * ((∑ k ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - k)) *
          (z ^ j / (j.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
    _ ≤ Real.exp (-z) * (2 * (z ^ j / (j.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom (by positivity))
          (Real.exp_pos _).le
    _ = 2 * Real.exp (-z) * (z ^ j / (j.factorial : ℝ)) := by ring

private lemma factorial_le_stirling_bound {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      9 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hG := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hn_pos
  have hfac_eq : (n.factorial : ℝ) = (n : ℝ) * Real.Gamma (n : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn_pos.ne']
  have hrpow : (n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) =
      Real.sqrt (n : ℝ) * (n : ℝ) ^ n := by
    calc (n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + ((n : ℝ) - 1 / 2)) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (n : ℝ)) := by congr 1; ring
      _ = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (n : ℝ) := Real.rpow_add hn_pos _ _
      _ = Real.sqrt (n : ℝ) * (n : ℝ) ^ n := by rw [← Real.sqrt_eq_rpow, Real.rpow_natCast]
  have hexp_n : Real.exp (-(n : ℝ)) = ((Real.exp 1)⁻¹) ^ n := by
    rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1; ring
  have hsqrt2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    calc Real.sqrt (2 * Real.pi)
        ≤ Real.sqrt (2 * 4) := Real.sqrt_le_sqrt (by linarith [Real.pi_le_four])
      _ ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hexp_12n : Real.exp (1 / (12 * (n : ℝ))) ≤ 3 := by
    have h12n : 1 / (12 * (n : ℝ)) ≤ 1 := by
      have : (1 : ℝ) ≤ 12 * (n : ℝ) := by
        linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
      exact (div_le_one (by positivity)).mpr this
    linarith [Real.exp_one_lt_d9, Real.exp_le_exp.mpr h12n]
  rw [hfac_eq]
  calc (n : ℝ) * Real.Gamma (n : ℝ)
      ≤ (n : ℝ) * (Real.sqrt (2 * Real.pi) * (n : ℝ) ^ ((n : ℝ) - 1 / 2) *
          Real.exp (-(n : ℝ)) * Real.exp (1 / (12 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left hG.le hn_pos.le
    _ = (Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (n : ℝ)))) *
          ((n : ℝ) * (n : ℝ) ^ ((n : ℝ) - 1 / 2)) * Real.exp (-(n : ℝ)) := by ring
    _ ≤ (3 * 3) * (Real.sqrt (n : ℝ) * (n : ℝ) ^ n) * ((Real.exp 1)⁻¹) ^ n := by
        rw [hrpow, hexp_n]
        have hnn2 : 0 ≤ Real.exp (1 / (12 * (n : ℝ))) := (Real.exp_pos _).le
        have hnn3 : 0 ≤ Real.sqrt (n : ℝ) * (n : ℝ) ^ n := by positivity
        have hnn4 : 0 ≤ ((Real.exp 1)⁻¹) ^ n := by positivity
        have h9 : Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (n : ℝ))) ≤ 3 * 3 :=
          mul_le_mul hsqrt2pi hexp_12n hnn2 (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h9 hnn3) hnn4
    _ = 9 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
        rw [div_eq_mul_inv, mul_pow]; ring

private lemma regularizedUpperGamma_mono_nat' {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) {z : ℝ}
    (hz : 0 < z) :
    Real.regularizedUpperGamma (a : ℝ) z ≤ Real.regularizedUpperGamma (b : ℝ) z := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := incomplete_gamma_monotone (by omega : 1 ≤ a + d) hz
    have hstep' : Real.regularizedUpperGamma ((a + d : ℕ) : ℝ) z ≤
        Real.regularizedUpperGamma ((a + (d + 1) : ℕ) : ℝ) z := by
      simpa [Nat.add_assoc] using hstep.le
    exact (ih (by omega)).trans hstep'

private lemma one_sub_mul_le_one_sub_pow' {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * q ≤ (1 - q) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    have hmul : (1 - (m : ℝ) * q) * (1 - q) ≤ (1 - q) ^ m * (1 - q) :=
      mul_le_mul_of_nonneg_right ih h1q
    have hmq : 0 ≤ (m : ℝ) * q ^ 2 := by positivity
    push_cast
    linarith

private lemma three_halves_pow_ge_72_mul {M : ℕ} (hM : 600 ≤ M) :
    (72 * (M : ℝ)) ≤ (3 / 2 : ℝ) ^ M := by
  have hpow := add_pow (1 / 2 : ℝ) (1 : ℝ) M
  have h12 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h12] at hpow
  have hterm : (1 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ (M - 2) * (Nat.choose M 2 : ℝ) ≤
      ∑ i ∈ Finset.range (M + 1),
        (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (M - i) * (Nat.choose M i : ℝ) :=
    Finset.single_le_sum
      (f := fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * (1 : ℝ) ^ (M - i) * (Nat.choose M i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
  rw [← hpow, one_pow, mul_one] at hterm
  have hch_nat : 288 * M ≤ Nat.choose M 2 := by
    have hnat : 576 * M ≤ M * (M - 1) := by
      calc 576 * M ≤ 599 * M := by omega
        _ = M * 599 := by ring
        _ ≤ M * (M - 1) := Nat.mul_le_mul_left M (by omega)
    rw [Nat.choose_two_right]
    omega
  have hch_real : (288 * (M : ℝ)) ≤ (Nat.choose M 2 : ℝ) := by exact_mod_cast hch_nat
  linarith

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    rw [pow_succ']
    linarith

private lemma asymp_counter_err_half {C_op E : ℝ} {M : ℕ} (hC_op : 0 < C_op) (hM_pos : 0 < M)
    (hM_err : Nat.ceil ((128 * C_op) ^ 4) + 1 ≤ M)
    (hE_abs : |E| ≤ C_op * ((Real.log ((12 * M : ℕ) : ℝ)) ^ 3 / ((12 * M : ℕ) : ℝ))) :
    (1 / 2 : ℝ) ≤ 1 + E := by
  let N : ℕ := 12 * M
  have hN_pos_nat : 0 < N := by dsimp [N]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  let u : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  have hu2 : u ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = (N : ℝ) := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hu2]
      _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have h128 : 128 * C_op ≤ u := by
    have h1 : (128 * C_op) ^ 4 ≤ (N : ℝ) := by
      have h' : (128 * C_op) ^ 4 ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
      have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by
        dsimp [N]; exact_mod_cast (by omega : M ≤ 12 * M)
      linarith
    have h2 : (128 * C_op) ^ 2 ≤ Real.sqrt (N : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc ((128 * C_op) ^ 2) ^ 2 = (128 * C_op) ^ 4 := by ring
        _ ≤ (N : ℝ) := h1
    exact Real.le_sqrt_of_sq_le h2
  have hlog_le : Real.log (N : ℝ) ≤ 4 * u := by
    have h1 := Real.log_le_sub_one_of_pos hu_pos
    have hlog_u : Real.log u = (1 / 4) * Real.log (N : ℝ) := by
      dsimp [u]
      rw [Real.sqrt_eq_rpow, Real.log_rpow (Real.sqrt_pos.mpr hN_pos),
        Real.sqrt_eq_rpow, Real.log_rpow hN_pos]
      ring
    linarith
  have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hE_half : C_op * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) ≤ 1 / 2 := by
    calc C_op * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ))
        ≤ C_op * ((4 * u) ^ 3 / u ^ 4) := by
          rw [hu4]
          gcongr
      _ = 64 * C_op / u := by field_simp [hu_pos.ne']; ring
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ hu_pos]
          linarith
  have hlow := (abs_le.mp hE_abs).1
  change |E| ≤ C_op * ((Real.log (N : ℝ)) ^ 3 / (N : ℝ)) at hE_abs
  linarith

private lemma groundOuterProd_den_le {M : ℕ} (hM : 1 ≤ M) :
    groundOuterProd (8 * M) (8 * M) (3 / 5) ≤ (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (M ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let z₂ : ℝ := (8 * M : ℝ) * (3 / 5 : ℝ) ^ 2
  have hz₂_eq : z₂ = (72 / 25 : ℝ) * (M : ℝ) := by dsimp [z₂]; ring
  have hz₂_pos : 0 < z₂ := by rw [hz₂_eq]; positivity
  have hz₂_ge : 2 * (M : ℝ) ≤ z₂ := by rw [hz₂_eq]; linarith
  have hQM : Real.regularizedUpperGamma ((M : ℝ) + 1) z₂ ≤ 2 * (1 / 2 : ℝ) ^ M := by
    have hreg := regularizedUpperGamma_le_of_le_half hM hz₂_ge
    have hfac := pow_div_factorial_le_exp hM_pos.le M
    have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ M := pow_pos hM_pos M
    have hfac_inv : ((M.factorial : ℝ))⁻¹ ≤ Real.exp (M : ℝ) / (M : ℝ) ^ M := by
      rw [le_div_iff₀ hMpow_pos]
      have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
      have h1 : (M : ℝ) ^ M ≤ Real.exp (M : ℝ) * (M.factorial : ℝ) := by
        have := (div_le_iff₀ hfac_pos).mp hfac
        linarith
      calc ((M.factorial : ℝ))⁻¹ * (M : ℝ) ^ M
          ≤ ((M.factorial : ℝ))⁻¹ * (Real.exp (M : ℝ) * (M.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.exp (M : ℝ) := by field_simp [hfac_pos.ne']
    have hexp47 : (72 / 25 : ℝ) * Real.exp (-(47 / 25 : ℝ)) ≤ 1 / 2 := by
      have hsum5 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 47 / 25 by norm_num) 5
      have hsum_val :
          ∑ i ∈ Finset.range 5, (47 / 25 : ℝ) ^ i / (i.factorial : ℝ) =
            1 + (47 / 25 : ℝ) + (47 / 25 : ℝ) ^ 2 / 2 + (47 / 25 : ℝ) ^ 3 / 6 +
              (47 / 25 : ℝ) ^ 4 / 24 := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        norm_num [Nat.factorial]
      have h6 : 2 * (72 / 25 : ℝ) ≤
          1 + (47 / 25 : ℝ) + (47 / 25 : ℝ) ^ 2 / 2 + (47 / 25 : ℝ) ^ 3 / 6 +
            (47 / 25 : ℝ) ^ 4 / 24 := by norm_num
      have h576 : 2 * (72 / 25 : ℝ) ≤ Real.exp (47 / 25) := by
        linarith [h6, hsum_val, hsum5]
      rw [Real.exp_neg]
      calc (72 / 25 : ℝ) * (Real.exp (47 / 25))⁻¹
          ≤ (1 / 2 * Real.exp (47 / 25)) * (Real.exp (47 / 25))⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 1 / 2 := by field_simp [(Real.exp_pos (47 / 25 : ℝ)).ne']
    calc Real.regularizedUpperGamma ((M : ℝ) + 1) z₂
        ≤ 2 * Real.exp (-z₂) * (z₂ ^ M * (M.factorial : ℝ)⁻¹) := by
          simpa [div_eq_mul_inv] using hreg
      _ ≤ 2 * Real.exp (-z₂) * (z₂ ^ M * (Real.exp (M : ℝ) / (M : ℝ) ^ M)) := by
          gcongr
      _ = 2 * ((72 / 25 : ℝ) * Real.exp (-(47 / 25 : ℝ))) ^ M := by
          rw [hz₂_eq, mul_pow]
          have hM_ne : (M : ℝ) ^ M ≠ 0 := hMpow_pos.ne'
          have hexp_eq : Real.exp (-((72 / 25 : ℝ) * (M : ℝ))) * Real.exp (M : ℝ) =
              (Real.exp (-(47 / 25 : ℝ))) ^ M := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]
            congr 1; ring
          calc 2 * Real.exp (-((72 / 25 : ℝ) * (M : ℝ))) *
                (((72 / 25 : ℝ) ^ M * (M : ℝ) ^ M) * (Real.exp (M : ℝ) / (M : ℝ) ^ M))
              = 2 * (72 / 25 : ℝ) ^ M *
                  (Real.exp (-((72 / 25 : ℝ) * (M : ℝ))) * Real.exp (M : ℝ)) *
                  ((M : ℝ) ^ M / (M : ℝ) ^ M) := by ring
            _ = 2 * (72 / 25 : ℝ) ^ M * (Real.exp (-(47 / 25 : ℝ))) ^ M * 1 := by
                  rw [hexp_eq, div_self hM_ne]
            _ = 2 * ((72 / 25 : ℝ) * Real.exp (-(47 / 25 : ℝ))) ^ M := by
                  rw [mul_one, mul_assoc, ← mul_pow]
      _ ≤ 2 * (1 / 2 : ℝ) ^ M := by
          gcongr
  have hprod_split : groundOuterProd (8 * M) (8 * M) (3 / 5) ≤
      ∏ k ∈ Finset.range M, Real.regularizedUpperGamma ((k : ℝ) + 1) z₂ := by
    have hz₂_nat : ((8 * M : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 2 = z₂ := by
      dsimp [z₂]; push_cast; ring
    rw [groundOuterProd_def, Nat.sub_self, hz₂_nat]
    have hIco : Finset.Ico 0 (M + 7 * M) =
        Finset.range M ∪ Finset.Ico M (M + 7 * M) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_range]; omega
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M (M + 7 * M)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [show (8 * M : ℕ) = M + 7 * M by omega, hIco, Finset.prod_union hdisj]
    have htail_le1 : ∏ k ∈ Finset.Ico M (M + 7 * M),
        Real.regularizedUpperGamma ((k : ℝ) + 1) z₂ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ Real.regularizedUpperGamma_nonneg _ _)
        (fun _ _ ↦ Real.regularizedUpperGamma_le_one _ _)
    have hhead_nn : 0 ≤ ∏ k ∈ Finset.range M, Real.regularizedUpperGamma ((k : ℝ) + 1) z₂ :=
      Finset.prod_nonneg fun _ _ ↦ Real.regularizedUpperGamma_nonneg _ _
    calc (∏ k ∈ Finset.range M, Real.regularizedUpperGamma ((k : ℝ) + 1) z₂) *
            (∏ k ∈ Finset.Ico M (M + 7 * M), Real.regularizedUpperGamma ((k : ℝ) + 1) z₂)
        ≤ (∏ k ∈ Finset.range M, Real.regularizedUpperGamma ((k : ℝ) + 1) z₂) * 1 :=
          mul_le_mul_of_nonneg_left htail_le1 hhead_nn
      _ = ∏ k ∈ Finset.range M, Real.regularizedUpperGamma ((k : ℝ) + 1) z₂ := mul_one _
  have hhead_le :
      (∏ k ∈ Finset.range M, Real.regularizedUpperGamma ((k : ℝ) + 1) z₂) ≤
        (2 * (1 / 2 : ℝ) ^ M) ^ M := by
    calc (∏ k ∈ Finset.range M, Real.regularizedUpperGamma ((k : ℝ) + 1) z₂)
        ≤ ∏ _ ∈ Finset.range M, (2 * (1 / 2 : ℝ) ^ M) := by
          refine Finset.prod_le_prod₀
            (fun _ _ ↦ Real.regularizedUpperGamma_nonneg _ _) fun k hk ↦ ?_
          have hk_lt : k < M := Finset.mem_range.mp hk
          have hmon := regularizedUpperGamma_mono_nat' (a := k + 1) (b := M + 1)
            (by omega) (by omega) hz₂_pos
          have hmon' : Real.regularizedUpperGamma ((k : ℝ) + 1) z₂ ≤
              Real.regularizedUpperGamma ((M : ℝ) + 1) z₂ := by
            simpa [Nat.cast_add, Nat.cast_one] using hmon
          exact hmon'.trans hQM
      _ = (2 * (1 / 2 : ℝ) ^ M) ^ M := by rw [Finset.prod_const, Finset.card_range]
  calc groundOuterProd (8 * M) (8 * M) (3 / 5)
      ≤ (2 * (1 / 2 : ℝ) ^ M) ^ M := hprod_split.trans hhead_le
    _ = (2 : ℝ) ^ M * ((1 / 2 : ℝ) ^ M) ^ M := mul_pow _ _ _
    _ = (2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (M ^ 2) := by rw [← pow_mul, sq]

private lemma groundOuterProd_mid_factor_ge {M : ℕ} (hM : 1 ≤ M) :
    (18 * (M : ℝ))⁻¹ * ((621 / 625 : ℝ) ^ 4) ^ M ≤
      Real.regularizedUpperGamma ((4 * M : ℝ) + 1) (((12 * M : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 2) := by
  let z₁ : ℝ := ((12 * M : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 2
  have hz₁_eq : z₁ = (108 / 25 : ℝ) * (M : ℝ) := by dsimp [z₁]; push_cast; ring
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hz₁_pos : 0 < z₁ := by rw [hz₁_eq]; positivity
  let n : ℕ := 4 * M
  have hn_pos : 1 ≤ n := by dsimp [n]; omega
  have hseries := series_rep_of_incomplete (by omega : 1 ≤ n + 1) hz₁_pos
  have hsingle : z₁ ^ n / (n.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (n + 1), z₁ ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ z₁ ^ k / (k.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hQ_ge_term : Real.exp (-z₁) * (z₁ ^ n / (n.factorial : ℝ)) ≤
      Real.regularizedUpperGamma ((4 * M : ℝ) + 1) z₁ := by
    have hcast : ((4 * M : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by dsimp [n]; push_cast; ring
    rw [hcast, hseries]
    exact mul_le_mul_of_nonneg_left hsingle (Real.exp_pos _).le
  have hstir := factorial_le_stirling_bound hn_pos
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h9sqrt_pos : 0 < 9 * Real.sqrt (n : ℝ) := by positivity
  have h9sqrt_le : 9 * Real.sqrt (n : ℝ) ≤ 18 * (M : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) ≤ 2 * (M : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      dsimp [n]; push_cast
      nlinarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
    linarith
  have hexp225 : (621 / 625 : ℝ) ≤ (27 / 25 : ℝ) * Real.exp (-(2 / 25 : ℝ)) := by
    have h1 := Real.add_one_le_exp (-(2 / 25 : ℝ))
    nlinarith
  have hz₁_n : z₁ = (27 / 25 : ℝ) * (n : ℝ) := by
    dsimp [n]; rw [hz₁_eq]; push_cast; ring
  have hexp_inv : (9 * Real.sqrt (n : ℝ))⁻¹ * ((Real.exp 1 / (n : ℝ)) ^ n) ≤
      (n.factorial : ℝ)⁻¹ := by
    have h2 : (9 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
      inv_anti₀ hfac_pos hstir
    have h3 : (9 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n)⁻¹ =
        (9 * Real.sqrt (n : ℝ))⁻¹ * ((Real.exp 1 / (n : ℝ)) ^ n) := by
      rw [mul_inv, ← inv_pow, inv_div]
    linarith
  have hterm_ge : (18 * (M : ℝ))⁻¹ * ((621 / 625 : ℝ) ^ 4) ^ M ≤
      Real.exp (-z₁) * (z₁ ^ n / (n.factorial : ℝ)) := by
    calc (18 * (M : ℝ))⁻¹ * ((621 / 625 : ℝ) ^ 4) ^ M
        = (18 * (M : ℝ))⁻¹ * (621 / 625 : ℝ) ^ n := by dsimp [n]; rw [pow_mul]
      _ ≤ (9 * Real.sqrt (n : ℝ))⁻¹ * ((27 / 25 : ℝ) * Real.exp (-(2 / 25 : ℝ))) ^ n := by
          refine mul_le_mul (inv_anti₀ h9sqrt_pos h9sqrt_le)
            (pow_le_pow_left₀ (by norm_num) hexp225 n) (by positivity) (by positivity)
      _ = (9 * Real.sqrt (n : ℝ))⁻¹ *
            (Real.exp (-z₁) * (z₁ ^ n * (Real.exp 1 / (n : ℝ)) ^ n)) := by
          rw [hz₁_n, mul_pow, mul_pow]
          have hexp_comb : Real.exp (-((27 / 25 : ℝ) * (n : ℝ))) * (Real.exp 1) ^ n =
              (Real.exp (-(2 / 25 : ℝ))) ^ n := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; ring
          have hn_ne : (n : ℝ) ^ n ≠ 0 := (pow_pos hn_real_pos n).ne'
          calc (9 * Real.sqrt (n : ℝ))⁻¹ * ((27 / 25 : ℝ) ^ n * (Real.exp (-(2 / 25 : ℝ))) ^ n)
              = (9 * Real.sqrt (n : ℝ))⁻¹ * ((27 / 25 : ℝ) ^ n *
                  (Real.exp (-((27 / 25 : ℝ) * (n : ℝ))) * (Real.exp 1) ^ n) *
                  ((n : ℝ) ^ n / (n : ℝ) ^ n)) := by
                rw [hexp_comb, div_self hn_ne, mul_one]
            _ = (9 * Real.sqrt (n : ℝ))⁻¹ *
                  (Real.exp (-((27 / 25 : ℝ) * (n : ℝ))) *
                    ((27 / 25 : ℝ) ^ n * (n : ℝ) ^ n * ((Real.exp 1) ^ n / (n : ℝ) ^ n))) := by
                ring
            _ = _ := by rw [← div_pow]
      _ = Real.exp (-z₁) * (z₁ ^ n *
            ((9 * Real.sqrt (n : ℝ))⁻¹ * (Real.exp 1 / (n : ℝ)) ^ n)) := by ring
      _ ≤ Real.exp (-z₁) * (z₁ ^ n * (n.factorial : ℝ)⁻¹) := by gcongr
      _ = Real.exp (-z₁) * (z₁ ^ n / (n.factorial : ℝ)) := by rw [div_eq_mul_inv]
  exact hterm_ge.trans hQ_ge_term

private lemma groundOuterProd_tail_factor_ge {C_lo A_lo : ℝ} (hC_lo : 0 < C_lo)
    (hlo : ∀ {a lam : ℝ}, A_lo ≤ a → lam ∈ Ioo 0 1 → 1 / 2 ≤ lam →
      1 ≤ (1 - lam) * Real.sqrt a →
      |(1 - Real.regularizedUpperGamma a (lam * a)) -
        Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)| ≤
        C_lo * (Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)) *
          (1 / a + 1 / (a * (1 - lam) ^ 2)))
    {M : ℕ} (hM_pos : 100 ≤ M) (hM_Alo : Nat.ceil A_lo ≤ M)
    (hM_Klo : 14 * ((1 + C_lo * (1 + (125 / 17 : ℝ) ^ 2)) * (125 / 17) *
      (2 / (25 * ((108 / 125 : ℝ) - 1 - Real.log (108 / 125)) ^ 2))) ≤ (M : ℝ)) :
    1 - 1 / (14 * (M : ℝ)) ≤
      Real.regularizedUpperGamma ((5 * M : ℝ) + 1) (((12 * M : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 2) := by
  let z₁ : ℝ := ((12 * M : ℕ) : ℝ) * (3 / 5 : ℝ) ^ 2
  have hz₁_eq : z₁ = (108 / 25 : ℝ) * (M : ℝ) := by dsimp [z₁]; push_cast; ring
  let a : ℝ := (5 * M : ℝ) + 1
  let lam : ℝ := z₁ / a
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have ha_ge_Alo : A_lo ≤ a := by
    have h1 : A_lo ≤ (M : ℝ) := (Nat.le_ceil A_lo).trans (Nat.cast_le.mpr hM_Alo)
    dsimp [a]; linarith
  have ha_ge_5M : 5 * (M : ℝ) ≤ a := by dsimp [a]; linarith
  have ha_le_6M : a ≤ 6 * (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    dsimp [a]; linarith
  have hlam_lo : 1 / 2 ≤ lam := by
    dsimp [lam]; rw [le_div_iff₀ ha_pos, hz₁_eq]; nlinarith
  have hlam_hi : lam ≤ 108 / 125 := by
    dsimp [lam]; rw [div_le_iff₀ ha_pos, hz₁_eq]; nlinarith
  have hlam_Ioo : lam ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hsub_ge : 17 / 125 ≤ 1 - lam := by linarith
  have hprod_ge : 1 ≤ (1 - lam) * Real.sqrt a := by
    have h100 : (100 : ℝ) ≤ a := by
      have : (100 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      dsimp [a]; linarith
    have hsqrt10 : 10 ≤ Real.sqrt a := by
      rw [show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hbound := hlo ha_ge_Alo hlam_Ioo hlam_lo hprod_ge
  rw [show lam * a = z₁ by dsimp [lam]; exact div_mul_cancel₀ _ ha_pos.ne'] at hbound
  let c_lam : ℝ := (108 / 125 : ℝ) - 1 - Real.log (108 / 125)
  have hc_lam : 0 < c_lam := by
    have hne : Real.log (108 / 125 : ℝ) ≠ 0 :=
      Real.log_ne_zero.mpr ⟨by norm_num, by norm_num, by norm_num⟩
    have hlt := Real.add_one_lt_exp hne
    rw [Real.exp_log (by norm_num)] at hlt
    dsimp [c_lam]; linarith
  have hψ_ge : c_lam ≤ lam - 1 - Real.log lam := by
    have h108 : (0 : ℝ) < 108 / 125 := by norm_num
    have hlog1 : Real.log (lam / (108 / 125)) ≤ lam / (108 / 125) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hlam_Ioo.1 h108)
    rw [Real.log_div hlam_Ioo.1.ne' h108.ne'] at hlog1
    have hlin : lam / (108 / 125) - 1 = -((108 / 125 - lam) / (108 / 125)) := by ring
    have hdiv : 108 / 125 - lam ≤ (108 / 125 - lam) / (108 / 125) := by
      rw [le_div_iff₀ h108]; nlinarith
    dsimp [c_lam]; linarith
  have hexp_ca : Real.exp (-a * (lam - 1 - Real.log lam)) ≤ 2 / (c_lam ^ 2 * a ^ 2) := by
    have hexp1 : Real.exp (-a * (lam - 1 - Real.log lam)) ≤ Real.exp (-(c_lam * a)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hψ_ge ha_pos.le]
    have hca_nn : 0 ≤ c_lam * a := mul_nonneg hc_lam.le ha_pos.le
    have hsum3 := Real.sum_le_exp_of_nonneg hca_nn 3
    have hsq_le : (c_lam * a) ^ 2 / 2 ≤ Real.exp (c_lam * a) := by
      have hmem : (c_lam * a) ^ 2 / ((2 : ℕ).factorial : ℝ) ≤
          ∑ i ∈ Finset.range 3, (c_lam * a) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (c_lam * a) ^ i / (i.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
      have h2fac : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [h2fac] at hmem
      exact hmem.trans hsum3
    have hexp_inv : Real.exp (-(c_lam * a)) ≤ 2 / (c_lam ^ 2 * a ^ 2) := by
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (by positivity : 0 < (c_lam * a) ^ 2 / 2) hsq_le
      have hdiv : ((c_lam * a) ^ 2 / 2)⁻¹ = 2 / (c_lam ^ 2 * a ^ 2) := by
        field_simp [hc_lam.ne', ha_pos.ne']
      rw [hdiv] at hinv
      exact hinv
    exact hexp1.trans hexp_inv
  let M_lo : ℝ := Real.exp (-a * (lam - 1 - Real.log lam)) /
    (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)
  have hM_lo_nn : 0 ≤ M_lo := by positivity
  have hM_lo_le : M_lo ≤ (125 / 17 : ℝ) * (2 / (c_lam ^ 2 * a ^ 2)) := by
    have hsqrt_pi : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hsqrt_a : 1 ≤ Real.sqrt a := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by dsimp [a]; linarith)
    have hden : (17 / 125 : ℝ) ≤ Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a := by
      calc (17 / 125 : ℝ) = 1 * (17 / 125 : ℝ) * 1 := by ring
        _ ≤ Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a := by gcongr
    dsimp [M_lo]
    calc Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)
        ≤ (2 / (c_lam ^ 2 * a ^ 2)) / (17 / 125 : ℝ) :=
          div_le_div₀ (by positivity) hexp_ca (by norm_num) hden
      _ = (125 / 17 : ℝ) * (2 / (c_lam ^ 2 * a ^ 2)) := by ring
  let K_lo : ℝ :=
    (1 + C_lo * (1 + (125 / 17 : ℝ) ^ 2)) * (125 / 17) * (2 / (25 * c_lam ^ 2))
  have h1Q_le : 1 - Real.regularizedUpperGamma a z₁ ≤ K_lo / (M : ℝ) ^ 2 := by
    have hη : 1 / a + 1 / (a * (1 - lam) ^ 2) ≤ 1 + (125 / 17 : ℝ) ^ 2 := by
      have ha1 : 1 / a ≤ 1 := (div_le_one ha_pos).mpr (by dsimp [a]; linarith)
      have ha2 : 1 / (a * (1 - lam) ^ 2) ≤ (125 / 17 : ℝ) ^ 2 := by
        rw [show (125 / 17 : ℝ) ^ 2 = 1 / ((17 / 125 : ℝ) ^ 2) by norm_num]
        refine one_div_le_one_div_of_le (by positivity) ?_
        calc (17 / 125 : ℝ) ^ 2 = 1 * (17 / 125 : ℝ) ^ 2 := (one_mul _).symm
          _ ≤ a * (1 - lam) ^ 2 := by gcongr; dsimp [a]; linarith
      linarith
    have habs_up : 1 - Real.regularizedUpperGamma a z₁ ≤
        M_lo * (1 + C_lo * (1 / a + 1 / (a * (1 - lam) ^ 2))) := by
      linarith [(abs_le.mp hbound).2]
    have ha2_ge : 25 * (M : ℝ) ^ 2 ≤ a ^ 2 := by nlinarith
    calc 1 - Real.regularizedUpperGamma a z₁
        ≤ M_lo * (1 + C_lo * (1 / a + 1 / (a * (1 - lam) ^ 2))) := habs_up
      _ ≤ ((125 / 17 : ℝ) * (2 / (c_lam ^ 2 * a ^ 2))) *
            (1 + C_lo * (1 + (125 / 17 : ℝ) ^ 2)) := by gcongr
      _ = ((1 + C_lo * (1 + (125 / 17 : ℝ) ^ 2)) * (125 / 17) *
            (2 / c_lam ^ 2)) / a ^ 2 := by ring
      _ ≤ ((1 + C_lo * (1 + (125 / 17 : ℝ) ^ 2)) * (125 / 17) *
            (2 / c_lam ^ 2)) / (25 * (M : ℝ) ^ 2) := by gcongr
      _ = K_lo / (M : ℝ) ^ 2 := by dsimp [K_lo]; ring
  have hKlo_le : K_lo / (M : ℝ) ^ 2 ≤ 1 / (14 * (M : ℝ)) := by
    have h14 : 14 * K_lo ≤ (M : ℝ) := hM_Klo
    rw [div_le_div_iff₀ (pow_pos hM_real 2) (by positivity)]
    nlinarith
  change 1 - 1 / (14 * (M : ℝ)) ≤ Real.regularizedUpperGamma a z₁
  linarith

private lemma groundOuterProd_num_ge {C_lo A_lo : ℝ} (hC_lo : 0 < C_lo)
    (hlo : ∀ {a lam : ℝ}, A_lo ≤ a → lam ∈ Ioo 0 1 → 1 / 2 ≤ lam →
      1 ≤ (1 - lam) * Real.sqrt a →
      |(1 - Real.regularizedUpperGamma a (lam * a)) -
        Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)| ≤
        C_lo * (Real.exp (-a * (lam - 1 - Real.log lam)) /
          (Real.sqrt (2 * Real.pi) * (1 - lam) * Real.sqrt a)) *
          (1 / a + 1 / (a * (1 - lam) ^ 2)))
    {M : ℕ} (hM_pos : 100 ≤ M) (hM_Alo : Nat.ceil A_lo ≤ M)
    (hM_Klo : 14 * ((1 + C_lo * (1 + (125 / 17 : ℝ) ^ 2)) * (125 / 17) *
      (2 / (25 * ((108 / 125 : ℝ) - 1 - Real.log (108 / 125)) ^ 2))) ≤ (M : ℝ)) :
    (1 / 2 : ℝ) * (18 * (M : ℝ))⁻¹ ^ M * ((621 / 625 : ℝ) ^ 4) ^ (M ^ 2) ≤
      groundOuterProd (12 * M) (8 * M) (3 / 5) := by
  let N : ℕ := 12 * M
  let z₁ : ℝ := (N : ℝ) * (3 / 5 : ℝ) ^ 2
  have hz₁_eq : z₁ = (108 / 25 : ℝ) * (M : ℝ) := by dsimp [z₁, N]; push_cast; ring
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hz₁_pos : 0 < z₁ := by rw [hz₁_eq]; positivity
  have hQ4M1_ge : (18 * (M : ℝ))⁻¹ * ((621 / 625 : ℝ) ^ 4) ^ M ≤
      Real.regularizedUpperGamma ((4 * M : ℝ) + 1) z₁ :=
    groundOuterProd_mid_factor_ge (by omega : 1 ≤ M)
  have hQ5M1_ge : 1 - 1 / (14 * (M : ℝ)) ≤
      Real.regularizedUpperGamma ((5 * M : ℝ) + 1) z₁ :=
    groundOuterProd_tail_factor_ge hC_lo hlo hM_pos hM_Alo hM_Klo
  have hsplit_num : groundOuterProd N (8 * M) (3 / 5) =
      (∏ k ∈ Finset.Ico (4 * M) (5 * M), Real.regularizedUpperGamma ((k : ℝ) + 1) z₁) *
      (∏ k ∈ Finset.Ico (5 * M) (12 * M), Real.regularizedUpperGamma ((k : ℝ) + 1) z₁) := by
    rw [groundOuterProd_def]
    have hsub : N - 8 * M = 4 * M := by dsimp [N]; omega
    have hIco : Finset.Ico (4 * M) (12 * M) =
        Finset.Ico (4 * M) (5 * M) ∪ Finset.Ico (5 * M) (12 * M) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico (4 * M) (5 * M)) (Finset.Ico (5 * M) (12 * M)) :=
      Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
        rw [Finset.mem_Ico] at hk1 hk2; omega
    change (∏ k ∈ Finset.Ico (N - 8 * M) N, Real.regularizedUpperGamma ((k : ℝ) + 1) z₁) = _
    rw [hsub, show N = 12 * M from rfl, hIco, Finset.prod_union hdisj]
  have hprod_mid_ge : (18 * (M : ℝ))⁻¹ ^ M * ((621 / 625 : ℝ) ^ 4) ^ (M ^ 2) ≤
      ∏ k ∈ Finset.Ico (4 * M) (5 * M), Real.regularizedUpperGamma ((k : ℝ) + 1) z₁ := by
    have hcard : (Finset.Ico (4 * M) (5 * M)).card = M := by rw [Nat.card_Ico]; omega
    calc (18 * (M : ℝ))⁻¹ ^ M * ((621 / 625 : ℝ) ^ 4) ^ (M ^ 2)
        = ((18 * (M : ℝ))⁻¹ * ((621 / 625 : ℝ) ^ 4) ^ M) ^ M := by
          rw [mul_pow, sq, pow_mul ((621 / 625 : ℝ) ^ 4) M M]
      _ = ∏ _ ∈ Finset.Ico (4 * M) (5 * M),
            ((18 * (M : ℝ))⁻¹ * ((621 / 625 : ℝ) ^ 4) ^ M) := by
          rw [Finset.prod_const, hcard]
      _ ≤ ∏ k ∈ Finset.Ico (4 * M) (5 * M), Real.regularizedUpperGamma ((k : ℝ) + 1) z₁ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
          rw [Finset.mem_Ico] at hk
          have hmon := regularizedUpperGamma_mono_nat' (a := 4 * M + 1) (b := k + 1)
            (by omega) (by omega) hz₁_pos
          have hmon' : Real.regularizedUpperGamma ((4 * M : ℝ) + 1) z₁ ≤
              Real.regularizedUpperGamma ((k : ℝ) + 1) z₁ := by
            simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hmon
          exact hQ4M1_ge.trans hmon'
  have hprod_tail_ge : (1 / 2 : ℝ) ≤
      ∏ k ∈ Finset.Ico (5 * M) (12 * M), Real.regularizedUpperGamma ((k : ℝ) + 1) z₁ := by
    have hcard : (Finset.Ico (5 * M) (12 * M)).card = 7 * M := by rw [Nat.card_Ico]; omega
    have hq0 : 0 ≤ 1 / (14 * (M : ℝ)) := by positivity
    have hq1 : 1 / (14 * (M : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast (by omega : 1 ≤ M)]
    have hbern := one_sub_mul_le_one_sub_pow' hq0 hq1 (7 * M)
    have h7M_eq : ((7 * M : ℕ) : ℝ) * (1 / (14 * (M : ℝ))) = 1 / 2 := by
      push_cast; field_simp [hM_real.ne']; ring
    have hpow_ge : (1 - 1 / (14 * (M : ℝ))) ^ (7 * M) ≤
        ∏ k ∈ Finset.Ico (5 * M) (12 * M), Real.regularizedUpperGamma ((k : ℝ) + 1) z₁ := by
      calc (1 - 1 / (14 * (M : ℝ))) ^ (7 * M)
          = ∏ _ ∈ Finset.Ico (5 * M) (12 * M), (1 - 1 / (14 * (M : ℝ))) := by
            rw [Finset.prod_const, hcard]
        _ ≤ ∏ k ∈ Finset.Ico (5 * M) (12 * M),
              Real.regularizedUpperGamma ((k : ℝ) + 1) z₁ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hq1) fun k hk ↦ ?_
            rw [Finset.mem_Ico] at hk
            have hmon := regularizedUpperGamma_mono_nat' (a := 5 * M + 1) (b := k + 1)
              (by omega) (by omega) hz₁_pos
            have hmon' : Real.regularizedUpperGamma ((5 * M : ℝ) + 1) z₁ ≤
                Real.regularizedUpperGamma ((k : ℝ) + 1) z₁ := by
              simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hmon
            exact hQ5M1_ge.trans hmon'
    linarith
  change _ ≤ groundOuterProd N (8 * M) (3 / 5)
  rw [hsplit_num]
  calc (1 / 2 : ℝ) * (18 * (M : ℝ))⁻¹ ^ M * ((621 / 625 : ℝ) ^ 4) ^ (M ^ 2)
      = ((18 * (M : ℝ))⁻¹ ^ M * ((621 / 625 : ℝ) ^ 4) ^ (M ^ 2)) * (1 / 2 : ℝ) := by ring
    _ ≤ (∏ k ∈ Finset.Ico (4 * M) (5 * M), Real.regularizedUpperGamma ((k : ℝ) + 1) z₁) *
          (∏ k ∈ Finset.Ico (5 * M) (12 * M), Real.regularizedUpperGamma ((k : ℝ) + 1) z₁) :=
        mul_le_mul hprod_mid_ge hprod_tail_ge (by norm_num)
          (Finset.prod_nonneg fun _ _ ↦ Real.regularizedUpperGamma_nonneg _ _)

/-- Asymptotic counterexample to Equation (3.3) and Theorem 1.1 as written with the $N_c$-rescaled
hole probability factor $\mathbb{P}_{\mathcal{G}_{N_c}}(\forall \lambda : |\lambda| > R)$:
at $c = 2/3$ and $R = 3/5$ ($R^2 = 9/25 > 1/3 = 1 - c$), the ratio
$$\frac{\mathbb{P}_{\mathcal{G}_N}(\#\{\lambda : |\lambda| > R\} = N_c)}
       {\mathbb{P}_{\mathcal{G}_{N_c}}(\forall \lambda : |\lambda| > R) \cdot
        \sum_{l=0}^{\infty} p(l) \bigl(\tfrac{1-c}{R^2}\bigr)^l}$$
diverges to $+\infty$ as $N \to \infty$ (specifically, takes arbitrarily large values). -/
theorem overcrowding_theorem_1_1_asymptotic_counterexample :
    ∀ B : ℝ, ∃ N : ℕ, 0 < N ∧
      B < ginibreProbOuterCount N (3 / 5) (overcrowdingCount (2 / 3) N) /
        (ginibreProbOuterCount (overcrowdingCount (2 / 3) N) (3 / 5)
            (overcrowdingCount (2 / 3) N) *
          partitionGeneratingSeries ((1 - (2 / 3 : ℝ)) / (3 / 5 : ℝ) ^ 2)) := by
  intro B
  have hR0 : (0 : ℝ) < 3 / 5 := by norm_num
  have hR1 : (3 / 5 : ℝ) < 1 := by norm_num
  have hc0 : 1 - (3 / 5 : ℝ) ^ 2 < 2 / 3 := by norm_num
  have hc1 : (2 / 3 : ℝ) < 1 := by norm_num
  let x : ℝ := (1 - (2 / 3 : ℝ)) / (3 / 5 : ℝ) ^ 2
  have hx0 : 0 ≤ x := by dsimp [x]; norm_num
  have hx1 : x < 1 := by dsimp [x]; norm_num
  let S_P : ℝ := partitionGeneratingSeries x
  have hSP_pos : 0 < S_P := partitionGeneratingSeries_pos hx0 hx1
  obtain ⟨C_op, hC_op, N_op, hN_op⟩ := overcrowding_probability hR0 hR1 hc0 hc1
  obtain ⟨C_lo, hC_lo, A_lo, _hA_lo, hlo⟩ :=
    incomplete_gamma_lower_asymp (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let c_lam : ℝ := (108 / 125 : ℝ) - 1 - Real.log (108 / 125)
  let K_lo : ℝ :=
    (1 + C_lo * (1 + (125 / 17 : ℝ) ^ 2)) * (125 / 17) * (2 / (25 * c_lam ^ 2))
  let M : ℕ := max N_op (max (Nat.ceil ((128 * C_op) ^ 4) + 1)
    (max (Nat.ceil A_lo) (max (Nat.ceil (14 * K_lo) + 100) (max 600 (Nat.ceil (4 * B) + 1)))))
  have hM_op : N_op ≤ M := le_max_left _ _
  have hM_err : Nat.ceil ((128 * C_op) ^ 4) + 1 ≤ M :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_Alo : Nat.ceil A_lo ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hM_Klo_nat : Nat.ceil (14 * K_lo) + 100 ≤ M :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hM_600 : 600 ≤ M :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hM_B : Nat.ceil (4 * B) + 1 ≤ M :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hM_pos_nat : 0 < M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
  let N : ℕ := 12 * M
  have hN_pos_nat : 0 < N := by dsimp [N]; omega
  have hm_eq : overcrowdingCount (2 / 3) N = 8 * M := by
    rw [overcrowdingCount_def]
    have hmul : (2 / 3 : ℝ) * (N : ℝ) = ((8 * M : ℕ) : ℝ) := by
      dsimp [N]; push_cast; ring
    rw [hmul, Nat.floor_natCast]
  obtain ⟨E, hE_abs, hprob⟩ := hN_op N (by dsimp [N]; omega)
  have hE_ge : (1 / 2 : ℝ) ≤ 1 + E :=
    asymp_counter_err_half hC_op hM_pos_nat hM_err hE_abs
  have hden_le := groundOuterProd_den_le (by omega : 1 ≤ M)
  have hM_14K : 14 * K_lo ≤ (M : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have hnum_ge := groundOuterProd_num_ge hC_lo hlo (by omega : 100 ≤ M) hM_Alo hM_14K
  have h32_ge := three_halves_pow_ge_72_mul hM_600
  have h2pow_ge := nat_le_two_pow M
  have hhole_eq : ginibreProbOuterCount (overcrowdingCount (2 / 3) N) (3 / 5)
      (overcrowdingCount (2 / 3) N) = groundOuterProd (8 * M) (8 * M) (3 / 5) := by
    rw [hm_eq, groundOuterProd_hole_eq (by omega : 0 < 8 * M) hR0]
  have hden_pos : 0 < groundOuterProd (8 * M) (8 * M) (3 / 5) * S_P :=
    mul_pos (groundOuterProd_pos _ _ _) hSP_pos
  have hprob_ge : (1 / 2 : ℝ) * groundOuterProd N (8 * M) (3 / 5) * S_P ≤
      ginibreProbOuterCount N (3 / 5) (overcrowdingCount (2 / 3) N) := by
    rw [hprob, hm_eq]
    have h1 : groundOuterProd N (8 * M) (3 / 5) * S_P * (1 / 2 : ℝ) ≤
        groundOuterProd N (8 * M) (3 / 5) * S_P * (1 + E) :=
      mul_le_mul_of_nonneg_left hE_ge (mul_pos (groundOuterProd_pos _ _ _) hSP_pos).le
    change _ ≤ groundOuterProd N (8 * M) (3 / 5) * S_P * (1 + E)
    linarith
  have hbase : (3 / 2 : ℝ) ≤ 2 * (621 / 625 : ℝ) ^ 4 := by norm_num
  have hM2_ge : (3 / 2 : ℝ) ^ (M ^ 2) ≤ (2 * (621 / 625 : ℝ) ^ 4) ^ (M ^ 2) :=
    pow_le_pow_left₀ (by norm_num) hbase (M ^ 2)
  have hfinal : ((3 / 2 : ℝ) ^ M / (36 * (M : ℝ))) ^ M ≥ (2 : ℝ) ^ M := by
    have h1 : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ M / (36 * (M : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    exact pow_le_pow_left₀ (by norm_num) h1 M
  have hB_lt : B < (1 / 4 : ℝ) * (2 : ℝ) ^ M := by
    have h1 : 4 * B < (M : ℝ) := by
      have h' : 4 * B ≤ (Nat.ceil (4 * B) : ℝ) := Nat.le_ceil _
      have h'' : (Nat.ceil (4 * B) + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_B
      linarith
    linarith
  have hcalc : (1 / 4 : ℝ) * (2 : ℝ) ^ M ≤
      ((1 / 2 : ℝ) * groundOuterProd N (8 * M) (3 / 5) * S_P) /
        (groundOuterProd (8 * M) (8 * M) (3 / 5) * S_P) := by
    rw [show ((1 / 2 : ℝ) * groundOuterProd N (8 * M) (3 / 5) * S_P) /
          (groundOuterProd (8 * M) (8 * M) (3 / 5) * S_P) =
        (1 / 2 : ℝ) * groundOuterProd N (8 * M) (3 / 5) /
          groundOuterProd (8 * M) (8 * M) (3 / 5) by
      field_simp [hSP_pos.ne', (groundOuterProd_pos (8 * M) (8 * M) (3 / 5)).ne']]
    rw [le_div_iff₀ (groundOuterProd_pos _ _ _)]
    calc (1 / 4 : ℝ) * (2 : ℝ) ^ M * groundOuterProd (8 * M) (8 * M) (3 / 5)
        ≤ (1 / 4 : ℝ) * ((3 / 2 : ℝ) ^ M / (36 * (M : ℝ))) ^ M *
            ((2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (M ^ 2)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hfinal (by norm_num)) hden_le
            (groundOuterProd_pos _ _ _).le (by positivity)
      _ = (1 / 4 : ℝ) * (18 * (M : ℝ))⁻¹ ^ M *
            ((3 / 2 : ℝ) ^ (M ^ 2) * (1 / 2 : ℝ) ^ (M ^ 2)) := by
          have hpow1 : ((3 / 2 : ℝ) ^ M / (36 * (M : ℝ))) ^ M =
              (3 / 2 : ℝ) ^ (M ^ 2) / ((2 : ℝ) ^ M * (18 * (M : ℝ)) ^ M) := by
            rw [div_pow, ← pow_mul, ← sq,
              show (36 * (M : ℝ)) = 2 * (18 * (M : ℝ)) by ring, mul_pow]
          rw [hpow1, inv_pow]
          have hne18 : (18 * (M : ℝ)) ^ M ≠ 0 := (pow_pos (by positivity) M).ne'
          have hne2 : (2 : ℝ) ^ M ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) M).ne'
          field_simp [hne18, hne2]
      _ ≤ (1 / 4 : ℝ) * (18 * (M : ℝ))⁻¹ ^ M *
            ((2 * (621 / 625 : ℝ) ^ 4) ^ (M ^ 2) * (1 / 2 : ℝ) ^ (M ^ 2)) := by
          gcongr
      _ = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (18 * (M : ℝ))⁻¹ ^ M *
            ((621 / 625 : ℝ) ^ 4) ^ (M ^ 2)) := by
          rw [← mul_pow]
          have h212 : 2 * (621 / 625 : ℝ) ^ 4 * (1 / 2 : ℝ) = (621 / 625 : ℝ) ^ 4 := by ring
          rw [h212]; ring
      _ ≤ (1 / 2 : ℝ) * groundOuterProd N (8 * M) (3 / 5) :=
          mul_le_mul_of_nonneg_left hnum_ge (by norm_num)
  have hdiv_ge : ((1 / 2 : ℝ) * groundOuterProd N (8 * M) (3 / 5) * S_P) /
        (groundOuterProd (8 * M) (8 * M) (3 / 5) * S_P) ≤
      ginibreProbOuterCount N (3 / 5) (overcrowdingCount (2 / 3) N) /
        (groundOuterProd (8 * M) (8 * M) (3 / 5) * S_P) :=
    div_le_div_of_nonneg_right hprob_ge hden_pos.le
  refine ⟨N, hN_pos_nat, ?_⟩
  rw [hhole_eq]
  exact lt_of_lt_of_le (lt_of_lt_of_le hB_lt hcalc) hdiv_ge

end

end Papers.arxiv_2511_12654
