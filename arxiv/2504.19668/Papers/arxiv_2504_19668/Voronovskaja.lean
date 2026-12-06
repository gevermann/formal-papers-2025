module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan and Madan Mohan Soren,
   "Weighted approximation By Max-product Kantrovich type Exponential Sampling Series",
   arXiv:2504.19668 (2025-04-28), https://arxiv.org/abs/2504.19668.
   Original paper copyright (c) 2025 Satyaranjan Pradhan and Madan Mohan Soren, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2504_19668.MellinTaylor
public import Papers.arxiv_2504_19668.Operator
public import Papers.arxiv_2504_19668.WeightedSpaces

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Quantitative Voronovskaja Asymptotic Theorems (Theorem 3.4)

This module formalizes Theorem 3.4 of Satyaranjan Pradhan and Madan Mohan Soren,
*"Weighted approximation By Max-product Kantrovich type Exponential Sampling Series"*
(`arXiv:2504.19668v1`, Section 3):

1. `voronovskaja_maxProdKantorovich_upper`: the sharp quantitative upper Voronovskaja inequality
   for the nonlinear max-product Kantorovich exponential sampling operator `𝓜^ϰ_m(h, z)` with
   the complete inner binomial-moment sum over `l = 0, ..., r` (including the `l = 0` Kantorovich
   midpoint shift).
2. `linearAlgMoment`, `linearAbsMoment`, `voronovskaja_linearKantorovich`: the full two-sided
   quantitative Voronovskaja asymptotic inequality for the linear Kantorovich exponential sampling
   series `I^ϰ_m(h, z)`.

## Formalization notes

In Theorem 3.4 (`main.tex` lines 488, 496), the inner sum omits `l = 0` and the proof splits
the nonlinear supremum `⋁_{j ∈ ℤ}` additively (`= I_1 + I_2`) rather than subadditively (`≤`).
`voronovskaja_maxProdKantorovich_upper` establishes the exact upper inequality with `l = 0, ..., r`,
and `voronovskaja_linearKantorovich` establishes the two-sided inequality for the linear Kantorovich
operator.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2504_19668

/-- **Theorem 3.4 (Upper quantitative Voronovskaja inequality for `𝓜^ϰ_m`)**: Let `n ≥ 1`,
`h ∈ C^n(ℝ₊)` nonnegative with `θ^n h ∈ 𝓑^w(ℝ₊)`, and `ϰ ≥ 0` satisfy `(ϰ₁)` for `κ = n + 5`
with `0 < 𝓐_0(ϰ, z^m)`. Whenever `0 ≤ θ^r h(z)` for `1 ≤ r ≤ n`, `1 ≤ m`, and `z > 0`,
`m * (𝓜^ϰ_m(h, z) - h(z)) - (1 / 𝓐_0(ϰ, z^m)) * ∑_{r=1}^n (θ^r h(z) / (r! m^{r-1})) *
  ∑_{l=0}^r C(r, l) 𝓐_l(ϰ, z^m) / (r - l + 1)` is bounded above by the quantitative remainder. -/
theorem voronovskaja_maxProdKantorovich_upper {ϰ h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hϰ_nn : ∀ u > 0, 0 ≤ ϰ u)
    (h0 : HasFiniteDiscreteMoment ϰ 0)
    (hn5 : HasFiniteDiscreteMoment ϰ (n + 5 : ℕ))
    (hh_nn : ∀ x > 0, 0 ≤ h x)
    (hh_diff : ContDiffOn ℝ n h (Ioi 0))
    (hhn_wb : IsWeightedBounded (eulerHomogOp^[n] h))
    {m z : ℝ} (hm : 1 ≤ m) (hz : 0 < z)
    (hA0_pos : 0 < discreteAlgMoment ϰ 0 (z ^ m))
    (hder_nn : ∀ r ∈ Finset.Icc 1 n, 0 ≤ (eulerHomogOp^[r] h) z) :
    m * (maxProdKantorovich ϰ h m z - h z) -
      (1 / discreteAlgMoment ϰ 0 (z ^ m)) *
        ∑ r ∈ Finset.Icc 1 n,
          ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ (r - 1))) *
            ∑ l ∈ Finset.range (r + 1),
              (Nat.choose r l : ℝ) * discreteAlgMoment ϰ l (z ^ m) /
                ((r - l : ℕ) + 1 : ℝ)) ≤
      (2 ^ (n + 5) / (discreteAlgMoment ϰ 0 (z ^ m) * m ^ (n - 1 : ℤ) * (Nat.factorial n : ℝ))) *
        (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) *
        (discreteAbsMoment ϰ 0 / ((n : ℝ) + 1) +
          2 ^ 5 * discreteAbsMoment ϰ 0 / ((n : ℝ) + 6) +
          discreteAbsMoment ϰ n +
          2 ^ 5 * discreteAbsMoment ϰ (n + 5 : ℕ)) := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hρ_pos : 0 < 1 / m := one_div_pos.mpr hm_pos
  have hρ_le1 : 1 / m ≤ 1 := div_le_one_of_le₀ hm hm_pos.le
  have hzm : 0 < z ^ m := Real.rpow_pos_of_pos hz m
  have hlog_zm : Real.log (z ^ m) = m * Real.log z := Real.log_rpow hz m
  have hn_moment := hasFiniteDiscreteMoment_of_le h0 hn5 (Nat.cast_nonneg n)
    (by exact_mod_cast Nat.le_add_right n 5)
  have hA_bdd : ∀ l ≤ n, BddAbove (range fun j : ℤ ↦
      ϰ (Real.exp (-j) * z ^ m) * ((j : ℝ) - Real.log (z ^ m)) ^ l) := fun l hl ↦ by
    have hlm := hasFiniteDiscreteMoment_of_le h0 hn5 (Nat.cast_nonneg l)
      (by exact_mod_cast hl.trans (Nat.le_add_right n 5))
    obtain ⟨C, hC⟩ := hlm
    refine ⟨C, forall_mem_range.mpr fun j ↦ (le_abs_self _).trans ?_⟩
    have hb := hC (z ^ m) hzm j
    rw [abs_mul, abs_pow, ← Real.rpow_natCast]
    exact hb
  let C_rem : ℝ := (2 ^ (n + 5) / (m ^ n * (Nat.factorial n : ℝ))) *
    (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) *
    (discreteAbsMoment ϰ 0 / ((n : ℝ) + 1) +
      2 ^ 5 * discreteAbsMoment ϰ 0 / ((n : ℝ) + 6) +
      discreteAbsMoment ϰ n +
      2 ^ 5 * discreteAbsMoment ϰ (n + 5 : ℕ))
  let M_main : ℝ := ∑ r ∈ Finset.Icc 1 n,
    ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ r)) *
      ∑ l ∈ Finset.range (r + 1),
        (Nat.choose r l : ℝ) * discreteAlgMoment ϰ l (z ^ m) /
          ((r - l : ℕ) + 1 : ℝ))
  have hrem_bound : ∀ j : ℤ,
      ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, mellinTaylorRemainder h n z (Real.exp v)) ≤
        C_rem := fun j ↦ by
    have hab : (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have h16 : 16 * (1 + (1 / m) ^ 2) ^ 2 ≤ 64 := by
      have hsq : (1 / m) ^ 2 ≤ 1 :=
        (pow_le_pow_left₀ hρ_pos.le hρ_le1 2).trans_eq (one_pow 2)
      nlinarith
    have hw_nn : 0 ≤ weightedLogModulus (eulerHomogOp^[n] h) (1 / m) :=
      weightedLogModulus_nonneg (eulerHomogOp^[n] h) hρ_pos.le
    have hC_osc :
        0 ≤ 64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) := by
      positivity
    have hrem_v : ∀ v : ℝ, |mellinTaylorRemainder h n z (Real.exp v)| ≤
        (64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
          (Nat.factorial n : ℝ)) *
          (|v - Real.log z| ^ n + |v - Real.log z| ^ (n + 5) / (1 / m) ^ 5) := fun v ↦
      abs_mellinTaylorRemainder_exp_le_of_osc_bound hn hh_diff v hz hρ_pos hC_osc fun ϑ hϑ _ ↦ by
        have hb := abs_sub_le_weightedLogModulus hhn_wb hϑ hz hρ_pos
        calc
          |eulerHomogOp^[n] h ϑ - eulerHomogOp^[n] h z|
              ≤ 16 * (1 + (1 / m) ^ 2) ^ 2 * (1 + Real.log z ^ 2) *
                  (1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5) *
                  weightedLogModulus (eulerHomogOp^[n] h) (1 / m) := hb
          _ ≤ 64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) *
                (1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5) := by
              have h1 := mul_le_mul_of_nonneg_right h16 (by positivity : 0 ≤ 1 + Real.log z ^ 2)
              have h2 := mul_le_mul_of_nonneg_right h1
                (by positivity : 0 ≤ 1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5)
              have h3 := mul_le_mul_of_nonneg_right h2 hw_nn
              linarith [show 64 * (1 + Real.log z ^ 2) *
                (1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5) *
                weightedLogModulus (eulerHomogOp^[n] h) (1 / m) =
                64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) *
                (1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5) by ring]
    have hint_rem : IntervalIntegrable (fun v : ℝ ↦ mellinTaylorRemainder h n z (Real.exp v))
        volume ((j : ℝ) / m) (((j : ℝ) + 1) / m) := by
      have hh_cont : Continuous (fun v : ℝ ↦ h (Real.exp v)) :=
        (hh_diff.continuousOn).comp_continuous Real.continuous_exp Real.exp_pos
      have hp_cont : Continuous (fun v : ℝ ↦ mellinTaylorPoly h n z (Real.exp v)) := by
        simp_rw [mellinTaylorPoly_apply, Real.log_exp]; fun_prop
      exact (hh_cont.sub hp_cont).intervalIntegrable _ _
    have hint_p1 : IntervalIntegrable (fun v : ℝ ↦ |v - Real.log z| ^ n) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_p2 : IntervalIntegrable (fun v : ℝ ↦ |v - Real.log z| ^ (n + 5) / (1 / m) ^ 5) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_le : m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m,
        mellinTaylorRemainder h n z (Real.exp v)) ≤
        (64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
          (Nat.factorial n : ℝ)) *
          ((2 ^ (n - 1) / m ^ n) * (1 / ((n : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ n) +
            m ^ 5 * ((2 ^ (n + 5 - 1) / m ^ (n + 5)) *
              (1 / (((n + 5 : ℕ) : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ (n + 5)))) := by
      have hm1 := (intervalIntegral.abs_integral_le_integral_abs hab).trans
        (intervalIntegral.integral_mono_on hab hint_rem.norm
          ((hint_p1.add hint_p2).const_mul _) fun v _ ↦ hrem_v v)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_p1 hint_p2,
        intervalIntegral.integral_div] at hm1
      have hkn := kantorovich_abs_pow_integral_le hm_pos z j hn
      have hkn5 := kantorovich_abs_pow_integral_le hm_pos z j (by omega : 1 ≤ n + 5)
      have hdiv5 : m * ((∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ (n + 5)) /
          (1 / m) ^ 5) =
          m ^ 5 * (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ (n + 5)) := by
        field_simp [hm_pos.ne']
      have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      calc
        m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, mellinTaylorRemainder h n z (Real.exp v))
            ≤ m * |∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m,
                mellinTaylorRemainder h n z (Real.exp v)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hm_pos.le
        _ ≤ m * ((64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
                (Nat.factorial n : ℝ)) *
                ((∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ n) +
                  (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ (n + 5)) /
                    (1 / m) ^ 5)) :=
              mul_le_mul_of_nonneg_left hm1 hm_pos.le
        _ = (64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
                (Nat.factorial n : ℝ)) *
                ((m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ n) +
                  m * ((∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ (n + 5)) /
                    (1 / m) ^ 5)) := by ring
        _ ≤ _ := by rw [hdiv5]; gcongr
    have hϰ_j_nn : 0 ≤ ϰ (Real.exp (-j) * z ^ m) :=
      hϰ_nn _ (mul_pos (Real.exp_pos _) hzm)
    have hm0 := abs_kernel_mul_rpow_le_discreteAbsMoment h0 hzm j
    rw [abs_of_nonneg hϰ_j_nn, Real.rpow_zero, mul_one] at hm0
    have hmn := abs_kernel_mul_rpow_le_discreteAbsMoment hn_moment hzm j
    rw [abs_of_nonneg hϰ_j_nn, Real.rpow_natCast, hlog_zm] at hmn
    have hmn5 := abs_kernel_mul_rpow_le_discreteAbsMoment hn5 hzm j
    rw [abs_of_nonneg hϰ_j_nn, Real.rpow_natCast, hlog_zm] at hmn5
    calc
      ϰ (Real.exp (-j) * z ^ m) *
          (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, mellinTaylorRemainder h n z (Real.exp v))
          ≤ ϰ (Real.exp (-j) * z ^ m) *
              ((64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
                (Nat.factorial n : ℝ)) *
                ((2 ^ (n - 1) / m ^ n) * (1 / ((n : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ n) +
                  m ^ 5 * ((2 ^ (n + 5 - 1) / m ^ (n + 5)) *
                    (1 / (((n + 5 : ℕ) : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ (n + 5))))) :=
            mul_le_mul_of_nonneg_left hint_le hϰ_j_nn
      _ = (2 ^ (n + 5) / (m ^ n * (Nat.factorial n : ℝ))) *
            (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) *
            (ϰ (Real.exp (-j) * z ^ m) / ((n : ℝ) + 1) +
              2 ^ 5 * ϰ (Real.exp (-j) * z ^ m) / ((n : ℝ) + 6) +
              ϰ (Real.exp (-j) * z ^ m) * |(j : ℝ) - m * Real.log z| ^ n +
              2 ^ 5 * (ϰ (Real.exp (-j) * z ^ m) * |(j : ℝ) - m * Real.log z| ^ (n + 5))) := by
            have h2n : (2 : ℝ) ^ (n - 1) = 2 ^ n / 2 := by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
              rw [Nat.add_sub_cancel, pow_succ]; ring
            have h2n5 : (2 : ℝ) ^ (n + 5 - 1) = 2 ^ n * 16 := by
              have hsub5 : n + 5 - 1 = n + 4 := by omega
              rw [hsub5, pow_add]; norm_num
            have hpow2 : (2 : ℝ) ^ (n + 5) = 2 ^ n * 32 := by rw [pow_add]; norm_num
            have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) :=
              Nat.cast_pos.mpr (Nat.factorial_pos n)
            have hcast5 : (((n + 5 : ℕ) : ℝ) + 1) = (n : ℝ) + 6 := by push_cast; ring
            rw [h2n, h2n5, hcast5, hpow2, pow_add m n 5]
            field_simp [hm_pos.ne', hfac_pos.ne']
            ring
      _ ≤ C_rem := by
            dsimp only [C_rem]; gcongr
  have hterm_j : ∀ j : ℤ,
      ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)) ≤
        discreteAlgMoment ϰ 0 (z ^ m) * h z + M_main + C_rem := fun j ↦ by
    have hϰ_j_nn : 0 ≤ ϰ (Real.exp (-j) * z ^ m) :=
      hϰ_nn _ (mul_pos (Real.exp_pos _) hzm)
    have hsplit_v : ∀ v : ℝ, h (Real.exp v) = h z +
        (∑ r ∈ Finset.Icc 1 n,
          (eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) * (v - Real.log z) ^ r) +
        mellinTaylorRemainder h n z (Real.exp v) := fun v ↦ by
      have hmt := add_mellinTaylorRemainder_eq h n z (Real.exp v)
      rw [mellinTaylorPoly_apply, Real.log_exp] at hmt
      have hrange : ∑ r ∈ Finset.range (n + 1),
          (eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) * (v - Real.log z) ^ r =
          h z + ∑ r ∈ Finset.Icc 1 n,
            (eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) * (v - Real.log z) ^ r := by
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
          show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by ext x; simp]
        simp
      linarith
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ h z) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) := intervalIntegrable_const
    have hint_s : IntervalIntegrable (fun v : ℝ ↦ ∑ r ∈ Finset.Icc 1 n,
        (eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) * (v - Real.log z) ^ r) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_r : IntervalIntegrable (fun v : ℝ ↦ mellinTaylorRemainder h n z (Real.exp v))
        volume ((j : ℝ) / m) (((j : ℝ) + 1) / m) := by
      have hh_cont : Continuous (fun v : ℝ ↦ h (Real.exp v)) :=
        (hh_diff.continuousOn).comp_continuous Real.continuous_exp Real.exp_pos
      have hp_cont : Continuous (fun v : ℝ ↦ mellinTaylorPoly h n z (Real.exp v)) := by
        simp_rw [mellinTaylorPoly_apply, Real.log_exp]; fun_prop
      exact (hh_cont.sub hp_cont).intervalIntegrable _ _
    have hint_eq : m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)) =
        h z +
        (∑ r ∈ Finset.Icc 1 n,
          (eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ r)) *
            ∑ l ∈ Finset.range (r + 1),
              (Nat.choose r l : ℝ) * ((j : ℝ) - m * Real.log z) ^ l /
                ((r - l : ℕ) + 1 : ℝ)) +
        m * (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, mellinTaylorRemainder h n z (Real.exp v)) := by
      simp_rw [hsplit_v]
      rw [intervalIntegral.integral_add (hint_c.add hint_s) hint_r,
        intervalIntegral.integral_add hint_c hint_s,
        intervalIntegral.integral_const, smul_eq_mul,
        show ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m by ring,
        intervalIntegral.integral_finsetSum fun r _ ↦
          (by fun_prop : Continuous _).intervalIntegrable _ _]
      simp_rw [intervalIntegral.integral_const_mul]
      rw [mul_add, mul_add, Finset.mul_sum]
      have hc_eq : m * (1 / m * h z) = h z := by field_simp [hm_pos.ne']
      rw [hc_eq]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← mul_assoc, mul_comm m _, mul_assoc, kantorovich_binomial_integral hm_pos z j r]
      ring
    rw [hint_eq, mul_add, mul_add]
    have hden_eq : sSup (range fun i : ℤ ↦ ϰ (Real.exp (-i) * z ^ m)) =
        discreteAlgMoment ϰ 0 (z ^ m) := (discreteAlgMoment_zero ϰ (z ^ m)).symm
    have hA0_j : ϰ (Real.exp (-j) * z ^ m) * h z ≤ discreteAlgMoment ϰ 0 (z ^ m) * h z := by
      refine mul_le_mul_of_nonneg_right ?_ (hh_nn z hz)
      rw [← hden_eq]
      exact le_csSup (by simpa [discreteAlgMoment_zero] using hA_bdd 0 (Nat.zero_le n)) ⟨j, rfl⟩
    have hmain_j : ϰ (Real.exp (-j) * z ^ m) *
        (∑ r ∈ Finset.Icc 1 n,
          (eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ r)) *
            ∑ l ∈ Finset.range (r + 1),
              (Nat.choose r l : ℝ) * ((j : ℝ) - m * Real.log z) ^ l /
                ((r - l : ℕ) + 1 : ℝ)) ≤ M_main := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr_le_n : r ≤ n := (Finset.mem_Icc.mp hr).2
      have hcoeff_nn : 0 ≤ eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ r) := by
        have := hder_nn r hr; positivity
      rw [← mul_assoc, mul_comm (ϰ _) _, mul_assoc, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l hl ↦ ?_) hcoeff_nn
      have hl_le_r : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hden_pos : 0 < ((r - l : ℕ) + 1 : ℝ) := by positivity
      have hch_nn : 0 ≤ (Nat.choose r l : ℝ) := Nat.cast_nonneg _
      have hmom_le : ϰ (Real.exp (-j) * z ^ m) * ((j : ℝ) - m * Real.log z) ^ l ≤
          discreteAlgMoment ϰ l (z ^ m) := by
        rw [← hlog_zm]
        exact le_csSup (hA_bdd l (hl_le_r.trans hr_le_n)) ⟨j, rfl⟩
      calc
        ϰ (Real.exp (-j) * z ^ m) *
            ((Nat.choose r l : ℝ) * ((j : ℝ) - m * Real.log z) ^ l / ((r - l : ℕ) + 1 : ℝ))
            = (Nat.choose r l : ℝ) *
                (ϰ (Real.exp (-j) * z ^ m) * ((j : ℝ) - m * Real.log z) ^ l) /
                ((r - l : ℕ) + 1 : ℝ) := by ring
        _ ≤ (Nat.choose r l : ℝ) * discreteAlgMoment ϰ l (z ^ m) / ((r - l : ℕ) + 1 : ℝ) := by
              gcongr
    linarith [hrem_bound j]
  have hsup_num : sSup (range fun j : ℤ ↦ ϰ (Real.exp (-j) * z ^ m) *
      (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v))) ≤
      discreteAlgMoment ϰ 0 (z ^ m) * h z + M_main + C_rem :=
    csSup_le (range_nonempty _) (forall_mem_range.mpr hterm_j)
  have hquot : maxProdKantorovich ϰ h m z ≤
      h z + (M_main + C_rem) / discreteAlgMoment ϰ 0 (z ^ m) := by
    rw [maxProdKantorovich_eq, ← discreteAlgMoment_zero]
    have hdiv := div_le_div_of_nonneg_right hsup_num hA0_pos.le
    rw [add_assoc, add_div, mul_div_cancel_left₀ _ hA0_pos.ne'] at hdiv
    exact hdiv
  have hmul_m : m * (maxProdKantorovich ϰ h m z - h z) ≤
      (m * M_main + m * C_rem) / discreteAlgMoment ϰ 0 (z ^ m) := by
    have h1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hquot) hm_pos.le
    refine h1.trans_eq ?_; ring
  have hm_M : m * M_main = ∑ r ∈ Finset.Icc 1 n,
      ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ (r - 1))) *
        ∑ l ∈ Finset.range (r + 1),
          (Nat.choose r l : ℝ) * discreteAlgMoment ϰ l (z ^ m) /
            ((r - l : ℕ) + 1 : ℝ)) := by
    dsimp only [M_main]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr1
    rw [Nat.add_sub_cancel, pow_succ']; field_simp [hm_pos.ne']
  have hm_C : (m * C_rem) / discreteAlgMoment ϰ 0 (z ^ m) =
      (2 ^ (n + 5) / (discreteAlgMoment ϰ 0 (z ^ m) * m ^ (n - 1 : ℤ) * (Nat.factorial n : ℝ))) *
        (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) *
        (discreteAbsMoment ϰ 0 / ((n : ℝ) + 1) +
          2 ^ 5 * discreteAbsMoment ϰ 0 / ((n : ℝ) + 6) +
          discreteAbsMoment ϰ n +
          2 ^ 5 * discreteAbsMoment ϰ (n + 5 : ℕ)) := by
    dsimp only [C_rem]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [hsub, zpow_natCast, pow_succ']; field_simp [hm_pos.ne', hA0_pos.ne']; ring
  rw [add_div, hm_M, hm_C] at hmul_m
  rw [one_div_mul_eq_div]
  linarith

/-- Linear discrete algebraic moment `𝓐^{lin}_k(ϰ, s) = ∑'_{j ∈ ℤ} ϰ(e^{-j} s) (j - log s)^k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearAlgMoment (ϰ : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑' j : ℤ, ϰ (Real.exp (-j) * s) * ((j : ℝ) - Real.log s) ^ k

/-- Linear discrete absolute moment
`m^{lin}_k(ϰ, s) = ∑'_{j ∈ ℤ} |ϰ(e^{-j} s)| * |j - log s|^k`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearAbsMoment (ϰ : ℝ → ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  ∑' j : ℤ, |ϰ (Real.exp (-j) * s)| * |(j : ℝ) - Real.log s| ^ k

/-- **Theorem 3.4 (Two-sided quantitative Voronovskaja theorem for the linear Kantorovich series)**:
For `n ≥ 1`, `h ∈ C^n(ℝ₊)` with `θ^n h ∈ 𝓑^w(ℝ₊)`, and `ϰ ≥ 0` satisfying `(ϰ₁)` for
`κ = n + 5` with `linearAlgMoment ϰ 0 (z^m) = 1` and summable moment series, the two-sided
quantitative Voronovskaja inequality holds for `linearKantorovich ϰ h m z` (`1 ≤ m`, `z > 0`). -/
theorem voronovskaja_linearKantorovich {ϰ h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hϰ_nn : ∀ u > 0, 0 ≤ ϰ u)
    (hh_diff : ContDiffOn ℝ n h (Ioi 0))
    (hhn_wb : IsWeightedBounded (eulerHomogOp^[n] h))
    {m z : ℝ} (hm : 1 ≤ m) (hz : 0 < z)
    (hA0_one : linearAlgMoment ϰ 0 (z ^ m) = 1)
    (hsumm : ∀ k ≤ n, Summable fun j : ℤ ↦
      ϰ (Real.exp (-j) * z ^ m) * ((j : ℝ) - m * Real.log z) ^ k)
    (hsumm_abs : ∀ k ≤ n + 5, Summable fun j : ℤ ↦
      |ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ k)
    (hsumm_rem : Summable fun j : ℤ ↦
      ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, mellinTaylorRemainder h n z (Real.exp v))) :
    |m * (linearKantorovich ϰ h m z - h z) -
      ∑ r ∈ Finset.Icc 1 n,
        ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ (r - 1))) *
          ∑ l ∈ Finset.range (r + 1),
            (Nat.choose r l : ℝ) * linearAlgMoment ϰ l (z ^ m) /
              ((r - l : ℕ) + 1 : ℝ))| ≤
      (2 ^ (n + 5) / (m ^ (n - 1 : ℤ) * (Nat.factorial n : ℝ))) *
        (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) *
        (linearAbsMoment ϰ 0 (z ^ m) / ((n : ℝ) + 1) +
          2 ^ 5 * linearAbsMoment ϰ 0 (z ^ m) / ((n : ℝ) + 6) +
          linearAbsMoment ϰ n (z ^ m) +
          2 ^ 5 * linearAbsMoment ϰ (n + 5) (z ^ m)) := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hρ_pos : 0 < 1 / m := one_div_pos.mpr hm_pos
  have hρ_le1 : 1 / m ≤ 1 := div_le_one_of_le₀ hm hm_pos.le
  have hzm : 0 < z ^ m := Real.rpow_pos_of_pos hz m
  have hlog_zm : Real.log (z ^ m) = m * Real.log z := Real.log_rpow hz m
  have hsplit_v : ∀ v : ℝ, h (Real.exp v) = h z +
      (∑ r ∈ Finset.Icc 1 n,
        (eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) * (v - Real.log z) ^ r) +
      mellinTaylorRemainder h n z (Real.exp v) := fun v ↦ by
    have hmt := add_mellinTaylorRemainder_eq h n z (Real.exp v)
    rw [mellinTaylorPoly_apply, Real.log_exp] at hmt
    have hrange : ∑ r ∈ Finset.range (n + 1),
        (eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) * (v - Real.log z) ^ r =
        h z + ∑ r ∈ Finset.Icc 1 n,
          (eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) * (v - Real.log z) ^ r := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n),
        show Finset.Ico 1 (n + 1) = Finset.Icc 1 n by ext x; simp]
      simp
    linarith
  have hint_eq : ∀ j : ℤ,
      ϰ (Real.exp (-j) * z ^ m) *
        (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, h (Real.exp v)) =
      (ϰ (Real.exp (-j) * z ^ m) * ((j : ℝ) - m * Real.log z) ^ 0) * h z +
        (∑ r ∈ Finset.Icc 1 n, ∑ l ∈ Finset.range (r + 1),
          ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ r)) *
            (Nat.choose r l : ℝ) / ((r - l : ℕ) + 1 : ℝ)) *
            (ϰ (Real.exp (-j) * z ^ m) * ((j : ℝ) - m * Real.log z) ^ l)) +
        ϰ (Real.exp (-j) * z ^ m) *
          (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m,
            mellinTaylorRemainder h n z (Real.exp v)) := fun j ↦ by
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ h z) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) := intervalIntegrable_const
    have hint_s : IntervalIntegrable (fun v : ℝ ↦ ∑ r ∈ Finset.Icc 1 n,
        (eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)) * (v - Real.log z) ^ r) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_r : IntervalIntegrable (fun v : ℝ ↦ mellinTaylorRemainder h n z (Real.exp v))
        volume ((j : ℝ) / m) (((j : ℝ) + 1) / m) := by
      have hh_cont : Continuous (fun v : ℝ ↦ h (Real.exp v)) :=
        (hh_diff.continuousOn).comp_continuous Real.continuous_exp Real.exp_pos
      have hp_cont : Continuous (fun v : ℝ ↦ mellinTaylorPoly h n z (Real.exp v)) := by
        simp_rw [mellinTaylorPoly_apply, Real.log_exp]; fun_prop
      exact (hh_cont.sub hp_cont).intervalIntegrable _ _
    simp_rw [hsplit_v]
    rw [intervalIntegral.integral_add (hint_c.add hint_s) hint_r,
      intervalIntegral.integral_add hint_c hint_s,
      intervalIntegral.integral_const, smul_eq_mul,
      show ((j : ℝ) + 1) / m - (j : ℝ) / m = 1 / m by ring,
      intervalIntegral.integral_finsetSum fun r _ ↦
        (by fun_prop : Continuous _).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul]
    rw [mul_add, mul_add, mul_add m, Finset.mul_sum]
    have hc_eq : m * (1 / m * h z) = h z := by field_simp [hm_pos.ne']
    rw [hc_eq, pow_zero, mul_one, mul_add, Finset.mul_sum,
      add_right_cancel_iff, add_left_cancel_iff]
    refine Finset.sum_congr (M := ℝ) rfl fun r _ ↦ ?_
    rw [mul_left_comm m (eulerHomogOp^[r] h z / (Nat.factorial r : ℝ)),
      kantorovich_binomial_integral hm_pos z j r, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ by ring
  let f0 : ℤ → ℝ := fun j ↦ (ϰ (Real.exp (-j) * z ^ m) * ((j : ℝ) - m * Real.log z) ^ 0) * h z
  let f1 : ℤ → ℝ := fun j ↦ ∑ r ∈ Finset.Icc 1 n, ∑ l ∈ Finset.range (r + 1),
    ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ r)) *
      (Nat.choose r l : ℝ) / ((r - l : ℕ) + 1 : ℝ)) *
      (ϰ (Real.exp (-j) * z ^ m) * ((j : ℝ) - m * Real.log z) ^ l)
  let f2 : ℤ → ℝ := fun j ↦ ϰ (Real.exp (-j) * z ^ m) *
    (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, mellinTaylorRemainder h n z (Real.exp v))
  have hf0_summ : Summable f0 := Summable.mul_right (h z) (hsumm 0 (Nat.zero_le n))
  have hf1_summ : Summable f1 := by
    refine summable_sum fun r hr ↦ summable_sum fun l hl ↦ ?_
    have hl_le : l ≤ n :=
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans (Finset.mem_Icc.mp hr).2
    exact Summable.mul_left _ (hsumm l hl_le)
  have hlin_eq : linearKantorovich ϰ h m z =
      (∑' j : ℤ, f0 j) + (∑' j : ℤ, f1 j) + (∑' j : ℤ, f2 j) := by
    rw [linearKantorovich_def]
    simp_rw [hint_eq]
    rw [Summable.tsum_add (hf0_summ.add hf1_summ) hsumm_rem, Summable.tsum_add hf0_summ hf1_summ]
  have hf0_tsum : ∑' j : ℤ, f0 j = h z := by
    dsimp only [f0]
    rw [tsum_mul_right]
    have h0' : (∑' j : ℤ, ϰ (Real.exp (-j) * z ^ m) * ((j : ℝ) - m * Real.log z) ^ 0) = 1 := by
      simpa [linearAlgMoment, hlog_zm] using hA0_one
    rw [h0', one_mul]
  have hf1_tsum : ∑' j : ℤ, f1 j = ∑ r ∈ Finset.Icc 1 n,
      ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ r)) *
        ∑ l ∈ Finset.range (r + 1),
          (Nat.choose r l : ℝ) * linearAlgMoment ϰ l (z ^ m) / ((r - l : ℕ) + 1 : ℝ)) := by
    dsimp only [f1]
    rw [Summable.tsum_finsetSum fun r hr ↦ summable_sum fun l hl ↦
      Summable.mul_left _ (hsumm l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans
        (Finset.mem_Icc.mp hr).2))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Summable.tsum_finsetSum fun l hl ↦
      Summable.mul_left _ (hsumm l ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans
        (Finset.mem_Icc.mp hr).2)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [tsum_mul_left]
    dsimp only [linearAlgMoment]
    rw [hlog_zm]; ring
  have hdiff_eq : m * (linearKantorovich ϰ h m z - h z) -
      ∑ r ∈ Finset.Icc 1 n,
        ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ (r - 1))) *
          ∑ l ∈ Finset.range (r + 1),
            (Nat.choose r l : ℝ) * linearAlgMoment ϰ l (z ^ m) / ((r - l : ℕ) + 1 : ℝ)) =
      m * ∑' j : ℤ, f2 j := by
    rw [hlin_eq, hf0_tsum, hf1_tsum]
    have hm_f1 : m * ∑ r ∈ Finset.Icc 1 n,
        ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ r)) *
          ∑ l ∈ Finset.range (r + 1),
            (Nat.choose r l : ℝ) * linearAlgMoment ϰ l (z ^ m) / ((r - l : ℕ) + 1 : ℝ)) =
        ∑ r ∈ Finset.Icc 1 n,
          ((eulerHomogOp^[r] h z / ((Nat.factorial r : ℝ) * m ^ (r - 1))) *
            ∑ l ∈ Finset.range (r + 1),
              (Nat.choose r l : ℝ) * linearAlgMoment ϰ l (z ^ m) / ((r - l : ℕ) + 1 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hr).1
      rw [Nat.add_sub_cancel, pow_succ']; field_simp [hm_pos.ne']
    linarith
  rw [hdiff_eq, abs_mul, abs_of_pos hm_pos]
  let C_pre : ℝ := (2 ^ (n + 5) / (m ^ n * (Nat.factorial n : ℝ))) *
    (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m)
  let g_dom : ℤ → ℝ := fun j ↦ C_pre *
    (|ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 1) +
      2 ^ 5 * |ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 6) +
      |ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ n +
      2 ^ 5 * (|ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ (n + 5)))
  have hab : ∀ j : ℤ, (j : ℝ) / m ≤ ((j : ℝ) + 1) / m := fun j ↦
    div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have h16 : 16 * (1 + (1 / m) ^ 2) ^ 2 ≤ 64 := by
    have hsq : (1 / m) ^ 2 ≤ 1 :=
      (pow_le_pow_left₀ hρ_pos.le hρ_le1 2).trans_eq (one_pow 2)
    nlinarith
  have hw_nn : 0 ≤ weightedLogModulus (eulerHomogOp^[n] h) (1 / m) :=
    weightedLogModulus_nonneg (eulerHomogOp^[n] h) hρ_pos.le
  have hC_osc : 0 ≤ 64 * (1 + Real.log z ^ 2) *
      weightedLogModulus (eulerHomogOp^[n] h) (1 / m) := by
    positivity
  have hf2_abs : ∀ j : ℤ, |f2 j| ≤ g_dom j := fun j ↦ by
    dsimp only [f2, g_dom, C_pre]
    have hϰ_j_nn : 0 ≤ ϰ (Real.exp (-j) * z ^ m) := hϰ_nn _ (mul_pos (Real.exp_pos _) hzm)
    rw [abs_mul, abs_of_nonneg hϰ_j_nn, abs_mul, abs_of_pos hm_pos]
    have hrem_v : ∀ v : ℝ, |mellinTaylorRemainder h n z (Real.exp v)| ≤
        (64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
          (Nat.factorial n : ℝ)) *
          (|v - Real.log z| ^ n + |v - Real.log z| ^ (n + 5) / (1 / m) ^ 5) := fun v ↦
      abs_mellinTaylorRemainder_exp_le_of_osc_bound hn hh_diff v hz hρ_pos hC_osc fun ϑ hϑ _ ↦ by
        have hb := abs_sub_le_weightedLogModulus hhn_wb hϑ hz hρ_pos
        calc
          |eulerHomogOp^[n] h ϑ - eulerHomogOp^[n] h z|
              ≤ 16 * (1 + (1 / m) ^ 2) ^ 2 * (1 + Real.log z ^ 2) *
                  (1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5) *
                  weightedLogModulus (eulerHomogOp^[n] h) (1 / m) := hb
          _ ≤ 64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) *
                (1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5) := by
              have h1 := mul_le_mul_of_nonneg_right h16 (by positivity : 0 ≤ 1 + Real.log z ^ 2)
              have h2 := mul_le_mul_of_nonneg_right h1
                (by positivity : 0 ≤ 1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5)
              have h3 := mul_le_mul_of_nonneg_right h2 hw_nn
              linarith [show 64 * (1 + Real.log z ^ 2) *
                (1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5) *
                weightedLogModulus (eulerHomogOp^[n] h) (1 / m) =
                64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) *
                (1 + |Real.log ϑ - Real.log z| ^ 5 / (1 / m) ^ 5) by ring]
    have hint_rem : IntervalIntegrable (fun v : ℝ ↦ mellinTaylorRemainder h n z (Real.exp v))
        volume ((j : ℝ) / m) (((j : ℝ) + 1) / m) := by
      have hh_cont : Continuous (fun v : ℝ ↦ h (Real.exp v)) :=
        (hh_diff.continuousOn).comp_continuous Real.continuous_exp Real.exp_pos
      have hp_cont : Continuous (fun v : ℝ ↦ mellinTaylorPoly h n z (Real.exp v)) := by
        simp_rw [mellinTaylorPoly_apply, Real.log_exp]; fun_prop
      exact (hh_cont.sub hp_cont).intervalIntegrable _ _
    have hint_p1 : IntervalIntegrable (fun v : ℝ ↦ |v - Real.log z| ^ n) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hint_p2 : IntervalIntegrable (fun v : ℝ ↦ |v - Real.log z| ^ (n + 5) / (1 / m) ^ 5) volume
        ((j : ℝ) / m) (((j : ℝ) + 1) / m) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hm1 := (intervalIntegral.abs_integral_le_integral_abs (hab j)).trans
      (intervalIntegral.integral_mono_on (hab j) hint_rem.norm
        ((hint_p1.add hint_p2).const_mul _) fun v _ ↦ hrem_v v)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint_p1 hint_p2,
      intervalIntegral.integral_div] at hm1
    have hkn := kantorovich_abs_pow_integral_le hm_pos z j hn
    have hkn5 := kantorovich_abs_pow_integral_le hm_pos z j (by omega : 1 ≤ n + 5)
    have hdiv5 : m * ((∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ (n + 5)) /
        (1 / m) ^ 5) =
        m ^ 5 * (m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ (n + 5)) := by
      field_simp [hm_pos.ne']
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hint_le : m *
        |∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, mellinTaylorRemainder h n z (Real.exp v)| ≤
        (64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
          (Nat.factorial n : ℝ)) *
          ((2 ^ (n - 1) / m ^ n) * (1 / ((n : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ n) +
            m ^ 5 * ((2 ^ (n + 5 - 1) / m ^ (n + 5)) *
              (1 / (((n + 5 : ℕ) : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ (n + 5)))) := by
      calc
        m * |∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, mellinTaylorRemainder h n z (Real.exp v)|
            ≤ m * ((64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
                (Nat.factorial n : ℝ)) *
                ((∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ n) +
                  (∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ (n + 5)) /
                    (1 / m) ^ 5)) :=
              mul_le_mul_of_nonneg_left hm1 hm_pos.le
        _ = (64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
                (Nat.factorial n : ℝ)) *
                ((m * ∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ n) +
                  m * ((∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, |v - Real.log z| ^ (n + 5)) /
                    (1 / m) ^ 5)) := by ring
        _ ≤ _ := by rw [hdiv5]; gcongr
    calc
      ϰ (Real.exp (-j) * z ^ m) *
          (m * |∫ v in (j : ℝ) / m..((j : ℝ) + 1) / m, mellinTaylorRemainder h n z (Real.exp v)|)
          ≤ ϰ (Real.exp (-j) * z ^ m) *
              ((64 * (1 + Real.log z ^ 2) * weightedLogModulus (eulerHomogOp^[n] h) (1 / m) /
                (Nat.factorial n : ℝ)) *
                ((2 ^ (n - 1) / m ^ n) * (1 / ((n : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ n) +
                  m ^ 5 * ((2 ^ (n + 5 - 1) / m ^ (n + 5)) *
                    (1 / (((n + 5 : ℕ) : ℝ) + 1) + |(j : ℝ) - m * Real.log z| ^ (n + 5))))) :=
            mul_le_mul_of_nonneg_left hint_le hϰ_j_nn
      _ = _ := by
            have h2n : (2 : ℝ) ^ (n - 1) = 2 ^ n / 2 := by
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
              rw [Nat.add_sub_cancel, pow_succ]; ring
            have h2n5 : (2 : ℝ) ^ (n + 5 - 1) = 2 ^ n * 16 := by
              have hsub5 : n + 5 - 1 = n + 4 := by omega
              rw [hsub5, pow_add]; norm_num
            have hpow2 : (2 : ℝ) ^ (n + 5) = 2 ^ n * 32 := by rw [pow_add]; norm_num
            have hcast5 : (((n + 5 : ℕ) : ℝ) + 1) = (n : ℝ) + 6 := by push_cast; ring
            rw [h2n, h2n5, hcast5, hpow2, pow_add m n 5]
            field_simp [hm_pos.ne', hfac_pos.ne']
            ring
  have hs0 : Summable fun j : ℤ ↦ |ϰ (Real.exp (-j) * z ^ m)| := by
    simpa using hsumm_abs 0 (Nat.zero_le (n + 5))
  have hsn : Summable fun j : ℤ ↦ |ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ n :=
    hsumm_abs n (Nat.le_add_right n 5)
  have hsn5 : Summable fun j : ℤ ↦
      |ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ (n + 5) :=
    hsumm_abs (n + 5) le_rfl
  have hs_t1 : Summable fun j : ℤ ↦ |ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 1) :=
    Summable.div_const hs0 ((n : ℝ) + 1)
  have hs_t2 : Summable fun j : ℤ ↦
      (2 ^ 5 : ℝ) * |ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 6) :=
    Summable.div_const (Summable.mul_left (2 ^ 5 : ℝ) hs0) ((n : ℝ) + 6)
  have hs_t4 : Summable fun j : ℤ ↦
      (2 ^ 5 : ℝ) * (|ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ (n + 5)) :=
    Summable.mul_left (2 ^ 5 : ℝ) hsn5
  have hs_t12 : Summable fun j : ℤ ↦
      |ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 1) +
        (2 ^ 5 : ℝ) * |ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 6) :=
    hs_t1.add hs_t2
  have hs_t123 : Summable fun j : ℤ ↦
      |ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 1) +
        (2 ^ 5 : ℝ) * |ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 6) +
        |ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ n :=
    hs_t12.add hsn
  have hs_all : Summable fun j : ℤ ↦
      |ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 1) +
        (2 ^ 5 : ℝ) * |ϰ (Real.exp (-j) * z ^ m)| / ((n : ℝ) + 6) +
        |ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ n +
        (2 ^ 5 : ℝ) * (|ϰ (Real.exp (-j) * z ^ m)| * |(j : ℝ) - m * Real.log z| ^ (n + 5)) :=
    hs_t123.add hs_t4
  have hg_summ : Summable g_dom := by
    dsimp only [g_dom]
    exact Summable.mul_left C_pre hs_all
  have habs_tsum : |∑' j : ℤ, f2 j| ≤ ∑' j : ℤ, g_dom j := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsumm_rem.norm).trans ?_
    simp_rw [Real.norm_eq_abs]
    exact Summable.tsum_le_tsum hf2_abs hsumm_rem.abs hg_summ
  have hg_tsum : ∑' j : ℤ, g_dom j = C_pre *
      (linearAbsMoment ϰ 0 (z ^ m) / ((n : ℝ) + 1) +
        2 ^ 5 * linearAbsMoment ϰ 0 (z ^ m) / ((n : ℝ) + 6) +
        linearAbsMoment ϰ n (z ^ m) +
        2 ^ 5 * linearAbsMoment ϰ (n + 5) (z ^ m)) := by
    dsimp only [g_dom, linearAbsMoment]
    rw [tsum_mul_left,
      Summable.tsum_add hs_t123 hs_t4,
      Summable.tsum_add hs_t12 hsn,
      Summable.tsum_add hs_t1 hs_t2,
      tsum_div_const, tsum_div_const, tsum_mul_left, tsum_mul_left]
    simp [hlog_zm]
  calc
    m * |∑' j : ℤ, f2 j| ≤ m * (∑' j : ℤ, g_dom j) :=
      mul_le_mul_of_nonneg_left habs_tsum hm_pos.le
    _ = _ := by
      rw [hg_tsum]; dsimp only [C_pre]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
      rw [hsub, zpow_natCast, pow_succ']; field_simp [hm_pos.ne']; ring

end Papers.arxiv_2504_19668
