module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Camilo Barreto, Melissa Beerbower, Jennifer
   Elder, Pamela E. Harris, Lucy Martinez, José L. Ramírez, Samuel Ramírez, Grant Shirley,
   Julio C. Vásquez, "Lucky Cars in Fubini Rankings and Unit Fubini Rankings",
   arXiv:2510.27574, https://arxiv.org/abs/2510.27574. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial Sums, Recurrences, Asymptotics, and EGFs for Unit Fubini Rankings

This module formalizes the pure sum, recurrence, asymptotic, and exponential generating function
identities of `arXiv:2510.27574` (*Lucky Cars in Fubini Rankings and Unit Fubini Rankings*)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `sum_choose_sub_mul_pow_eq`, `sum_choose_sub_mul_pow_eq_real`,
  `sum_choose_sub_mul_pow_q_eq_real` (`prop:general polys`,
  `cor:lucky poly for unit fubini ranking`).
* `sum_two_pow_choose_rec`, `sum_two_pow_choose_eq`, `sum_two_pow_mul_choose_rec`,
  `sum_two_pow_mul_choose_eq`, `sum_two_pow_mul_choose_zeilberger`,
  `sum_two_pow_mul_choose_div_eq`, `tendsto_sum_two_pow_mul_choose_div`
  (`teor: exp number for ufp`).
* `sum_choose_sub_eq_fib`, `sum_mul_choose_sub_eq_fib`,
  `isEquivalent_sum_mul_choose_sub_div_fib`, `sum_choose_sub_mul_pow_eq_lucpol`,
  `hasSum_choose_sub_mul_pow_div_factorial_complex`, `hasSum_choose_sub_mul_pow_div_factorial`,
  `hasSum_fib_succ_div_factorial` (`lucpolsec3`, `corosec3b`, `EGFWUFR`, `EGFWUFRcoro`).
-/

public section

namespace Papers.arxiv_2510_27574

open Finset Filter
open scoped Asymptotics Topology

private lemma nat_two_step_induction {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (hstep : ∀ n, P n → P (n + 1) → P (n + 2)) : ∀ n, P n := fun n ↦ by
  have hpair : ∀ k, P k ∧ P (k + 1) := fun k ↦ by
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih => exact ⟨ih.2, hstep k ih.1 ih.2⟩
  exact (hpair n).1

private lemma linear_rec_two_step_eq {K : Type*} [Field K] {c d s r1 r2 : K} {S : ℕ → K}
    (hs0 : s ≠ 0) (h0 : S 0 = 1) (h1 : S 1 = r1 + r2) (hdiff : r1 - r2 = s)
    (hrec : ∀ n, S (n + 2) = c * S (n + 1) + d * S n)
    (hr1 : r1 ^ 2 = c * r1 + d) (hr2 : r2 ^ 2 = c * r2 + d) (n : ℕ) :
    S n = (r1 ^ (n + 1) - r2 ^ (n + 1)) / s := by
  induction n using nat_two_step_induction with
  | h0 => rw [h0, zero_add, pow_one, pow_one, hdiff, div_self hs0]
  | h1 =>
    rw [h1, show (1 : ℕ) + 1 = 2 by rfl]
    have hsq : r1 ^ 2 - r2 ^ 2 = (r1 - r2) * (r1 + r2) := by ring
    rw [hsq, hdiff, mul_div_cancel_left₀ _ hs0]
  | hstep m ihm0 ihm1 =>
    rw [hrec m, ihm1, ihm0]
    have hp1 : r1 ^ (m + 3) = c * r1 ^ (m + 2) + d * r1 ^ (m + 1) := by
      calc r1 ^ (m + 3) = r1 ^ (m + 1) * r1 ^ 2 := by ring
        _ = r1 ^ (m + 1) * (c * r1 + d) := by rw [hr1]
        _ = c * r1 ^ (m + 2) + d * r1 ^ (m + 1) := by ring
    have hp2 : r2 ^ (m + 3) = c * r2 ^ (m + 2) + d * r2 ^ (m + 1) := by
      calc r2 ^ (m + 3) = r2 ^ (m + 1) * r2 ^ 2 := by ring
        _ = r2 ^ (m + 1) * (c * r2 + d) := by rw [hr2]
        _ = c * r2 ^ (m + 2) + d * r2 ^ (m + 1) := by ring
    rw [show m + 2 + 1 = m + 3 by rfl, hp1, hp2]
    ring

private lemma isEquivalent_exp_lin_div {f g L : ℕ → ℝ} {a b c₁ c₂ p₁ q₁ p₂ q₂ α β : ℝ}
    (ha : 0 < a) (hba : |b / a| < 1) (hc1 : c₁ ≠ 0) (hα : α ≠ 0) (hmatch : p₁ = c₁ * α)
    (hf : ∀ n : ℕ, f n = c₁ * a ^ n + c₂ * b ^ n)
    (hg : ∀ n : ℕ, g n = (p₁ * (n : ℝ) + q₁) * a ^ n + (p₂ * (n : ℝ) + q₂) * b ^ n)
    (hL : ∀ n : ℕ, L n = α * (n : ℝ) + β) :
    (fun n : ℕ ↦ g n / f n) ~[atTop] L := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  have hpow : Tendsto (fun n : ℕ ↦ (b / a) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hba
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hf_lim : Tendsto (fun n : ℕ ↦ f n / a ^ n) atTop (𝓝 c₁) := by
    have heq : ∀ n : ℕ, f n / a ^ n = c₁ + c₂ * (b / a) ^ n := fun n ↦ by
      have ha0 : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
      rw [hf n, div_pow]; field_simp
    simpa [heq] using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  have hL_lim : Tendsto (fun n : ℕ ↦ L n / (n : ℝ)) atTop (𝓝 α) := by
    have hev : (fun n : ℕ ↦ L n / (n : ℝ)) =ᶠ[atTop] fun n : ℕ ↦ α + β * (n : ℝ)⁻¹ :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only
        rw [hL n]; field_simp⟩
    exact Tendsto.congr' hev.symm
      (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
  have hg_lim : Tendsto (fun n : ℕ ↦ g n / ((n : ℝ) * a ^ n)) atTop (𝓝 p₁) := by
    have hev : (fun n : ℕ ↦ g n / ((n : ℝ) * a ^ n)) =ᶠ[atTop]
        fun n : ℕ ↦ (p₁ + q₁ * (n : ℝ)⁻¹) + (p₂ + q₂ * (n : ℝ)⁻¹) * (b / a) ^ n :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have ha0 : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
        dsimp only
        rw [hg n, div_pow]; field_simp⟩
    refine Tendsto.congr' hev.symm ?_
    have h1 : Tendsto (fun n : ℕ ↦ p₁ + q₁ * (n : ℝ)⁻¹) atTop (𝓝 p₁) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
    have h2 : Tendsto (fun n : ℕ ↦ (p₂ + q₂ * (n : ℝ)⁻¹) * (b / a) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).mul hpow
    simpa using h1.add h2
  have hfnz : ∀ᶠ n : ℕ in atTop, f n ≠ 0 :=
    (hf_lim.eventually_ne hc1).mono fun n hn h ↦ hn (by simp [h])
  have hLnz : ∀ᶠ n : ℕ in atTop, L n ≠ 0 :=
    (hL_lim.eventually_ne hα).mono fun n hn h ↦ hn (by simp [h])
  have heq : (fun n : ℕ ↦ (g n / f n) / L n) =ᶠ[atTop]
      fun n : ℕ ↦ (g n / ((n : ℝ) * a ^ n)) / ((f n / a ^ n) * (L n / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1, hfnz, hLnz] with n hn hfn hLn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have ha0 : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
    field_simp
  refine Tendsto.congr' heq.symm ?_
  have hp1_ne : p₁ ≠ 0 := by rw [hmatch]; exact mul_ne_zero hc1 hα
  have hdiv := hg_lim.div (hf_lim.mul hL_lim) (mul_ne_zero hc1 hα)
  rw [← hmatch, div_self hp1_ne] at hdiv
  exact hdiv

/-! ### 1. General binomial sums and quadratic closed forms -/

section GeneralBinomialSums

/-- Reindexing a reflected binomial sum from `k.choose (n - k)` to `(n - k).choose k`. -/
theorem sum_choose_sub_reflect {R : Type*} [CommSemiring R] (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k.choose (n - k) : R) * a k =
      ∑ k ∈ Finset.range (n + 1), ((n - k).choose k : R) * a (n - k) := by
  rw [← Finset.sum_range_reflect (fun k ↦ ((n - k).choose k : R) * a (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, Nat.sub_sub_self hle]

/-- Truncating `∑ k ∈ Finset.range (n + 1), a k * ((n - k).choose k : R)` to
`Finset.range (n / 2 + 1)`. -/
theorem sum_choose_sub_range_eq_div_two {R : Type*} [Semiring R] (a : ℕ → R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), a k * ((n - k).choose k : R) =
      ∑ k ∈ Finset.range (n / 2 + 1), a k * ((n - k).choose k : R) := by
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hkn ↦ ?_
  have hk_lt : n / 2 + 1 ≤ k := by simpa [Finset.mem_range] using hkn
  simp [Nat.choose_eq_zero_of_lt (by omega : n - k < k)]

private lemma sum_choose_sub_mul_pow_range_rec {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 3), x ^ k * ((n + 2 - k).choose k : R) =
      (∑ k ∈ Finset.range (n + 2), x ^ k * ((n + 1 - k).choose k : R)) +
        x * ∑ k ∈ Finset.range (n + 1), x ^ k * ((n - k).choose k : R) := by
  rw [Finset.sum_range_succ' (fun k ↦ x ^ k * ((n + 2 - k).choose k : R)) (n + 2)]
  rw [Finset.sum_range_succ' (fun k ↦ x ^ k * ((n + 1 - k).choose k : R)) (n + 1)]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [Finset.sum_range_succ
    (fun k ↦ x ^ (k + 1) * ((n + 2 - (k + 1)).choose (k + 1) : R)) (n + 1)]
  have hlast : n + 2 - (n + 1 + 1) = 0 := by omega
  rw [hlast, Nat.choose_zero_succ, Nat.cast_zero, mul_zero, add_zero, add_right_comm _ (1 : R)]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
  have h2 : n + 1 - (k + 1) = n - k := by omega
  rw [h1, h2, Nat.choose_succ_succ (n - k) k, Nat.cast_add, pow_succ']
  ring

/-- Two-step recurrence for `∑ k ∈ Finset.range (n / 2 + 1), x ^ k * ((n - k).choose k : R)`. -/
theorem sum_choose_sub_mul_pow_rec {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    ∑ k ∈ Finset.range ((n + 2) / 2 + 1), x ^ k * ((n + 2 - k).choose k : R) =
      (∑ k ∈ Finset.range ((n + 1) / 2 + 1), x ^ k * ((n + 1 - k).choose k : R)) +
        x * ∑ k ∈ Finset.range (n / 2 + 1), x ^ k * ((n - k).choose k : R) := by
  simp only [← sum_choose_sub_range_eq_div_two]
  exact sum_choose_sub_mul_pow_range_rec x n

/-- Closed-form evaluation of `∑ k ≤ ⌊n / 2⌋, x ^ k * C(n - k, k)` over any characteristic-zero
field `K` given `s ≠ 0` with `s ^ 2 = 1 + 4 * x`. -/
theorem sum_choose_sub_mul_pow_eq {K : Type*} [Field K] [CharZero K] (n : ℕ) {x s : K}
    (hs0 : s ≠ 0) (hs : s ^ 2 = 1 + 4 * x) :
    ∑ k ∈ Finset.range (n / 2 + 1), x ^ k * ((n - k).choose k : K) =
      (((1 + s) / 2) ^ (n + 1) - ((1 - s) / 2) ^ (n + 1)) / s := by
  let S : ℕ → K := fun m ↦ ∑ k ∈ Finset.range (m / 2 + 1), x ^ k * ((m - k).choose k : K)
  have h4 : (4 : K) ≠ 0 := by norm_num
  have h0 : S 0 = 1 := by simp [S]
  have h1 : S 1 = (1 + s) / 2 + (1 - s) / 2 := by
    simp only [S, show (1 : ℕ) / 2 + 1 = 1 by decide, Finset.range_one, Finset.sum_singleton,
      pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    field_simp; ring
  have hr1 : ((1 + s) / 2) ^ 2 = 1 * ((1 + s) / 2) + x := by
    field_simp; linear_combination hs
  have hr2 : ((1 - s) / 2) ^ 2 = 1 * ((1 - s) / 2) + x := by
    field_simp; linear_combination hs
  exact linear_rec_two_step_eq (c := 1) (d := x) (s := s) (r1 := (1 + s) / 2)
    (r2 := (1 - s) / 2) hs0 h0 h1 (by field_simp; ring)
    (fun m ↦ by simpa only [S, one_mul] using sum_choose_sub_mul_pow_rec x m) hr1 hr2 n

/-- Real specialization of `sum_choose_sub_mul_pow_eq` when `0 < 1 + 4 * x`. -/
theorem sum_choose_sub_mul_pow_eq_real (n : ℕ) {x : ℝ} (hx : 0 < 1 + 4 * x) :
    ∑ k ∈ Finset.range (n / 2 + 1), x ^ k * ((n - k).choose k : ℝ) =
      (((1 + Real.sqrt (1 + 4 * x)) / 2) ^ (n + 1) -
        ((1 - Real.sqrt (1 + 4 * x)) / 2) ^ (n + 1)) / Real.sqrt (1 + 4 * x) :=
  sum_choose_sub_mul_pow_eq n (Real.sqrt_pos.mpr hx).ne' (Real.sq_sqrt hx.le)

/-- Closed form of the scaled unit-Fubini binomial sum
`∑ k ≤ n, (C(k, n - k) / 2 ^ (n - k)) * q ^ k` for all `q : ℝ` with `0 < q * (q + 2)`. -/
theorem sum_choose_sub_mul_pow_q_eq_real {q : ℝ} (hq : 0 < q * (q + 2)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k.choose (n - k) : ℝ) / 2 ^ (n - k)) * q ^ k =
      ((q + Real.sqrt (q * (q + 2))) ^ (n + 1) -
        (q - Real.sqrt (q * (q + 2))) ^ (n + 1)) /
          (2 ^ (n + 1) * Real.sqrt (q * (q + 2))) := by
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, zero_mul] at hq; exact lt_irrefl 0 hq
  let r : ℝ := Real.sqrt (q * (q + 2))
  have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hr2 : r ^ 2 = q * (q + 2) := Real.sq_sqrt hq.le
  have hs0 : r / q ≠ 0 := div_ne_zero hr0 hq0
  have hs2 : (r / q) ^ 2 = 1 + 4 * (1 / (2 * q)) := by field_simp; rw [hr2]; ring
  have hrew :
      ∑ k ∈ Finset.range (n + 1), ((k.choose (n - k) : ℝ) / 2 ^ (n - k)) * q ^ k =
        q ^ n * ∑ j ∈ Finset.range (n / 2 + 1),
          (1 / (2 * q)) ^ j * ((n - j).choose j : ℝ) := by
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1), ((k.choose (n - k) : ℝ) / 2 ^ (n - k)) * q ^ k =
          ∑ k ∈ Finset.range (n + 1), (k.choose (n - k) : ℝ) * (q ^ k / 2 ^ (n - k)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum1, sum_choose_sub_reflect (fun k ↦ q ^ k / (2 : ℝ) ^ (n - k)) n]
    have hsum2 :
        ∑ k ∈ Finset.range (n + 1), ((n - k).choose k : ℝ) * (q ^ (n - k) / 2 ^ (n - (n - k))) =
          ∑ k ∈ Finset.range (n + 1),
            (q ^ n * (1 / (2 * q)) ^ k) * ((n - k).choose k : ℝ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : q ^ (n - k) = q ^ n / q ^ k := by
        rw [eq_div_iff (pow_ne_zero k hq0), ← pow_add, Nat.sub_add_cancel hkn]
      rw [Nat.sub_sub_self hkn, hpow, ← mul_one_div, div_pow, one_pow, mul_pow]
      field_simp
    rw [hsum2, sum_choose_sub_range_eq_div_two (fun k ↦ q ^ n * (1 / (2 * q)) ^ k) n,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, sum_choose_sub_mul_pow_eq n hs0 hs2]
  have h1s : (1 + r / q) / 2 = (q + r) / (2 * q) := by field_simp
  have h2s : (1 - r / q) / 2 = (q - r) / (2 * q) := by field_simp
  rw [h1s, h2s, div_pow, div_pow, mul_pow]
  have hqpow : q ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hq0
  have h2pow : (2 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
  field_simp; ring

end GeneralBinomialSums

/-! ### 2. Recurrences and closed forms for `q`-weighted binomial sums -/

section WeightedBinomialRecurrences

/-- Two-step recurrence for `P q n := ∑ k ≤ n, q ^ k * C(k, n - k)` over any `CommSemiring R`. -/
theorem sum_choose_mul_pow_rec {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 3), q ^ k * (k.choose (n + 2 - k) : R) =
      q * ((∑ k ∈ Finset.range (n + 2), q ^ k * (k.choose (n + 1 - k) : R)) +
        ∑ k ∈ Finset.range (n + 1), q ^ k * (k.choose (n - k) : R)) := by
  rw [Finset.sum_range_succ' (fun k ↦ q ^ k * (k.choose (n + 2 - k) : R)) (n + 2)]
  simp only [Nat.sub_zero, Nat.choose_zero_succ, Nat.cast_zero, mul_zero, add_zero]
  rw [Finset.sum_range_succ
    (fun k ↦ q ^ (k + 1) * ((k + 1).choose (n + 2 - (k + 1)) : R)) (n + 1)]
  have htopL : n + 2 - (n + 1 + 1) = 0 := by omega
  rw [htopL, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [Finset.sum_range_succ (fun k ↦ q ^ k * (k.choose (n + 1 - k) : R)) (n + 1),
    Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
  simp only [Finset.mul_sum, mul_add]
  have hmid :
      ∑ k ∈ Finset.range (n + 1), q ^ (k + 1) * ((k + 1).choose (n + 2 - (k + 1)) : R) =
        (∑ k ∈ Finset.range (n + 1), q * (q ^ k * (k.choose (n + 1 - k) : R))) +
          ∑ k ∈ Finset.range (n + 1), q * (q ^ k * (k.choose (n - k) : R)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
    have h2 : n + 1 - k = (n - k) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ k (n - k), Nat.cast_add, pow_succ']
    ring
  rw [hmid]; ring

/-- Two-step coupled recurrence for `Q q n := ∑ k ≤ n, q ^ k * k * C(k, n - k)` over any
`CommSemiring R`. -/
theorem sum_mul_choose_mul_pow_rec {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 3), q ^ k * (k : R) * (k.choose (n + 2 - k) : R) =
      q * ((∑ k ∈ Finset.range (n + 2), q ^ k * (k.choose (n + 1 - k) : R)) +
        (∑ k ∈ Finset.range (n + 1), q ^ k * (k.choose (n - k) : R)) +
        (∑ k ∈ Finset.range (n + 2), q ^ k * (k : R) * (k.choose (n + 1 - k) : R)) +
        ∑ k ∈ Finset.range (n + 1), q ^ k * (k : R) * (k.choose (n - k) : R)) := by
  rw [Finset.sum_range_succ' (fun k ↦ q ^ k * (k : R) * (k.choose (n + 2 - k) : R)) (n + 2)]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ
    (fun k ↦ q ^ (k + 1) * ((k + 1 : ℕ) : R) * ((k + 1).choose (n + 2 - (k + 1)) : R)) (n + 1)]
  have htopL : n + 2 - (n + 1 + 1) = 0 := by omega
  rw [htopL, Nat.choose_zero_right, Nat.cast_one, mul_one]
  rw [Finset.sum_range_succ (fun k ↦ q ^ k * (k.choose (n + 1 - k) : R)) (n + 1),
    Finset.sum_range_succ (fun k ↦ q ^ k * (k : R) * (k.choose (n + 1 - k) : R)) (n + 1),
    Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one, mul_one]
  simp only [Finset.mul_sum, mul_add]
  have hmid :
      ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) * ((k + 1 : ℕ) : R) * ((k + 1).choose (n + 2 - (k + 1)) : R) =
        (∑ k ∈ Finset.range (n + 1), q * (q ^ k * (k.choose (n + 1 - k) : R))) +
          (∑ k ∈ Finset.range (n + 1), q * (q ^ k * (k.choose (n - k) : R))) +
          (∑ k ∈ Finset.range (n + 1), q * (q ^ k * (k : R) * (k.choose (n + 1 - k) : R))) +
          ∑ k ∈ Finset.range (n + 1), q * (q ^ k * (k : R) * (k.choose (n - k) : R)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : n + 2 - (k + 1) = (n - k) + 1 := by omega
    have h2 : n + 1 - k = (n - k) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ k (n - k), Nat.cast_add]; push_cast; ring
  rw [hmid]; push_cast; ring

/-- Closed form of `∑ k ≤ n, C(k, n - k) * q ^ k` in terms of the roots `(q ± s) / 2` of
`λ ^ 2 - q * λ - q = 0` over any characteristic-zero field `K`. -/
theorem sum_choose_sub_mul_pow_eq_roots {K : Type*} [Field K] [CharZero K] {q s : K}
    (hs0 : s ≠ 0) (hs : s ^ 2 = q ^ 2 + 4 * q) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k.choose (n - k) : K) * q ^ k =
      (((q + s) / 2) ^ (n + 1) - ((q - s) / 2) ^ (n + 1)) / s := by
  let P : ℕ → K := fun m ↦ ∑ k ∈ Finset.range (m + 1), (k.choose (m - k) : K) * q ^ k
  have h4 : (4 : K) ≠ 0 := by norm_num
  have h0 : P 0 = 1 := by simp [P]
  have h1 : P 1 = (q + s) / 2 + (q - s) / 2 := by
    simp only [P, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
      Nat.choose_zero_succ, Nat.cast_zero, pow_zero, zero_mul, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one, pow_one, one_mul, zero_add]
    field_simp; ring
  have hr1 : ((q + s) / 2) ^ 2 = q * ((q + s) / 2) + q := by
    field_simp; linear_combination hs
  have hr2 : ((q - s) / 2) ^ 2 = q * ((q - s) / 2) + q := by
    field_simp; linear_combination hs
  have hrec : ∀ m, P (m + 2) = q * P (m + 1) + q * P m := fun m ↦ by
    have hcomm : ∀ t, P t = ∑ k ∈ Finset.range (t + 1), q ^ k * (k.choose (t - k) : K) :=
      fun t ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hcomm (m + 2), hcomm (m + 1), hcomm m, sum_choose_mul_pow_rec q m, mul_add]
  exact linear_rec_two_step_eq (c := q) (d := q) (s := s) (r1 := (q + s) / 2)
    (r2 := (q - s) / 2) hs0 h0 h1 (by field_simp; ring) hrec hr1 hr2 n

end WeightedBinomialRecurrences

/-! ### 3. Two-power binomial sums, Zeilberger recurrence, and asymptotics -/

section TwoPowerSums

/-- Two-step recurrence for `∑ k ≤ n, 2 ^ k * C(k, n - k)`. -/
theorem sum_two_pow_choose_rec (n : ℕ) :
    (∑ k ∈ Finset.range (n + 3), (2 : ℝ) ^ k * (k.choose (n + 2 - k) : ℝ)) =
      2 * (∑ k ∈ Finset.range (n + 2), (2 : ℝ) ^ k * (k.choose (n + 1 - k) : ℝ)) +
        2 * (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ)) := by
  rw [sum_choose_mul_pow_rec (2 : ℝ) n, mul_add]

/-- Closed form of `∑ k ≤ n, 2 ^ k * C(k, n - k)` for all `n : ℕ`. -/
theorem sum_two_pow_choose_eq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ)) =
      ((3 + Real.sqrt 3) * (1 + Real.sqrt 3) ^ n +
        (3 - Real.sqrt 3) * (1 - Real.sqrt 3) ^ n) / 6 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h := sum_choose_sub_mul_pow_eq_roots (K := ℝ) (q := 2) (s := 2 * Real.sqrt 3)
    (by positivity) (by linear_combination 4 * hs) n
  have hcomm :
      ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ) =
        ∑ k ∈ Finset.range (n + 1), (k.choose (n - k) : ℝ) * (2 : ℝ) ^ k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcomm, h, show (2 + 2 * Real.sqrt 3) / 2 = 1 + Real.sqrt 3 by ring,
    show (2 - 2 * Real.sqrt 3) / 2 = 1 - Real.sqrt 3 by ring, pow_succ', pow_succ']
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  ring_nf; rw [hs]; ring

/-- Positivity of `∑ k ≤ n, 2 ^ k * C(k, n - k)` for all `n : ℕ`. -/
theorem sum_two_pow_choose_pos (n : ℕ) :
    0 < ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ) := by
  have hle : (2 : ℝ) ^ n * (n.choose (n - n) : ℝ) ≤
      ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ) :=
    Finset.single_le_sum (f := fun k : ℕ ↦ (2 : ℝ) ^ k * (k.choose (n - k) : ℝ))
      (fun k _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hterm : (0 : ℝ) < (2 : ℝ) ^ n * (n.choose (n - n) : ℝ) := by
    rw [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]; positivity
  exact lt_of_lt_of_le hterm hle

/-- Coupled recurrence for `g(n) = ∑ k ≤ n, 2 ^ k * k * C(k, n - k)`. -/
theorem sum_two_pow_mul_choose_rec (n : ℕ) :
    (∑ k ∈ Finset.range (n + 3), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n + 2 - k) : ℝ)) =
      2 * ((∑ k ∈ Finset.range (n + 2), (2 : ℝ) ^ k * (k.choose (n + 1 - k) : ℝ)) +
        (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ)) +
        (∑ k ∈ Finset.range (n + 2), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n + 1 - k) : ℝ)) +
        (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n - k) : ℝ))) :=
  sum_mul_choose_mul_pow_rec (2 : ℝ) n

/-- Closed form of `∑ k ≤ n, 2 ^ k * k * C(k, n - k)` for all `n : ℕ`. -/
theorem sum_two_pow_mul_choose_eq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n - k) : ℝ)) =
      (((3 * (n : ℝ) + 1) * Real.sqrt 3 + 6 * (n : ℝ)) * (1 + Real.sqrt 3) ^ n -
        ((3 * (n : ℝ) + 1) * Real.sqrt 3 - 6 * (n : ℝ)) * (1 - Real.sqrt 3) ^ n) / 18 := by
  let g : ℕ → ℝ :=
    fun m ↦ ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (m - k) : ℝ)
  let P : ℕ → ℝ := fun m ↦ (3 * (m : ℝ) + 1) * Real.sqrt 3 + 6 * (m : ℝ)
  let Q : ℕ → ℝ := fun m ↦ (3 * (m : ℝ) + 1) * Real.sqrt 3 - 6 * (m : ℝ)
  let a : ℝ := 1 + Real.sqrt 3
  let b : ℝ := 1 - Real.sqrt 3
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs]
  change g n = (P n * a ^ n - Q n * b ^ n) / 18
  induction n using nat_two_step_induction with
  | h0 =>
    simp only [g, P, Q, a, b, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero,
      zero_mul, pow_zero, mul_one, zero_add, one_mul]
    ring
  | h1 =>
    simp only [g, P, Q, a, b, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, mul_zero, zero_mul, Nat.cast_one, pow_one, mul_one, Nat.sub_self,
      Nat.choose_zero_right, zero_add]
    ring_nf; rw [hs]; ring
  | hstep m ihm0 ihm1 =>
    have hrec := sum_two_pow_mul_choose_rec m
    change g (m + 2) = 2 *
        ((∑ k ∈ Finset.range (m + 2), (2 : ℝ) ^ k * (k.choose (m + 1 - k) : ℝ)) +
          (∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k * (k.choose (m - k) : ℝ)) +
          g (m + 1) + g m) at hrec
    rw [hrec, sum_two_pow_choose_eq (m + 1), sum_two_pow_choose_eq m, ihm1, ihm0]
    have hA : P (m + 2) * a ^ 2 =
        2 * (3 * (3 + Real.sqrt 3) * a + 3 * (3 + Real.sqrt 3) + P (m + 1) * a + P m) := by
      dsimp [P, a]; push_cast; ring_nf; simp only [hs, hs3]; ring
    have hB : Q (m + 2) * b ^ 2 =
        2 * (-3 * (3 - Real.sqrt 3) * b - 3 * (3 - Real.sqrt 3) + Q (m + 1) * b + Q m) := by
      dsimp [Q, b]; push_cast; ring_nf; simp only [hs, hs3]; ring
    change 2 * (((3 + Real.sqrt 3) * a ^ (m + 1) + (3 - Real.sqrt 3) * b ^ (m + 1)) / 6 +
        ((3 + Real.sqrt 3) * a ^ m + (3 - Real.sqrt 3) * b ^ m) / 6 +
        (P (m + 1) * a ^ (m + 1) - Q (m + 1) * b ^ (m + 1)) / 18 +
        (P m * a ^ m - Q m * b ^ m) / 18) =
      (P (m + 2) * a ^ (m + 2) - Q (m + 2) * b ^ (m + 2)) / 18
    rw [pow_add a m 2, pow_add b m 2, mul_left_comm (P (m + 2)), mul_left_comm (Q (m + 2)),
      hA, hB, pow_succ a m, pow_succ b m]
    ring

/-- Zeilberger recurrence for `g(n) = ∑ k ≤ n, 2 ^ k * k * C(k, n - k)` for all `n : ℕ`. -/
theorem sum_two_pow_mul_choose_zeilberger (n : ℕ) :
    2 * ((n : ℝ) + 2) * ((n : ℝ) - 1) *
        (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n - k) : ℝ)) +
      (2 * (n : ℝ) ^ 2 - 10) *
        (∑ k ∈ Finset.range (n + 2), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n + 1 - k) : ℝ)) -
      ((n : ℝ) - 2) * ((n : ℝ) + 1) *
        (∑ k ∈ Finset.range (n + 3), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n + 2 - k) : ℝ)) = 0 := by
  rw [sum_two_pow_mul_choose_eq n, sum_two_pow_mul_choose_eq (n + 1),
    sum_two_pow_mul_choose_eq (n + 2)]
  let P : ℕ → ℝ := fun m ↦ (3 * (m : ℝ) + 1) * Real.sqrt 3 + 6 * (m : ℝ)
  let Q : ℕ → ℝ := fun m ↦ (3 * (m : ℝ) + 1) * Real.sqrt 3 - 6 * (m : ℝ)
  let a : ℝ := 1 + Real.sqrt 3
  let b : ℝ := 1 - Real.sqrt 3
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs]
  have hA :
      2 * ((n : ℝ) + 2) * ((n : ℝ) - 1) * P n + (2 * (n : ℝ) ^ 2 - 10) * P (n + 1) * a -
        ((n : ℝ) - 2) * ((n : ℝ) + 1) * P (n + 2) * a ^ 2 = 0 := by
    dsimp [P, a]; push_cast; ring_nf; simp only [hs, hs3]; ring
  have hB :
      2 * ((n : ℝ) + 2) * ((n : ℝ) - 1) * Q n + (2 * (n : ℝ) ^ 2 - 10) * Q (n + 1) * b -
        ((n : ℝ) - 2) * ((n : ℝ) + 1) * Q (n + 2) * b ^ 2 = 0 := by
    dsimp [Q, b]; push_cast; ring_nf; simp only [hs, hs3]; ring
  change 2 * ((n : ℝ) + 2) * ((n : ℝ) - 1) * ((P n * a ^ n - Q n * b ^ n) / 18) +
      (2 * (n : ℝ) ^ 2 - 10) * ((P (n + 1) * a ^ (n + 1) - Q (n + 1) * b ^ (n + 1)) / 18) -
      ((n : ℝ) - 2) * ((n : ℝ) + 1) * ((P (n + 2) * a ^ (n + 2) - Q (n + 2) * b ^ (n + 2)) / 18) =
    0
  calc
    2 * ((n : ℝ) + 2) * ((n : ℝ) - 1) * ((P n * a ^ n - Q n * b ^ n) / 18) +
        (2 * (n : ℝ) ^ 2 - 10) * ((P (n + 1) * a ^ (n + 1) - Q (n + 1) * b ^ (n + 1)) / 18) -
        ((n : ℝ) - 2) * ((n : ℝ) + 1) *
          ((P (n + 2) * a ^ (n + 2) - Q (n + 2) * b ^ (n + 2)) / 18)
      = ((2 * ((n : ℝ) + 2) * ((n : ℝ) - 1) * P n + (2 * (n : ℝ) ^ 2 - 10) * P (n + 1) * a -
            ((n : ℝ) - 2) * ((n : ℝ) + 1) * P (n + 2) * a ^ 2) * a ^ n -
          (2 * ((n : ℝ) + 2) * ((n : ℝ) - 1) * Q n + (2 * (n : ℝ) ^ 2 - 10) * Q (n + 1) * b -
            ((n : ℝ) - 2) * ((n : ℝ) + 1) * Q (n + 2) * b ^ 2) * b ^ n) / 18 := by
        rw [pow_succ a n, pow_succ b n, pow_add a n 2, pow_add b n 2]; ring
    _ = 0 := by rw [hA, hB]; ring

/-- Exact closed-form quotient `g(n) / f(n)` for all `n : ℕ`. -/
theorem sum_two_pow_mul_choose_div_eq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n - k) : ℝ)) /
        (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ)) =
      (((3 * (n : ℝ) + 1) * Real.sqrt 3 + 6 * (n : ℝ)) * (1 + Real.sqrt 3) ^ n -
        ((3 * (n : ℝ) + 1) * Real.sqrt 3 - 6 * (n : ℝ)) * (1 - Real.sqrt 3) ^ n) /
          (3 * (3 + Real.sqrt 3) * (1 + Real.sqrt 3) ^ n +
            3 * (3 - Real.sqrt 3) * (1 - Real.sqrt 3) ^ n) := by
  have hfpos := sum_two_pow_choose_pos n
  rw [sum_two_pow_choose_eq n] at hfpos
  have hden0 : (3 + Real.sqrt 3) * (1 + Real.sqrt 3) ^ n +
      (3 - Real.sqrt 3) * (1 - Real.sqrt 3) ^ n ≠ 0 := by linarith
  rw [sum_two_pow_mul_choose_eq n, sum_two_pow_choose_eq n]
  field_simp; ring

/-- Asymptotic equivalence `g(n) / f(n) ~ (3 * (2 + √3) * n + √3) / (3 * (3 + √3))`. -/
theorem tendsto_sum_two_pow_mul_choose_div :
    (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k : ℝ) * (k.choose (n - k) : ℝ)) /
        (∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k * (k.choose (n - k) : ℝ))) ~[atTop]
      (fun n : ℕ ↦
        (3 * (2 + Real.sqrt 3) * (n : ℝ) + Real.sqrt 3) / (3 * (3 + Real.sqrt 3))) := by
  have hs_gt1 : 1 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_lt2 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ha_pos : 0 < 1 + Real.sqrt 3 := by linarith
  have hba : |(1 - Real.sqrt 3) / (1 + Real.sqrt 3)| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr ha_pos.ne'),
      abs_of_pos ha_pos, abs_of_neg (by linarith)]
    linarith
  have hne : 3 + Real.sqrt 3 ≠ 0 := by positivity
  exact isEquivalent_exp_lin_div (a := 1 + Real.sqrt 3) (b := 1 - Real.sqrt 3)
    (c₁ := (3 + Real.sqrt 3) / 6) (c₂ := (3 - Real.sqrt 3) / 6)
    (p₁ := (3 * (2 + Real.sqrt 3)) / 18) (q₁ := Real.sqrt 3 / 18)
    (p₂ := -(3 * Real.sqrt 3 - 6) / 18) (q₂ := -Real.sqrt 3 / 18)
    (α := 3 * (2 + Real.sqrt 3) / (3 * (3 + Real.sqrt 3)))
    (β := Real.sqrt 3 / (3 * (3 + Real.sqrt 3)))
    ha_pos hba (by positivity) (by positivity)
    (by field_simp; ring)
    (fun n ↦ by rw [sum_two_pow_choose_eq n]; ring)
    (fun n ↦ by rw [sum_two_pow_mul_choose_eq n]; ring)
    (fun n ↦ by ring)

end TwoPowerSums

/-! ### 4. Fibonacci-binomial sums, lucky polynomials, and exponential generating functions -/

section FibonacciAndEgf

/-- Diagonal binomial sum equals the shifted Fibonacci number `Nat.fib (n + 1)`. -/
theorem sum_choose_sub_eq_fib (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), k.choose (n - k) = Nat.fib (n + 1) := by
  induction n using nat_two_step_induction with
  | h0 => simp
  | h1 => simp [Finset.sum_range_succ]
  | hstep m ihm0 ihm1 =>
    have hrec : ∑ k ∈ Finset.range (m + 3), k.choose (m + 2 - k) =
        (∑ k ∈ Finset.range (m + 2), k.choose (m + 1 - k)) +
          ∑ k ∈ Finset.range (m + 1), k.choose (m - k) := by
      simpa using sum_choose_mul_pow_rec (1 : ℕ) m
    rw [hrec, ihm1, ihm0, add_comm, ← Nat.fib_add_two]

/-- Weighted diagonal binomial sum in terms of Fibonacci numbers for all `n : ℕ`. -/
theorem sum_mul_choose_sub_eq_fib (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.choose (n - k) : ℝ) =
      ((n + 1 : ℝ) * (Nat.fib (n + 3) : ℝ) + ((n : ℝ) - 2) * (Nat.fib (n + 1) : ℝ)) / 5 := by
  let Q : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), (k : ℝ) * (k.choose (m - k) : ℝ)
  change Q n =
    ((n + 1 : ℝ) * (Nat.fib (n + 3) : ℝ) + ((n : ℝ) - 2) * (Nat.fib (n + 1) : ℝ)) / 5
  induction n using nat_two_step_induction with
  | h0 => simp [Q, show Nat.fib 3 = 2 by decide]
  | h1 => simp [Q, Finset.sum_range_succ, show Nat.fib 4 = 3 by decide]; norm_num
  | hstep m ihm0 ihm1 =>
    have hrec : Q (m + 2) =
        (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 1) : ℝ) + Q (m + 1) + Q m := by
      have hq := sum_mul_choose_mul_pow_rec (1 : ℝ) m
      simp only [one_pow, one_mul] at hq
      have hf1 : (∑ k ∈ Finset.range (m + 2), (k.choose (m + 1 - k) : ℝ)) =
          (Nat.fib (m + 2) : ℝ) := by
        simpa [← Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) (sum_choose_sub_eq_fib (m + 1))
      have hf0 : (∑ k ∈ Finset.range (m + 1), (k.choose (m - k) : ℝ)) =
          (Nat.fib (m + 1) : ℝ) := by
        simpa [← Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) (sum_choose_sub_eq_fib m)
      rw [hf1, hf0] at hq
      simpa [Q, add_assoc] using hq
    rw [hrec, ihm1, ihm0]
    have hfib3 : (Nat.fib (m + 3) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 1)
    have hfib4 : (Nat.fib (m + 4) : ℝ) = (Nat.fib (m + 2) : ℝ) + (Nat.fib (m + 3) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 2)
    have hfib5 : (Nat.fib (m + 5) : ℝ) = (Nat.fib (m + 3) : ℝ) + (Nat.fib (m + 4) : ℝ) := by
      exact_mod_cast Nat.fib_add_two (n := m + 3)
    rw [hfib5, hfib4, hfib3]
    push_cast
    ring

/-- Asymptotic equivalence of the average lucky count over weakly increasing unit Fubini
rankings. -/
theorem isEquivalent_sum_mul_choose_sub_div_fib :
    (fun n : ℕ ↦
      (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (k.choose (n - k) : ℝ)) / (Nat.fib (n + 1) : ℝ))
      ~[atTop]
      (fun n : ℕ ↦ ((5 + Real.sqrt 5) * (n : ℝ) + Real.sqrt 5 - 1) / 10) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hba : |Real.goldenConj / Real.goldenRatio| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hφ_pos.ne'),
      abs_of_pos hφ_pos, abs_of_neg Real.goldenConj_neg]
    linarith [Real.one_lt_goldenRatio, Real.neg_one_lt_goldenConj]
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ2 : Real.goldenRatio ^ 2 + 1 = (5 + Real.sqrt 5) / 2 := by
    change ((1 + Real.sqrt 5) / 2) ^ 2 + 1 = (5 + Real.sqrt 5) / 2
    linear_combination hs5 / 4
  have hsqrt0 : Real.sqrt 5 ≠ 0 := by positivity
  exact isEquivalent_exp_lin_div (a := Real.goldenRatio) (b := Real.goldenConj)
    (c₁ := Real.goldenRatio / Real.sqrt 5) (c₂ := -Real.goldenConj / Real.sqrt 5)
    (p₁ := (Real.goldenRatio ^ 3 + Real.goldenRatio) / (5 * Real.sqrt 5))
    (q₁ := (Real.goldenRatio ^ 3 - 2 * Real.goldenRatio) / (5 * Real.sqrt 5))
    (p₂ := -(Real.goldenConj ^ 3 + Real.goldenConj) / (5 * Real.sqrt 5))
    (q₂ := -(Real.goldenConj ^ 3 - 2 * Real.goldenConj) / (5 * Real.sqrt 5))
    (α := (5 + Real.sqrt 5) / 10) (β := (Real.sqrt 5 - 1) / 10)
    hφ_pos hba (by positivity) (by positivity)
    (by
      calc (Real.goldenRatio ^ 3 + Real.goldenRatio) / (5 * Real.sqrt 5)
          = Real.goldenRatio * (Real.goldenRatio ^ 2 + 1) / (5 * Real.sqrt 5) := by ring
        _ = Real.goldenRatio * ((5 + Real.sqrt 5) / 2) / (5 * Real.sqrt 5) := by rw [hφ2]
        _ = Real.goldenRatio / Real.sqrt 5 * ((5 + Real.sqrt 5) / 10) := by ring)
    (fun n ↦ by rw [Real.coe_fib_eq (n + 1)]; ring)
    (fun n ↦ by
      rw [sum_mul_choose_sub_eq_fib n, Real.coe_fib_eq (n + 3), Real.coe_fib_eq (n + 1),
        show n + 3 = n + 1 + 2 by rfl, pow_add Real.goldenRatio n 3,
        pow_add Real.goldenConj n 3, pow_succ' Real.goldenRatio n, pow_succ' Real.goldenConj n]
      ring)
    (fun n ↦ by ring)

/-- Closed form of the lucky polynomial `∑ k ≤ n, C(k, n - k) * q ^ k` for all `q : ℝ` with
`0 < q * (q + 4)`. -/
theorem sum_choose_sub_mul_pow_eq_lucpol {q : ℝ} (hq : 0 < q * (q + 4)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (k.choose (n - k) : ℝ) * q ^ k =
      ((q + Real.sqrt (q * (q + 4))) * (2 * q / (Real.sqrt (q * (q + 4)) - q)) ^ n -
        (q - Real.sqrt (q * (q + 4))) * (-2 * q / (q + Real.sqrt (q * (q + 4)))) ^ n) /
          (2 * Real.sqrt (q * (q + 4))) := by
  let s : ℝ := Real.sqrt (q * (q + 4))
  have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hs2 : s ^ 2 = q ^ 2 + 4 * q := by rw [Real.sq_sqrt hq.le]; ring
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, zero_mul] at hq; exact lt_irrefl 0 hq
  have hsub0 : s - q ≠ 0 := fun h ↦ by
    have hsq : s ^ 2 = q ^ 2 := by rw [sub_eq_zero.mp h]
    exact hq0 (by linarith [hs2, hsq])
  have hadd0 : q + s ≠ 0 := fun h ↦ by
    have hsq : s ^ 2 = q ^ 2 := by rw [eq_neg_of_add_eq_zero_right h]; ring
    exact hq0 (by linarith [hs2, hsq])
  have hr1 : 2 * q / (s - q) = (q + s) / 2 := by field_simp; linear_combination -hs2
  have hr2 : -2 * q / (q + s) = (q - s) / 2 := by field_simp; linear_combination hs2
  rw [sum_choose_sub_mul_pow_eq_roots hs0 hs2 n]
  change (((q + s) / 2) ^ (n + 1) - ((q - s) / 2) ^ (n + 1)) / s =
    ((q + s) * (2 * q / (s - q)) ^ n - (q - s) * (-2 * q / (q + s)) ^ n) / (2 * s)
  rw [hr1, hr2, pow_succ' ((q + s) / 2) n, pow_succ' ((q - s) / 2) n]
  ring

/-- Complex convergent exponential generating function for `∑ k ≤ n, C(k, n - k) * q ^ k`
valid for every `z : ℂ` and `q s : ℂ` with `s ≠ 0` and `s ^ 2 = q ^ 2 + 4 * q`. -/
theorem hasSum_choose_sub_mul_pow_div_factorial_complex {q s : ℂ} (hs0 : s ≠ 0)
    (hs : s ^ 2 = q ^ 2 + 4 * q) (z : ℂ) :
    let lam1 := (q + s) / 2
    let lam2 := (q - s) / 2
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (k.choose (n - k) : ℂ) * q ^ k) * z ^ n / (n.factorial : ℂ))
      ((lam1 * Complex.exp (lam1 * z) - lam2 * Complex.exp (lam2 * z)) / (lam1 - lam2)) := by
  intro lam1 lam2
  have hdiff : lam1 - lam2 = s := by dsimp [lam1, lam2]; ring
  have h1 : HasSum (fun n : ℕ ↦ (lam1 * z) ^ n / (n.factorial : ℂ)) (Complex.exp (lam1 * z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp_of_mem_ball (𝕂 := ℂ) (lam1 * z)
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have h2 : HasSum (fun n : ℕ ↦ (lam2 * z) ^ n / (n.factorial : ℂ)) (Complex.exp (lam2 * z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp_of_mem_ball (𝕂 := ℂ) (lam2 * z)
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have hcomb := (h1.mul_left (lam1 / (lam1 - lam2))).sub (h2.mul_left (lam2 / (lam1 - lam2)))
  have hlim : lam1 / (lam1 - lam2) * Complex.exp (lam1 * z) -
      lam2 / (lam1 - lam2) * Complex.exp (lam2 * z) =
      (lam1 * Complex.exp (lam1 * z) - lam2 * Complex.exp (lam2 * z)) / (lam1 - lam2) := by ring
  rw [hlim] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [sum_choose_sub_mul_pow_eq_roots hs0 hs n]
  change (lam1 ^ (n + 1) - lam2 ^ (n + 1)) / s * z ^ n / (n.factorial : ℂ) =
    lam1 / (lam1 - lam2) * ((lam1 * z) ^ n / (n.factorial : ℂ)) -
      lam2 / (lam1 - lam2) * ((lam2 * z) ^ n / (n.factorial : ℂ))
  rw [hdiff, mul_pow, mul_pow, pow_succ' lam1 n, pow_succ' lam2 n]
  ring

/-- Real convergent exponential generating function for `∑ k ≤ n, C(k, n - k) * q ^ k`
valid for every `x : ℝ` and `q : ℝ` with `0 < q ^ 2 + 4 * q`. -/
theorem hasSum_choose_sub_mul_pow_div_factorial {q : ℝ} (hq : 0 < q ^ 2 + 4 * q) (x : ℝ) :
    let lam1 := (q + Real.sqrt (q ^ 2 + 4 * q)) / 2
    let lam2 := (q - Real.sqrt (q ^ 2 + 4 * q)) / 2
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1), (k.choose (n - k) : ℝ) * q ^ k) * x ^ n / (n.factorial : ℝ))
      ((lam1 * Real.exp (lam1 * x) - lam2 * Real.exp (lam2 * x)) / (lam1 - lam2)) := by
  intro lam1 lam2
  have hs0 : Real.sqrt (q ^ 2 + 4 * q) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hs2 : Real.sqrt (q ^ 2 + 4 * q) ^ 2 = q ^ 2 + 4 * q := Real.sq_sqrt hq.le
  have hdiff : lam1 - lam2 = Real.sqrt (q ^ 2 + 4 * q) := by dsimp [lam1, lam2]; ring
  have h1 : HasSum (fun n : ℕ ↦ (lam1 * x) ^ n / (n.factorial : ℝ)) (Real.exp (lam1 * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp_of_mem_ball (𝕂 := ℝ) (lam1 * x)
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have h2 : HasSum (fun n : ℕ ↦ (lam2 * x) ^ n / (n.factorial : ℝ)) (Real.exp (lam2 * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp_of_mem_ball (𝕂 := ℝ) (lam2 * x)
      (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  have hcomb := (h1.mul_left (lam1 / (lam1 - lam2))).sub (h2.mul_left (lam2 / (lam1 - lam2)))
  have hlim : lam1 / (lam1 - lam2) * Real.exp (lam1 * x) -
      lam2 / (lam1 - lam2) * Real.exp (lam2 * x) =
      (lam1 * Real.exp (lam1 * x) - lam2 * Real.exp (lam2 * x)) / (lam1 - lam2) := by ring
  rw [hlim] at hcomb
  refine hcomb.congr_fun fun n ↦ ?_
  rw [sum_choose_sub_mul_pow_eq_roots hs0 hs2 n]
  change (lam1 ^ (n + 1) - lam2 ^ (n + 1)) / Real.sqrt (q ^ 2 + 4 * q) * x ^ n /
      (n.factorial : ℝ) =
    lam1 / (lam1 - lam2) * ((lam1 * x) ^ n / (n.factorial : ℝ)) -
      lam2 / (lam1 - lam2) * ((lam2 * x) ^ n / (n.factorial : ℝ))
  rw [hdiff, mul_pow, mul_pow, pow_succ' lam1 n, pow_succ' lam2 n]
  ring

/-- Convergent exponential generating function for the shifted Fibonacci sequence
`Nat.fib (n + 1)` over `ℝ`. -/
theorem hasSum_fib_succ_div_factorial (x : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.fib (n + 1) : ℝ) * x ^ n / (n.factorial : ℝ))
      ((Real.goldenRatio * Real.exp (Real.goldenRatio * x) -
        Real.goldenConj * Real.exp (Real.goldenConj * x)) /
          (Real.goldenRatio - Real.goldenConj)) := by
  have h := hasSum_choose_sub_mul_pow_div_factorial (q := 1) (by norm_num) x
  have hcoeff : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (k.choose (n - k) : ℝ) * (1 : ℝ) ^ k) =
        (Nat.fib (n + 1) : ℝ) := fun n ↦ by
    simpa [← Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) (sum_choose_sub_eq_fib n)
  have hlam1 : (1 + Real.sqrt ((1 : ℝ) ^ 2 + 4 * 1)) / 2 = Real.goldenRatio := by
    rw [Real.goldenRatio]; norm_num
  have hlam2 : (1 - Real.sqrt ((1 : ℝ) ^ 2 + 4 * 1)) / 2 = Real.goldenConj := by
    rw [Real.goldenConj]; norm_num
  simpa only [hcoeff, hlam1, hlam2] using h

end FibonacciAndEgf

end Papers.arxiv_2510_27574
