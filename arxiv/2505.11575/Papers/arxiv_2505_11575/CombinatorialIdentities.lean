module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "On Some Series Involving the Central Binomial Coefficients", arXiv:2505.11575 (v1),
   https://arxiv.org/abs/2505.11575. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11575.MainSeries
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Central-Binomial Convolution Identities and Gould's Transformation

This module formalizes the combinatorial central-binomial convolution identities, alternating
central-binomial convolution, Gould's polynomial transformation, and first- and second-moment
convolutions from Section 2 (Corollary 4 and Remark 5) of Adegoke, Frontczak, and Goy
(`arXiv:2505.11575v1`), proved under standard Lean axioms.

## Main declarations

* `sum_range_centralBinom_mul`, `sum_Icc_centralBinom_mul_mul_real`,
  `sum_Icc_centralBinom_mul_mul_nat`, `sum_range_neg_one_pow_mul_centralBinom_mul_of_odd`,
  `sum_Icc_neg_one_pow_mul_centralBinom_mul_of_odd`: Corollary 4 identities `(2.10)`–`(2.13)`.
* `sum_range_neg_one_pow_mul_centralBinom_mul`, `gould_centralBinom_polynomial_identity`,
  `sum_range_mul_centralBinom_mul_real`, `sum_range_mul_centralBinom_mul_nat`,
  `sum_range_sq_mul_centralBinom_mul_real_ne_range_two`, `sum_range_sq_mul_centralBinom_mul_real`,
  `sum_range_sq_mul_centralBinom_mul_nat`: Remark 5 alternating convolution, Gould's polynomial
  identity, first-moment sum, and second-moment discrepancy witness and repaired identity.

## Source correspondence

* Section 2, Corollary 4 (`(2.10)`–`(2.13)`, p. 4): `sum_range_centralBinom_mul` through
  `sum_Icc_neg_one_pow_mul_centralBinom_mul_of_odd`.
* Section 2, Remark 5 (pp. 4–5): `sum_range_neg_one_pow_mul_centralBinom_mul` through
  `gould_centralBinom_polynomial_identity`.
-/

public section

noncomputable section

open Filter Finset
open scoped Topology Real

namespace Papers.arxiv_2505_11575

/-! ### Helper identities for central binomial coefficients and alternating sums -/

private lemma centralBinomHalf_eq_choose_div_pow (k : ℕ) :
    Real.centralBinomHalf k = ((2 * k).choose k : ℝ) / 2 ^ (2 * k) := by
  rw [Real.centralBinomHalf_def, Nat.centralBinom_eq_two_mul_choose, pow_mul]; norm_num

private lemma four_pow_eq_two_pow (n : ℕ) : (4 : ℝ) ^ n = 2 ^ (2 * n) := by
  rw [pow_mul]; norm_num

private lemma mul_two_pow_sub_mul (k n : ℕ) (hk : k ≤ n) :
    (2 : ℝ) ^ (2 * k) * 2 ^ (2 * (n - k)) = 2 ^ (2 * n) := by
  rw [← pow_add, show 2 * k + 2 * (n - k) = 2 * n by omega]

private lemma choose_two_mul_cast_eq (n : ℕ) :
    ((2 * n).choose n : ℝ) = Real.centralBinomHalf n * 2 ^ (2 * n) := by
  rw [centralBinomHalf_eq_choose_div_pow, div_mul_cancel₀ _ (by positivity)]

private lemma sum_Icc_one_sub_eq_sum_range_add_generic {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (n : ℕ) (hf0 : f 0 = 0) (hfn : f n = 0) :
    ∑ k ∈ Finset.Icc 1 (n - 1), f k = ∑ k ∈ Finset.range (n + 1), f k := by
  rcases n with _ | _ | m
  · simp [hf0]
  · simp [Finset.sum_range_succ, hf0, hfn]
  · rw [Finset.sum_range_succ, hfn, add_zero, Finset.sum_range_succ', hf0, add_zero,
      show m + 1 + 1 - 1 = m + 1 by omega]
    have hbi : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).map
        ⟨fun k ↦ k + 1, fun _ _ h ↦ Nat.succ.inj h⟩ := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
      constructor <;> intro hx
      · exact ⟨x - 1, by omega, by change x - 1 + 1 = x; omega⟩
      · obtain ⟨k, hk, hkx⟩ := hx; change k + 1 = x at hkx; omega
    rw [hbi, Finset.sum_map]; rfl

private lemma sum_range_reflect_pair {α : Type*} [AddCommMonoid α] (f : ℕ → ℕ → α) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), f (n - k) k = ∑ k ∈ Finset.range (n + 1), f k (n - k) := by
  have h := Finset.sum_range_reflect (fun k ↦ f k (n - k)) (n + 1)
  have hcongr : ∑ k ∈ Finset.range (n + 1), f (n + 1 - 1 - k) (n - (n + 1 - 1 - k)) =
      ∑ k ∈ Finset.range (n + 1), f (n - k) k :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
  rwa [hcongr] at h

/-! ### Combinatorial central-binomial convolution identities -/

/-- Central-binomial convolution identity:
$\sum_{k=0}^n \binom{2k}{k} \binom{2(n-k)}{n-k} = 2^{2n}$ for all $n \in \mathbb{N}$. -/
theorem sum_range_centralBinom_mul (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (2 * k).choose k * (2 * (n - k)).choose (n - k) = 2 ^ (2 * n) := by
  have hreal := Real.sum_range_centralBinomHalf_mul n
  have hcast : ((∑ k ∈ Finset.range (n + 1),
      (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : ℝ) = ((2 ^ (2 * n) : ℕ) : ℝ) := by
    push_cast
    calc ∑ k ∈ Finset.range (n + 1), ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ)
      _ = ∑ k ∈ Finset.range (n + 1),
            (Real.centralBinomHalf k * 2 ^ (2 * k)) *
            (Real.centralBinomHalf (n - k) * 2 ^ (2 * (n - k))) := by
          refine Finset.sum_congr rfl fun k _ ↦ by
            rw [choose_two_mul_cast_eq k, choose_two_mul_cast_eq (n - k)]
      _ = ∑ k ∈ Finset.range (n + 1),
            Real.centralBinomHalf k * Real.centralBinomHalf (n - k) * (2 : ℝ) ^ (2 * n) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc (Real.centralBinomHalf k * 2 ^ (2 * k)) *
                (Real.centralBinomHalf (n - k) * 2 ^ (2 * (n - k)))
            _ = Real.centralBinomHalf k * Real.centralBinomHalf (n - k) *
                (2 ^ (2 * k) * 2 ^ (2 * (n - k))) := by ring
            _ = _ := by rw [mul_two_pow_sub_mul k n hk_le]
      _ = (∑ k ∈ Finset.range (n + 1), Real.centralBinomHalf k * Real.centralBinomHalf (n - k)) *
            (2 : ℝ) ^ (2 * n) := by rw [← Finset.sum_mul]
      _ = 2 ^ (2 * n) := by rw [hreal, one_mul]
  exact Nat.cast_injective hcast

/-- Odd-order vanishing of the alternating central-binomial convolution:
$\sum_{k=0}^n (-1)^k \binom{2k}{k} \binom{2(n-k)}{n-k} = 0$ for odd $n \in \mathbb{N}$. -/
theorem sum_range_neg_one_pow_mul_centralBinom_mul_of_odd {n : ℕ} (hn : Odd n) :
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) * ((2 * (n - k)).choose (n - k) : ℤ) = 0 := by
  have href := sum_range_reflect_pair (fun a b : ℕ ↦
    (-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * ((2 * b).choose b : ℤ)) n
  have hneg : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ (n - k) * ((2 * (n - k)).choose (n - k) : ℤ) * ((2 * k).choose k : ℤ) =
      - ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) * ((2 * (n - k)).choose (n - k) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (-1 : ℤ) ^ (n - k) = -(-1 : ℤ) ^ k := by
      have hsum : (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]; exact hn.neg_one_pow
      have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
        rw [← pow_add, ← two_mul]; exact Even.neg_one_pow (even_two_mul k)
      calc (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ (n - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by
            rw [hsq, mul_one]
        _ = ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
        _ = -(-1 : ℤ) ^ k := by rw [hsum]; ring
    rw [hpow]; ring
  linarith

/-- Odd-order vanishing of the weighted alternating central-binomial convolution:
$\sum_{k=1}^{n-1} (-1)^k \binom{2k}{k} \binom{2(n-k)}{n-k} k (n-k) = 0$ for odd $n$. -/
theorem sum_Icc_neg_one_pow_mul_centralBinom_mul_of_odd {n : ℕ} (hn : Odd n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) *
      ((2 * (n - k)).choose (n - k) : ℤ) * (k : ℤ) * ((n - k : ℕ) : ℤ) = 0 := by
  rw [sum_Icc_one_sub_eq_sum_range_add_generic _ n (by simp) (by simp)]
  have href := sum_range_reflect_pair (fun a b : ℕ ↦
    (-1 : ℤ) ^ a * ((2 * a).choose a : ℤ) * ((2 * b).choose b : ℤ) * (a : ℤ) * (b : ℤ)) n
  have hneg : ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
      ((2 * (n - k)).choose (n - k) : ℤ) * ((2 * k).choose k : ℤ) *
      ((n - k : ℕ) : ℤ) * (k : ℤ) =
      - ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((2 * k).choose k : ℤ) *
        ((2 * (n - k)).choose (n - k) : ℤ) * (k : ℤ) *
        ((n - k : ℕ) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (-1 : ℤ) ^ (n - k) = -(-1 : ℤ) ^ k := by
      have hsum : (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k = -1 := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]; exact hn.neg_one_pow
      have hsq : (-1 : ℤ) ^ k * (-1 : ℤ) ^ k = 1 := by
        rw [← pow_add, ← two_mul]; exact Even.neg_one_pow (even_two_mul k)
      calc (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ (n - k) * ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by
            rw [hsq, mul_one]
        _ = ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k) * (-1 : ℤ) ^ k := by ring
        _ = -(-1 : ℤ) ^ k := by rw [hsum]; ring
    rw [hpow]; ring
  linarith

private lemma mul_centralBinom_eq_four_mul_mul_choose (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  linarith

private lemma sum_Icc_centralBinom_mul_mul_aux (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (2 * k).choose k * (2 * (n - k)).choose (n - k) * k * (n - k) =
      ∑ k ∈ Finset.range (n + 1), (2 * k).choose k * (2 * (n - k)).choose (n - k) * k * (n - k) :=
  sum_Icc_one_sub_eq_sum_range_add_generic _ n (by simp) (by simp)

private lemma sum_range_centralBinom_mul_quad_step (m : ℕ) :
    ∑ k ∈ Finset.range (m + 3),
        (2 * k).choose k * (2 * (m + 2 - k)).choose (m + 2 - k) * k * (m + 2 - k) =
      4 * ((2 * m + 1) * 2 ^ (2 * m) + 4 * ∑ j ∈ Finset.range (m + 1),
        (2 * j).choose j * (2 * (m - j)).choose (m - j) * j * (m - j)) := by
  have hreidx : ∑ k ∈ Finset.range (m + 3),
      (2 * k).choose k * (2 * (m + 2 - k)).choose (m + 2 - k) * k * (m + 2 - k) =
      ∑ j ∈ Finset.range (m + 1),
        ((j + 1) * (2 * (j + 1)).choose (j + 1)) *
        ((m - j + 1) * (2 * (m - j + 1)).choose (m - j + 1)) := by
    rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, add_zero, Finset.sum_range_succ',
      mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m + 2 - (j + 1) = m - j + 1 by omega]; ring
  rw [hreidx]
  have hexpand : ∑ j ∈ Finset.range (m + 1),
      ((j + 1) * (2 * (j + 1)).choose (j + 1)) *
      ((m - j + 1) * (2 * (m - j + 1)).choose (m - j + 1)) =
      4 * ∑ j ∈ Finset.range (m + 1),
        (2 * j + 1) * (2 * (m - j) + 1) * (2 * j).choose j * (2 * (m - j)).choose (m - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_centralBinom_eq_four_mul_mul_choose j,
      mul_centralBinom_eq_four_mul_mul_choose (m - j)]
    ring
  rw [hexpand]; congr 1
  have hsplit : ∑ j ∈ Finset.range (m + 1),
      (2 * j + 1) * (2 * (m - j) + 1) * (2 * j).choose j * (2 * (m - j)).choose (m - j) =
      ∑ j ∈ Finset.range (m + 1),
        ((2 * m + 1) * ((2 * j).choose j * (2 * (m - j)).choose (m - j)) +
        4 * ((2 * j).choose j * (2 * (m - j)).choose (m - j) * j * (m - j))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hlin : (2 * j + 1) * (2 * (m - j) + 1) = (2 * m + 1) + 4 * (j * (m - j)) := by
      have hm : m = j + (m - j) := (Nat.add_sub_cancel' hj_le).symm
      zify [hj_le]; rw [hm]; push_cast; ring
    calc (2 * j + 1) * (2 * (m - j) + 1) * (2 * j).choose j * (2 * (m - j)).choose (m - j)
      _ = ((2 * m + 1) + 4 * (j * (m - j))) *
            ((2 * j).choose j * (2 * (m - j)).choose (m - j)) := by rw [hlin]; ring
      _ = _ := by ring
  rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_range_centralBinom_mul m]

/-- Weighted central-binomial cross-moment convolution on `ℕ` for $n \ge 2$:
$\sum_{k=1}^{n-1} \binom{2k}{k} \binom{2(n-k)}{n-k} k (n-k) = n (n-1) 2^{2n-3}$. -/
theorem sum_Icc_centralBinom_mul_mul_nat {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - 1), (2 * k).choose k * (2 * (n - k)).choose (n - k) * k * (n - k) =
      n * (n - 1) * 2 ^ (2 * n - 3) := by
  rw [sum_Icc_centralBinom_mul_mul_aux n]
  induction n using Nat.strong_induction_on with
  | _ k ih =>
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [sum_range_centralBinom_mul_quad_step p]
    rcases p with _ | _ | m
    · simp
    · simp [Finset.sum_range_succ]
    · have hm := ih (m + 2) (by omega) (by omega)
      rw [hm]
      have hpow1 : 2 ^ (2 * (m + 2)) = 2 * 2 ^ (2 * m + 3) := by
        rw [show 2 * (m + 2) = 1 + (2 * m + 3) by omega, pow_add, pow_one]
      have hpow2 : 2 ^ (2 * (m + 2) - 3) * 16 = 4 * 2 ^ (2 * m + 3) := by
        rw [show 2 * (m + 2) - 3 = 2 * m + 1 by omega,
          show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add,
          show 2 * m + 1 + 4 = 2 + (2 * m + 3) by omega, pow_add]; norm_num
      have hpow3 : 2 ^ (2 * (m + 1 + 1 + 2) - 3) = 4 * 2 ^ (2 * m + 3) := by
        rw [show 2 * (m + 1 + 1 + 2) - 3 = 2 + (2 * m + 3) by omega, pow_add]; norm_num
      have hmul_sub : (m + 2) * (m + 2 - 1) = (m + 2) * (m + 1) := by
        rw [show m + 2 - 1 = m + 1 by omega]
      rw [show m + 1 + 1 = m + 2 by omega, hpow3, hmul_sub]
      calc 4 * ((2 * (m + 2) + 1) * 2 ^ (2 * (m + 2)) +
              4 * ((m + 2) * (m + 1) * 2 ^ (2 * (m + 2) - 3)))
        _ = 4 * (2 * m + 5) * 2 ^ (2 * (m + 2)) +
              (m + 2) * (m + 1) * (2 ^ (2 * (m + 2) - 3) * 16) := by ring
        _ = 4 * (2 * m + 5) * (2 * 2 ^ (2 * m + 3)) +
              (m + 2) * (m + 1) * (4 * 2 ^ (2 * m + 3)) := by rw [hpow1, hpow2]
        _ = (m + 2 + 2) * (m + 2 + 2 - 1) * (4 * 2 ^ (2 * m + 3)) := by
            rw [show m + 2 + 2 - 1 = m + 3 by omega]; ring

/-- Weighted central-binomial cross-moment convolution over `ℝ` for every $n \in \mathbb{N}$:
$\sum_{k=1}^{n-1} \binom{2k}{k} \binom{2(n-k)}{n-k} k (n-k) = n (n-1) 2^{2n-3}$. -/
theorem sum_Icc_centralBinom_mul_mul_real (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n - 1), ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) *
      (k : ℝ) * ((n - k : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (2 * (n : ℤ) - 3) := by
  rcases le_or_gt 2 n with hn | hn
  · have hnat := congr_arg (Nat.cast : ℕ → ℝ) (sum_Icc_centralBinom_mul_mul_nat hn)
    push_cast at hnat
    have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hpow : (2 : ℝ) ^ (2 * n - 3) = (2 : ℝ) ^ (2 * (n : ℤ) - 3) := by
      rw [← zpow_natCast (2 : ℝ) (2 * n - 3)]; congr 1; omega
    rw [hsub1, hpow] at hnat
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hnat
    rfl
  · interval_cases n <;> simp

/-! ### Alternating convolution, Gould's polynomial identity, and moments -/

private noncomputable def centralBinomPS : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ ((2 * n).choose n : ℝ)

@[simp]
private lemma coeff_centralBinomPS (n : ℕ) :
    PowerSeries.coeff n centralBinomPS = ((2 * n).choose n : ℝ) := by
  rw [centralBinomPS, PowerSeries.coeff_mk]

private noncomputable def centralBinomAlternatingPS : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ)

@[simp]
private lemma coeff_centralBinomAlternatingPS (n : ℕ) :
    PowerSeries.coeff n centralBinomAlternatingPS = (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) := by
  rw [centralBinomAlternatingPS, PowerSeries.coeff_mk]

private lemma coeff_mul_eq_sum_range {R : Type*} [CommRing R] (f g : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff (n - k) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private lemma centralBinomPS_sq :
    centralBinomPS * centralBinomPS = PowerSeries.mk fun n ↦ (2 : ℝ) ^ (2 * n) := by
  ext n
  rw [coeff_mul_eq_sum_range, PowerSeries.coeff_mk]
  have h := congr_arg (Nat.cast : ℕ → ℝ) (sum_range_centralBinom_mul n)
  push_cast at h
  simpa [coeff_centralBinomPS] using h

private lemma centralBinomAlternatingPS_sq :
    centralBinomAlternatingPS * centralBinomAlternatingPS =
      PowerSeries.mk fun n ↦ (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n) := by
  ext n
  rw [coeff_mul_eq_sum_range, PowerSeries.coeff_mk]
  have h := congr_arg (Nat.cast : ℕ → ℝ) (sum_range_centralBinom_mul n)
  push_cast at h
  have hcongr : ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ k * ((2 * k).choose k : ℝ)) *
        ((-1 : ℝ) ^ (n - k) * ((2 * (n - k)).choose (n - k) : ℝ)) =
      (-1 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1),
        ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show ((-1 : ℝ) ^ k * ((2 * k).choose k : ℝ)) *
        ((-1 : ℝ) ^ (n - k) * ((2 * (n - k)).choose (n - k) : ℝ)) =
        ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (n - k)) *
        (((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ)) by ring,
      ← pow_add, Nat.add_sub_cancel' hk_le]
  simpa [coeff_centralBinomAlternatingPS] using hcongr.trans (by rw [h])

private lemma even_centralBinom_ps_sq :
    (PowerSeries.mk fun n ↦ if Even n then ((n.choose (n / 2) : ℝ) * 2 ^ n) else 0) *
      (PowerSeries.mk fun n ↦ if Even n then ((n.choose (n / 2) : ℝ) * 2 ^ n) else 0) =
      PowerSeries.mk fun n ↦ if Even n then (2 : ℝ) ^ (2 * n) else 0 := by
  ext n
  rw [coeff_mul_eq_sum_range, PowerSeries.coeff_mk]
  simp_rw [PowerSeries.coeff_mk]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (even_two_mul m)))]
    have hsplit : ∑ k ∈ Finset.range (2 * m + 1),
        (if Even k then ((k.choose (k / 2) : ℝ) * 2 ^ k) else 0) *
        (if Even (2 * m - k) then (((2 * m - k).choose ((2 * m - k) / 2) : ℝ) * 2 ^ (2 * m - k))
          else 0) =
        ∑ j ∈ Finset.range (m + 1),
          ((2 * j).choose j : ℝ) * ((2 * (m - j)).choose (m - j) : ℝ) * (2 : ℝ) ^ (2 * m) := by
      have heven_split : ∀ (N : ℕ) (g : ℕ → ℝ), (∀ r, Odd r → g r = 0) →
          ∑ k ∈ Finset.range (2 * N + 1), g k = ∑ j ∈ Finset.range (N + 1), g (2 * j) := by
        intro N g hg
        induction N with
        | zero => simp
        | succ N ih =>
          rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, hg (2 * N + 1) ⟨N, rfl⟩, add_zero]
          have hs : g (2 * N + 2) = g (2 * (N + 1)) := by rw [mul_add, mul_one]
          rw [hs]
          exact (Finset.sum_range_succ (fun j ↦ g (2 * j)) (N + 1)).symm
      rw [heven_split m _ (fun r hr ↦ by simp [Nat.not_even_iff_odd.mpr hr])]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h2j : Even (2 * j) := even_two_mul j
      have h2mj : Even (2 * m - 2 * j) := by
        rw [show 2 * m - 2 * j = 2 * (m - j) by omega]; exact even_two_mul (m - j)
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2j)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2mj)),
        show (2 * j) / 2 = j by omega,
        show 2 * m - 2 * j = 2 * (m - j) by omega, show (2 * (m - j)) / 2 = m - j by omega]
      calc (((2 * j).choose j : ℝ) * 2 ^ (2 * j)) *
            (((2 * (m - j)).choose (m - j) : ℝ) * 2 ^ (2 * (m - j)))
        _ = ((2 * j).choose j : ℝ) * ((2 * (m - j)).choose (m - j) : ℝ) *
              (2 ^ (2 * j) * 2 ^ (2 * (m - j))) := by ring
        _ = _ := by rw [mul_two_pow_sub_mul j m hj_le]
    rw [hsplit, ← Finset.sum_mul]
    have h := congr_arg (Nat.cast : ℕ → ℝ) (sum_range_centralBinom_mul m)
    push_cast at h
    rw [h, show 2 * (2 * m) = 2 * m + 2 * m by omega, pow_add]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩ h))]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases he : Even k
    · have ho : ¬ Even (2 * m + 1 - k) := by
        obtain ⟨r, rfl⟩ := he
        exact Nat.not_even_iff_odd.mpr ⟨m - r, by omega⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ho h)), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (he h)), zero_mul]

private lemma sum_range_neg_one_pow_eq (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) = if Even k then 1 else 0 := by
  have href : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j := by
    have h1 := Finset.sum_range_reflect (fun j ↦ (-1 : ℝ) ^ j) (k + 1)
    have hs : ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k + 1 - 1 - j) =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel]
    exact hs.symm.trans h1
  rw [href]; clear href
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have h2m1 : Odd (2 * m + 1) := ⟨m, rfl⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (even_two_mul m))),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_even_iff_odd.mpr h2m1 h)),
        h2m1.neg_one_pow]; ring
    · have h2m2 : Even (2 * m + 2) := ⟨m + 1, by omega⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩ h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2m2)), h2m2.neg_one_pow]; ring

private lemma even_pow_four_eq_mul :
    (PowerSeries.mk fun n ↦ if Even n then (2 : ℝ) ^ (2 * n) else 0) =
      (PowerSeries.mk fun n ↦ (2 : ℝ) ^ (2 * n)) *
        (PowerSeries.mk fun n ↦ (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n)) := by
  ext k
  rw [PowerSeries.coeff_mk, coeff_mul_eq_sum_range]
  simp_rw [PowerSeries.coeff_mk]
  have hconst : ∑ j ∈ Finset.range (k + 1),
      (2 : ℝ) ^ (2 * j) * ((-1 : ℝ) ^ (k - j) * (2 : ℝ) ^ (2 * (k - j))) =
      (2 : ℝ) ^ (2 * k) * ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (2 : ℝ) ^ (2 * j) * ((-1 : ℝ) ^ (k - j) * (2 : ℝ) ^ (2 * (k - j)))
      _ = (2 ^ (2 * j) * 2 ^ (2 * (k - j))) * (-1 : ℝ) ^ (k - j) := by ring
      _ = (2 : ℝ) ^ (2 * k) * (-1 : ℝ) ^ (k - j) := by rw [mul_two_pow_sub_mul j k hj_le]
  rw [hconst, sum_range_neg_one_pow_eq k]
  split_ifs <;> ring

private lemma centralBinomPS_mul_alternating :
    centralBinomPS * centralBinomAlternatingPS =
      PowerSeries.mk fun n ↦ if Even n then ((n.choose (n / 2) : ℝ) * 2 ^ n) else 0 := by
  set P := centralBinomPS * centralBinomAlternatingPS
  set Q := PowerSeries.mk fun n ↦ if Even n then ((n.choose (n / 2) : ℝ) * 2 ^ n) else 0
  have hP2 : P * P = PowerSeries.mk fun n ↦ if Even n then (2 : ℝ) ^ (2 * n) else 0 := by
    calc P * P = (centralBinomPS * centralBinomPS) *
          (centralBinomAlternatingPS * centralBinomAlternatingPS) := by dsimp [P]; ring
      _ = (PowerSeries.mk fun n ↦ (2 : ℝ) ^ (2 * n)) *
          (PowerSeries.mk fun n ↦ (-1 : ℝ) ^ n * (2 : ℝ) ^ (2 * n)) := by
          rw [centralBinomPS_sq, centralBinomAlternatingPS_sq]
      _ = _ := even_pow_four_eq_mul.symm
  have hQ2 : Q * Q = PowerSeries.mk fun n ↦ if Even n then (2 : ℝ) ^ (2 * n) else 0 :=
    even_centralBinom_ps_sq
  have hPQ : (P - Q) * (P + Q) = 0 := by
    calc (P - Q) * (P + Q) = P * P - Q * Q := by ring
      _ = 0 := by rw [hP2, hQ2, sub_self]
  have hunit : IsUnit (PowerSeries.constantCoeff (P + Q)) := by
    have hP0 : PowerSeries.constantCoeff P = 1 := by
      dsimp [P]; rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp
    have hQ0 : PowerSeries.constantCoeff Q = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [Q]
    rw [map_add, hP0, hQ0]; norm_num
  have hinv : IsUnit (P + Q) := PowerSeries.isUnit_iff_constantCoeff.mpr hunit
  exact sub_eq_zero.mp (hinv.mul_left_eq_zero.mp hPQ)

/-- Alternating central-binomial convolution for all $n \in \mathbb{N}$:
$\sum_{k=0}^n (-1)^k \binom{2k}{k} \binom{2(n-k)}{n-k} =
  \frac{1 + (-1)^n}{2} \binom{n}{n/2} 2^n$. -/
theorem sum_range_neg_one_pow_mul_centralBinom_mul (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) =
      (1 + (-1 : ℝ) ^ n) / 2 * (n.choose (n / 2) : ℝ) * 2 ^ n := by
  have h := congr_arg (PowerSeries.coeff n) centralBinomPS_mul_alternating
  rw [coeff_mul_eq_sum_range, PowerSeries.coeff_mk] at h
  have hcongr : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k centralBinomPS *
          PowerSeries.coeff (n - k) centralBinomAlternatingPS := by
    have href := sum_range_reflect_pair (fun a b : ℕ ↦
      ((2 * a).choose a : ℝ) * ((-1 : ℝ) ^ b * ((2 * b).choose b : ℝ))) n
    simpa [coeff_centralBinomPS, coeff_centralBinomAlternatingPS, mul_assoc, mul_left_comm,
      mul_comm] using href
  rw [hcongr, h]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' (even_two_mul m))),
      (even_two_mul m).neg_one_pow]
    norm_num
  · have ho : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (Nat.not_even_iff_odd.mpr ho h')),
      ho.neg_one_pow]
    norm_num

/-- First-moment central-binomial convolution over `ℕ` for $1 \le n$:
$\sum_{k=0}^n k \binom{2k}{k} \binom{2(n-k)}{n-k} = n 2^{2n-1}$. -/
theorem sum_range_mul_centralBinom_mul_nat {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), k * (2 * k).choose k * (2 * (n - k)).choose (n - k) =
      n * 2 ^ (2 * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hdouble : 2 * ∑ k ∈ Finset.range (m + 2),
      k * (2 * k).choose k * (2 * (m + 1 - k)).choose (m + 1 - k) =
      (m + 1) * ∑ k ∈ Finset.range (m + 2),
        (2 * k).choose k * (2 * (m + 1 - k)).choose (m + 1 - k) := by
    have href := sum_range_reflect_pair (fun a b : ℕ ↦
      a * (2 * a).choose a * (2 * b).choose b) (m + 1)
    calc 2 * ∑ k ∈ Finset.range (m + 2),
            k * (2 * k).choose k * (2 * (m + 1 - k)).choose (m + 1 - k)
      _ = (∑ k ∈ Finset.range (m + 2),
            k * (2 * k).choose k * (2 * (m + 1 - k)).choose (m + 1 - k)) +
          (∑ k ∈ Finset.range (m + 2),
            (m + 1 - k) * (2 * (m + 1 - k)).choose (m + 1 - k) * (2 * k).choose k) := by
          rw [href]; ring
      _ = ∑ k ∈ Finset.range (m + 2),
            (k * (2 * k).choose k * (2 * (m + 1 - k)).choose (m + 1 - k) +
            (m + 1 - k) * (2 * (m + 1 - k)).choose (m + 1 - k) * (2 * k).choose k) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.range (m + 2),
            (m + 1) * ((2 * k).choose k * (2 * (m + 1 - k)).choose (m + 1 - k)) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc k * (2 * k).choose k * (2 * (m + 1 - k)).choose (m + 1 - k) +
                (m + 1 - k) * (2 * (m + 1 - k)).choose (m + 1 - k) * (2 * k).choose k
            _ = (k + (m + 1 - k)) *
                  ((2 * k).choose k * (2 * (m + 1 - k)).choose (m + 1 - k)) := by ring
            _ = (m + 1) * ((2 * k).choose k * (2 * (m + 1 - k)).choose (m + 1 - k)) := by
                rw [Nat.add_sub_cancel' hk_le]
      _ = _ := by rw [← Finset.mul_sum]
  rw [sum_range_centralBinom_mul (m + 1),
    show 2 * (m + 1) = 1 + (2 * (m + 1) - 1) by omega, pow_add, pow_one] at hdouble
  linarith

/-- First-moment central-binomial convolution over `ℝ` for every $n \in \mathbb{N}$:
$\sum_{k=0}^n k \binom{2k}{k} \binom{2(n-k)}{n-k} = n 2^{2n-1}$. -/
theorem sum_range_mul_centralBinom_mul_real (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) * ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) =
      (n : ℝ) * (2 : ℝ) ^ (2 * (n : ℤ) - 1) := by
  rcases n with _ | m
  · simp
  · have hnat := congr_arg (Nat.cast : ℕ → ℝ) (sum_range_mul_centralBinom_mul_nat (Nat.succ_pos m))
    push_cast at hnat
    have hpow : (2 : ℝ) ^ (2 * (m + 1) - 1) = (2 : ℝ) ^ (2 * ((m + 1 : ℕ) : ℤ) - 1) := by
      rw [← zpow_natCast (2 : ℝ) (2 * (m + 1) - 1)]; congr 1; omega
    rw [← hpow]; push_cast; exact hnat

/-- Truncating the second-moment central-binomial convolution at $n - 1$ (`Finset.range n`) omits
the $k = n$ summand $n^2 \binom{2n}{n}$: at $n = 2$, the truncated sum equals $4 \ne 28$. -/
theorem sum_range_sq_mul_centralBinom_mul_real_ne_range_two :
    ∑ k ∈ Finset.range 2, (k : ℝ) ^ 2 * ((2 * k).choose k : ℝ) *
        ((2 * (2 - k)).choose (2 - k) : ℝ) ≠
      (2 : ℝ) * (3 * 2 + 1) * (2 : ℝ) ^ (2 * (2 : ℤ) - 3) := by
  norm_num [Finset.sum_range_succ, Nat.choose]

/-- Second-moment central-binomial convolution over `ℕ` for $2 \le n$:
$\sum_{k=0}^n k^2 \binom{2k}{k} \binom{2(n-k)}{n-k} = n (3n + 1) 2^{2n-3}$. -/
theorem sum_range_sq_mul_centralBinom_mul_nat {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) =
      n * (3 * n + 1) * 2 ^ (2 * n - 3) := by
  have hcross : ∑ k ∈ Finset.range (n + 1),
      (2 * k).choose k * (2 * (n - k)).choose (n - k) * k * (n - k) =
      n * (n - 1) * 2 ^ (2 * n - 3) := by
    rw [← sum_Icc_centralBinom_mul_mul_aux]; exact sum_Icc_centralBinom_mul_mul_nat hn
  have hfirst := sum_range_mul_centralBinom_mul_nat (by omega : 1 ≤ n)
  have hcast : ((∑ k ∈ Finset.range (n + 1),
      k ^ 2 * (2 * k).choose k * (2 * (n - k)).choose (n - k) : ℕ) : ℝ) =
      ((n * (3 * n + 1) * 2 ^ (2 * n - 3) : ℕ) : ℝ) := by
    have hsplit : ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) ^ 2 * ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) =
        (n : ℝ) * ∑ k ∈ Finset.range (n + 1),
          (k : ℝ) * ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) -
        ∑ k ∈ Finset.range (n + 1),
          ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) *
          (k : ℝ) * ((n - k : ℕ) : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.cast_sub hk_le]; ring
    have hc1 := congr_arg (Nat.cast : ℕ → ℝ) hfirst
    have hc2 := congr_arg (Nat.cast : ℕ → ℝ) hcross
    push_cast at hc1 hc2 ⊢
    rw [hsplit, hc1, hc2, Nat.cast_sub (by omega : 1 ≤ n)]
    have hpow : (2 : ℝ) ^ (2 * n - 1) = 4 * (2 : ℝ) ^ (2 * n - 3) := by
      rw [show 2 * n - 1 = 2 + (2 * n - 3) by omega, pow_add]; norm_num
    rw [hpow]; ring
  exact Nat.cast_injective hcast

/-- Second-moment central-binomial convolution over `ℝ` for every $n \in \mathbb{N}$:
$\sum_{k=0}^n k^2 \binom{2k}{k} \binom{2(n-k)}{n-k} = n (3n + 1) 2^{2n-3}$. -/
theorem sum_range_sq_mul_centralBinom_mul_real (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        (k : ℝ) ^ 2 * ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) =
      (n : ℝ) * (3 * (n : ℝ) + 1) * (2 : ℝ) ^ (2 * (n : ℤ) - 3) := by
  rcases le_or_gt 2 n with hn | hn
  · have hnat := congr_arg (Nat.cast : ℕ → ℝ) (sum_range_sq_mul_centralBinom_mul_nat hn)
    push_cast at hnat
    have hpow : (2 : ℝ) ^ (2 * n - 3) = (2 : ℝ) ^ (2 * (n : ℤ) - 3) := by
      rw [← zpow_natCast (2 : ℝ) (2 * n - 3)]; congr 1; omega
    rw [← hpow]
    exact hnat
  · interval_cases n <;> norm_num [Finset.sum_range_succ]

private noncomputable def fourPowPS : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun m ↦ Polynomial.C ((2 : ℝ) ^ (2 * m))

private lemma coeff_fourPowPS (m : ℕ) :
    PowerSeries.coeff m fourPowPS = Polynomial.C ((2 : ℝ) ^ (2 * m)) := by
  rw [fourPowPS, PowerSeries.coeff_mk]

private lemma coeff_X_mul_eq {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * f) =
      if n = 0 then 0 else PowerSeries.coeff (n - 1) f := by
  rcases n with _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · simp [PowerSeries.coeff_succ_X_mul]

private lemma one_sub_four_X_mul_fourPowPS :
    (PowerSeries.C (1 : Polynomial ℝ) - PowerSeries.C (4 : Polynomial ℝ) * PowerSeries.X) *
      fourPowPS = 1 := by
  ext1 n
  rw [sub_mul, map_sub, show (PowerSeries.C (1 : Polynomial ℝ)) = 1 from map_one _, one_mul,
    mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq]
  rcases n with _ | m
  · simp [coeff_fourPowPS]
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, coeff_fourPowPS, PowerSeries.coeff_one]
    rw [show (4 : Polynomial ℝ) = Polynomial.C 4 by rfl, ← map_mul, ← map_sub,
      Polynomial.C_eq_zero]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring

private lemma coeff_fourPowPS_pow (k m : ℕ) :
    PowerSeries.coeff m (fourPowPS ^ (k + 1)) =
      Polynomial.C ((2 : ℝ) ^ (2 * m) * ((m + k).choose k : ℝ)) := by
  induction k generalizing m with
  | zero => simp [coeff_fourPowPS]
  | succ k ih =>
    rw [pow_succ, coeff_mul_eq_sum_range]
    have hsum : ∑ j ∈ Finset.range (m + 1),
        PowerSeries.coeff j (fourPowPS ^ (k + 1)) * PowerSeries.coeff (m - j) fourPowPS =
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.C ((2 : ℝ) ^ (2 * m)) * Polynomial.C (((j + k).choose k : ℝ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [ih j, coeff_fourPowPS, ← map_mul, ← map_mul]
      congr 1
      calc ((2 : ℝ) ^ (2 * j) * ((j + k).choose k : ℝ)) * (2 : ℝ) ^ (2 * (m - j))
        _ = (2 ^ (2 * j) * 2 ^ (2 * (m - j))) * ((j + k).choose k : ℝ) := by ring
        _ = _ := by rw [mul_two_pow_sub_mul j m hj_le]
    rw [hsum, ← Finset.mul_sum, ← map_sum, ← map_mul]
    congr 2
    clear ih hsum
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm]
      have heq : (m + 1 + (k + 1)).choose (k + 1) =
          (m + (k + 1)).choose (k + 1) + (m + 1 + k).choose k := by
        rw [show m + 1 + (k + 1) = (m + k + 1) + 1 by omega,
          show m + (k + 1) = m + k + 1 by omega, show m + 1 + k = m + k + 1 by omega]
        rw [Nat.choose_succ_succ (m + k + 1) k]; ring
      have hc2 := congr_arg (Nat.cast : ℕ → ℝ) heq
      push_cast at hc2; exact hc2.symm

private lemma coeff_gould_basis (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * fourPowPS ^ (k + 1)) =
      if k ≤ n then Polynomial.C ((2 : ℝ) ^ (2 * (n - k)) * (n.choose k : ℝ)) else 0 := by
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkn))]
    have hx : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.X ^ k : PowerSeries (Polynomial ℝ)) =
        if m = k then 1 else 0 := fun m ↦ PowerSeries.coeff_X_pow m k
    rw [coeff_mul_eq_sum_range]
    have hsingle : ∀ j ∈ Finset.range (n + 1), j ≠ k →
        PowerSeries.coeff j (PowerSeries.X ^ k : PowerSeries (Polynomial ℝ)) *
          PowerSeries.coeff (n - j) (fourPowPS ^ (k + 1)) = 0 := fun j _ hj ↦ by
      rw [hx j, ite_eq_right_iff.mpr (fun h ↦ False.elim (hj h)), zero_mul]
    rw [Finset.sum_eq_single k hsingle (fun hk ↦ False.elim (hk (Finset.mem_range.mpr (by omega)))),
      hx k, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)), one_mul, coeff_fourPowPS_pow,
      Nat.sub_add_cancel hkn]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkn h)), coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_ne : j ≠ k := by omega
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ False.elim (hj_ne h)), zero_mul]

private lemma coeff_X_mul_pow_gt {R : Type*} [CommRing R] (f : PowerSeries R) (k n : ℕ)
    (hn : n < k) : PowerSeries.coeff n ((PowerSeries.X * f) ^ k) = 0 := by
  rw [mul_pow, coeff_mul_eq_sum_range]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)), zero_mul]

private noncomputable def gouldLHS (T : Polynomial ℝ) : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((2 : ℝ) ^ (2 * (n - k)) * (n.choose k : ℝ) * ((2 * k).choose k : ℝ)) * T ^ k

private noncomputable def gouldRHS (T : Polynomial ℝ) : PowerSeries (Polynomial ℝ) :=
  (PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ)) * (1 + T) ^ k) *
    (PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ)))

private lemma gould_sq_identity_aux (T : Polynomial ℝ) :
    gouldLHS T * gouldLHS T = gouldRHS T * gouldRHS T := by
  set D1 : PowerSeries (Polynomial ℝ) :=
    PowerSeries.C (1 : Polynomial ℝ) - PowerSeries.C (4 : Polynomial ℝ) * PowerSeries.X
  set D2 : PowerSeries (Polynomial ℝ) :=
    PowerSeries.C (1 : Polynomial ℝ) - PowerSeries.C (4 * (1 + T)) * PowerSeries.X
  have hD1W : D1 * fourPowPS = 1 := one_sub_four_X_mul_fourPowPS
  have hRHS_sq : gouldRHS T * gouldRHS T =
      (PowerSeries.mk fun n ↦ Polynomial.C ((2 : ℝ) ^ (2 * n)) * (1 + T) ^ n) * fourPowPS := by
    have h1 : (PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ)) * (1 + T) ^ k) *
        (PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ)) * (1 + T) ^ k) =
        PowerSeries.mk fun n ↦ Polynomial.C ((2 : ℝ) ^ (2 * n)) * (1 + T) ^ n := by
      ext n; rw [coeff_mul_eq_sum_range, PowerSeries.coeff_mk]
      simp_rw [PowerSeries.coeff_mk]
      have hsplit : ∑ k ∈ Finset.range (n + 1),
          (Polynomial.C ((2 * k).choose k : ℝ) * (1 + T) ^ k) *
          (Polynomial.C ((2 * (n - k)).choose (n - k) : ℝ) * (1 + T) ^ (n - k)) =
          (∑ k ∈ Finset.range (n + 1),
            Polynomial.C (((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ))) *
            (1 + T) ^ n := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc (Polynomial.C ((2 * k).choose k : ℝ) * (1 + T) ^ k) *
              (Polynomial.C ((2 * (n - k)).choose (n - k) : ℝ) * (1 + T) ^ (n - k))
          _ = Polynomial.C (((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ)) *
                ((1 + T) ^ k * (1 + T) ^ (n - k)) := by rw [map_mul]; ring
          _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hk_le]
      rw [hsplit, ← map_sum]
      have h := congr_arg (Nat.cast : ℕ → ℝ) (sum_range_centralBinom_mul n)
      push_cast at h; rw [h]
    have h2 : (PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ))) *
        (PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ))) = fourPowPS := by
      ext n; rw [coeff_mul_eq_sum_range, coeff_fourPowPS]
      simp_rw [PowerSeries.coeff_mk, ← map_mul, ← map_sum]
      have h := congr_arg (Nat.cast : ℕ → ℝ) (sum_range_centralBinom_mul n)
      push_cast at h; rw [h]
    calc gouldRHS T * gouldRHS T
      _ = ((PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ)) * (1 + T) ^ k) *
            (PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ)) * (1 + T) ^ k)) *
          ((PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ))) *
            (PowerSeries.mk fun k ↦ Polynomial.C (((2 * k).choose k : ℝ)))) := by
          dsimp [gouldRHS]; ring
      _ = _ := by rw [h1, h2]
  have hD2W : D2 * (PowerSeries.mk fun n ↦ Polynomial.C ((2 : ℝ) ^ (2 * n)) * (1 + T) ^ n) = 1 := by
    ext1 n; dsimp [D2]; rw [sub_mul, map_sub,
      show (PowerSeries.C (1 : Polynomial ℝ)) = 1 from map_one _, one_mul,
      mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_eq]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      rw [show (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) by
        rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; norm_num,
        map_mul, show Polynomial.C (4 : ℝ) = (4 : Polynomial ℝ) by rfl, pow_succ]
      ring
  have hD12_RHS : D1 * D2 * (gouldRHS T * gouldRHS T) = 1 := by
    rw [hRHS_sq]
    calc D1 * D2 * ((PowerSeries.mk fun n ↦ Polynomial.C ((2 : ℝ) ^ (2 * n)) * (1 + T) ^ n) *
          fourPowPS)
      _ = (D1 * fourPowPS) *
          (D2 * (PowerSeries.mk fun n ↦ Polynomial.C ((2 : ℝ) ^ (2 * n)) * (1 + T) ^ n)) := by ring
      _ = 1 := by rw [hD1W, hD2W, mul_one]
  suffices hD12_LHS : D1 * D2 * (gouldLHS T * gouldLHS T) = 1 by
    calc gouldLHS T * gouldLHS T =
          (D1 * D2 * (gouldRHS T * gouldRHS T)) * (gouldLHS T * gouldLHS T) := by
          rw [hD12_RHS, one_mul]
      _ = (D1 * D2 * (gouldLHS T * gouldLHS T)) * (gouldRHS T * gouldRHS T) := by ring
      _ = gouldRHS T * gouldRHS T := by rw [hD12_LHS, one_mul]
  ext1 N
  set V : PowerSeries (Polynomial ℝ) := PowerSeries.X * fourPowPS
  set S : PowerSeries (Polynomial ℝ) := ∑ k ∈ Finset.range (N + 1),
    PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) * V ^ k
  have hL_trunc : gouldLHS T =
      (∑ k ∈ Finset.range (N + 1),
        PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
          (PowerSeries.X ^ k * fourPowPS ^ (k + 1))) +
      (gouldLHS T - ∑ k ∈ Finset.range (N + 1),
        PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
          (PowerSeries.X ^ k * fourPowPS ^ (k + 1))) := by ring
  have hmatch : ∀ n ≤ N, PowerSeries.coeff n (gouldLHS T) = PowerSeries.coeff n
      (∑ k ∈ Finset.range (N + 1),
        PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
          (PowerSeries.X ^ k * fourPowPS ^ (k + 1))) := fun n hn ↦ by
    rw [gouldLHS, PowerSeries.coeff_mk, map_sum]
    simp_rw [PowerSeries.coeff_C_mul, coeff_gould_basis]
    have hsplit : ∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((2 * k).choose k : ℝ) * T ^ k *
          (if k ≤ n then Polynomial.C ((2 : ℝ) ^ (2 * (n - k)) * (n.choose k : ℝ)) else 0) =
        ∑ k ∈ Finset.range (n + 1),
          Polynomial.C ((2 * k).choose k : ℝ) * T ^ k *
            Polynomial.C ((2 : ℝ) ^ (2 * (n - k)) * (n.choose k : ℝ)) := by
      have hsub : Finset.range (n + 1) ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub (fun k hk1 hk2 ↦ by
        rw [Finset.mem_range] at hk1 hk2
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk2 (by omega))), mul_zero])]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_left_iff.mpr
        (fun h ↦ False.elim (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_mul]; ring
  have hD1L : ∀ n ≤ N,
      PowerSeries.coeff n (D1 * gouldLHS T) = PowerSeries.coeff n S := fun n hn ↦ by
    have hrem : ∀ m ≤ N, PowerSeries.coeff m (gouldLHS T -
        ∑ k ∈ Finset.range (N + 1),
          PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
            (PowerSeries.X ^ k * fourPowPS ^ (k + 1))) = 0 := fun m hm ↦ by
      rw [map_sub, hmatch m hm, sub_self]
    have hD1R : PowerSeries.coeff n (D1 * (gouldLHS T -
        ∑ k ∈ Finset.range (N + 1),
          PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
            (PowerSeries.X ^ k * fourPowPS ^ (k + 1)))) = 0 := by
      rw [coeff_mul_eq_sum_range]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hrem (n - j) (by omega), mul_zero]
    have hD1S : D1 * ∑ k ∈ Finset.range (N + 1),
        PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
          (PowerSeries.X ^ k * fourPowPS ^ (k + 1)) = S := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      calc D1 * (PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
            (PowerSeries.X ^ k * fourPowPS ^ (k + 1)))
        _ = PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
              (PowerSeries.X ^ k * fourPowPS ^ k * (D1 * fourPowPS)) := by
            rw [pow_succ]; ring
        _ = PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) * V ^ k := by
            rw [hD1W, mul_one, mul_pow]
    calc PowerSeries.coeff n (D1 * gouldLHS T)
      _ = PowerSeries.coeff n (D1 * ((∑ k ∈ Finset.range (N + 1),
            PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
              (PowerSeries.X ^ k * fourPowPS ^ (k + 1))) +
            (gouldLHS T - ∑ k ∈ Finset.range (N + 1),
              PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ)) * T ^ k) *
                (PowerSeries.X ^ k * fourPowPS ^ (k + 1))))) := by rw [← hL_trunc]
      _ = PowerSeries.coeff n S + PowerSeries.coeff n (D1 * (gouldLHS T - _)) := by
          rw [mul_add, map_add, hD1S]
      _ = PowerSeries.coeff n S := by rw [hD1R, add_zero]
  set G : PowerSeries (Polynomial ℝ) :=
    ∑ m ∈ Finset.range (N + 1), PowerSeries.C (Polynomial.C ((2 : ℝ) ^ (2 * m)) * T ^ m) * V ^ m
  have hS_sq_diff : ∀ n ≤ N, PowerSeries.coeff n (S * S) = PowerSeries.coeff n G := fun n hn ↦ by
    have hss : S * S = ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        PowerSeries.C (Polynomial.C (((2 * p.1).choose p.1 : ℝ) *
          ((2 * p.2).choose p.2 : ℝ)) * T ^ (p.1 + p.2)) * V ^ (p.1 + p.2) := by
      dsimp [S]; rw [Finset.sum_mul, Finset.sum_product]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_mul_mul_comm, ← map_mul, ← pow_add]; congr 2; rw [map_mul]; ring
    have hsplit : S * S = G +
        ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ N < p.1 + p.2),
          PowerSeries.C (Polynomial.C (((2 * p.1).choose p.1 : ℝ) *
            ((2 * p.2).choose p.2 : ℝ)) * T ^ (p.1 + p.2)) * V ^ (p.1 + p.2) := by
      rw [hss, ← Finset.sum_filter_add_sum_filter_not
        (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) (fun p ↦ p.1 + p.2 ≤ N)]
      have hnot : (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p ↦ ¬ p.1 + p.2 ≤ N) =
          (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ N < p.1 + p.2) := by
        ext p; simp only [Finset.mem_filter, not_le]
      rw [hnot]; congr 1
      have hfib : ∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
            (fun p ↦ p.1 + p.2 ≤ N),
          PowerSeries.C (Polynomial.C (((2 * p.1).choose p.1 : ℝ) *
            ((2 * p.2).choose p.2 : ℝ)) * T ^ (p.1 + p.2)) * V ^ (p.1 + p.2) =
          ∑ m ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal m,
            PowerSeries.C (Polynomial.C (((2 * p.1).choose p.1 : ℝ) *
              ((2 * p.2).choose p.2 : ℝ)) * T ^ (p.1 + p.2)) * V ^ (p.1 + p.2) := by
        rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun p hp1 hp2 ↦
          hab (by rw [Finset.mem_antidiagonal] at hp1 hp2; omega))]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_biUnion, Finset.mem_antidiagonal]
        constructor
        · rintro ⟨⟨_, _⟩, hle⟩; exact ⟨p.1 + p.2, by omega, rfl⟩
        · rintro ⟨m, hm, rfl⟩; refine ⟨⟨by omega, by omega⟩, by omega⟩
      rw [hfib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have had : ∑ p ∈ Finset.antidiagonal m,
          PowerSeries.C (Polynomial.C (((2 * p.1).choose p.1 : ℝ) *
            ((2 * p.2).choose p.2 : ℝ)) * T ^ (p.1 + p.2)) * V ^ (p.1 + p.2) =
          (∑ k ∈ Finset.range (m + 1),
            PowerSeries.C (Polynomial.C (((2 * k).choose k : ℝ) *
              ((2 * (m - k)).choose (m - k) : ℝ)) * T ^ m)) * V ^ m := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.add_sub_cancel' hk_le]
      rw [had, ← map_sum, ← Finset.sum_mul, ← map_sum]
      have hconv := congr_arg (Nat.cast : ℕ → ℝ) (sum_range_centralBinom_mul m)
      push_cast at hconv; rw [hconv]
    rw [hsplit, map_add]
    have htail : PowerSeries.coeff n
        (∑ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ N < p.1 + p.2),
          PowerSeries.C (Polynomial.C (((2 * p.1).choose p.1 : ℝ) *
            ((2 * p.2).choose p.2 : ℝ)) * T ^ (p.1 + p.2)) * V ^ (p.1 + p.2)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      rw [PowerSeries.coeff_C_mul, coeff_X_mul_pow_gt fourPowPS (p.1 + p.2) n (by omega),
        mul_zero]
    rw [htail, add_zero]
  have hD2W_V : D2 * fourPowPS = PowerSeries.C (1 : Polynomial ℝ) - PowerSeries.C (4 * T) * V := by
    have hsub : D2 = D1 - PowerSeries.C (4 * T) * PowerSeries.X := by
      dsimp [D1, D2]
      rw [show (4 * (1 + T) : Polynomial ℝ) = 4 + 4 * T by ring, map_add, add_mul,
        sub_add_eq_sub_sub]
    calc D2 * fourPowPS = (D1 - PowerSeries.C (4 * T) * PowerSeries.X) * fourPowPS := by rw [hsub]
      _ = D1 * fourPowPS - PowerSeries.C (4 * T) * V := by dsimp [V]; ring
      _ = PowerSeries.C (1 : Polynomial ℝ) - PowerSeries.C (4 * T) * V := by rw [hD1W, map_one]
  have hgeom : (PowerSeries.C (1 : Polynomial ℝ) - PowerSeries.C (4 * T) * V) * G =
      1 - (PowerSeries.C (4 * T) * V) ^ (N + 1) := by
    set R : PowerSeries (Polynomial ℝ) := PowerSeries.C (4 * T) * V
    have hG_eq : G = ∑ m ∈ Finset.range (N + 1), R ^ m := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hterm : (4 * T) ^ m = Polynomial.C ((2 : ℝ) ^ (2 * m)) * T ^ m := by
        rw [mul_pow, show (4 : Polynomial ℝ) = Polynomial.C (4 : ℝ) by rfl, ← map_pow]
        congr 1; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      calc PowerSeries.C (Polynomial.C ((2 : ℝ) ^ (2 * m)) * T ^ m) * V ^ m
        _ = PowerSeries.C ((4 * T) ^ m) * V ^ m := by rw [hterm]
        _ = (PowerSeries.C (4 * T)) ^ m * V ^ m := by rw [map_pow]
        _ = R ^ m := by dsimp [R]; rw [← mul_pow]
    rw [hG_eq, map_one, one_sub_mul]
    have hr : ∑ m ∈ Finset.range (N + 1), R * R ^ m = ∑ m ∈ Finset.range (N + 1), R ^ (m + 1) :=
      Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ']
    rw [Finset.mul_sum, hr, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun m ↦ R ^ m) (N + 1), pow_zero]
  have hD2W_coeff : PowerSeries.coeff N
      ((D2 * fourPowPS) * (D1 * gouldLHS T) * (D1 * gouldLHS T)) =
      PowerSeries.coeff N (1 : PowerSeries (Polynomial ℝ)) := by
    have h_eq : ∀ n ≤ N, PowerSeries.coeff n ((D1 * gouldLHS T) * (D1 * gouldLHS T)) =
        PowerSeries.coeff n G := fun n hn ↦ by
      rw [coeff_mul_eq_sum_range]
      have hs : ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (D1 * gouldLHS T) * PowerSeries.coeff (n - k) (D1 * gouldLHS T) =
          PowerSeries.coeff n (S * S) := by
        rw [coeff_mul_eq_sum_range]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [hD1L k (by omega), hD1L (n - k) (by omega)]
      rw [hs, hS_sq_diff n hn]
    rw [mul_assoc, coeff_mul_eq_sum_range]
    have hs1 : ∑ k ∈ Finset.range (N + 1),
        PowerSeries.coeff k (D2 * fourPowPS) *
          PowerSeries.coeff (N - k) ((D1 * gouldLHS T) * (D1 * gouldLHS T)) =
        PowerSeries.coeff N ((D2 * fourPowPS) * G) := by
      rw [coeff_mul_eq_sum_range]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [h_eq (N - k) (by omega)]
    rw [hs1, hD2W_V, hgeom, map_sub, mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
      coeff_X_mul_pow_gt fourPowPS (N + 1) N (Nat.lt_succ_self N), mul_zero, sub_zero]
  have hL_rel : (D1 * D2) * (gouldLHS T * gouldLHS T) * (D1 * fourPowPS) =
      (D2 * fourPowPS) * (D1 * gouldLHS T) * (D1 * gouldLHS T) := by ring
  have hL_eq : PowerSeries.coeff N (D1 * D2 * (gouldLHS T * gouldLHS T)) =
      PowerSeries.coeff N ((D2 * fourPowPS) * (D1 * gouldLHS T) * (D1 * gouldLHS T)) := by
    rw [← hL_rel, hD1W, mul_one]
  exact hL_eq.trans hD2W_coeff

/-- Gould's central-binomial polynomial transformation for every $n \in \mathbb{N}$ and
$t \in \mathbb{R}$:
$\sum_{k=0}^n 2^{2(n-k)} \binom{n}{k} \binom{2k}{k} t^k =
  \sum_{k=0}^n \binom{2k}{k} \binom{2(n-k)}{n-k} (1+t)^k$. -/
theorem gould_centralBinom_polynomial_identity (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1),
        (2 : ℝ) ^ (2 * (n - k)) * (n.choose k : ℝ) * ((2 * k).choose k : ℝ) * t ^ k =
      ∑ k ∈ Finset.range (n + 1),
        ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) * (1 + t) ^ k := by
  set L := gouldLHS Polynomial.X
  set R := gouldRHS Polynomial.X
  have hsq : L * L = R * R := gould_sq_identity_aux Polynomial.X
  have hdiff : (L - R) * (L + R) = 0 := by
    calc (L - R) * (L + R) = L * L - R * R := by ring
      _ = 0 := by rw [hsq, sub_self]
  have hunit : IsUnit (PowerSeries.constantCoeff (L + R)) := by
    have hL0 : PowerSeries.constantCoeff L = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [L, gouldLHS]
    have hR0 : PowerSeries.constantCoeff R = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [R, gouldRHS]
    rw [map_add, hL0, hR0, one_add_one_eq_two]
    exact ⟨⟨(2 : Polynomial ℝ), Polynomial.C (1 / 2),
      by ext k; rcases k with _ | k <;> simp [Polynomial.coeff_C, Polynomial.coeff_one],
      by ext k; rcases k with _ | k <;> simp [Polynomial.coeff_C, Polynomial.coeff_one]⟩,
      rfl⟩
  have hinv : IsUnit (L + R) := PowerSeries.isUnit_iff_constantCoeff.mpr hunit
  have hLR : L = R := sub_eq_zero.mp (hinv.mul_left_eq_zero.mp hdiff)
  have hcoeff := congr_arg (fun f ↦ (PowerSeries.coeff n f).eval t) hLR
  have hl : (PowerSeries.coeff n L).eval t = ∑ k ∈ Finset.range (n + 1),
      (2 : ℝ) ^ (2 * (n - k)) * (n.choose k : ℝ) * ((2 * k).choose k : ℝ) * t ^ k := by
    dsimp [L, gouldLHS]
    rw [PowerSeries.coeff_mk, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coe_evalRingHom]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  have hr : (PowerSeries.coeff n R).eval t = ∑ k ∈ Finset.range (n + 1),
      ((2 * k).choose k : ℝ) * ((2 * (n - k)).choose (n - k) : ℝ) * (1 + t) ^ k := by
    dsimp [R, gouldRHS]
    rw [coeff_mul_eq_sum_range, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C]
    ring
  linarith

end Papers.arxiv_2505_11575

end
