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

public import Papers.arxiv_2504_05766.Defs

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1 Identities and Elementary Bounds for Binomial Raw Moments

This module formalizes the Section 1 identities and elementary upper and lower bounds in
Kalle Leppälä, *On raw moments of the binomial distribution* (`arXiv:2504.05766`,
`moments.tex:50-82`), including:
- the finite binomial sum representation and normalized equation `(LHS)`,
- the trivial upper bound `𝔼(R^k) ≤ n^k` and Jensen lower bound `(n p)^k ≤ 𝔼(R^k)`,
- Knoblauch's Stirling-number formula `(RHS)` and sample-size probability weights,
- the improved upper bound `𝔼(R^k) ≤ n^k p`, the expected sample size
  `𝔼(S) = n (1 - (1 - 1/n)^k)`, and the Jensen lower bound
  `n^k p^(n (1 - (1 - 1/n)^k)) ≤ 𝔼(R^k)`,
- comparison with `(n p)^k` via Bernoulli's inequality and the asymptotic lower bound with
  `(e + ε)^(-k/n)`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2504_05766

public section

open scoped unitInterval

private lemma sum_binomial_weights (n : ℕ) (p : I) :
    ∑ i ∈ Finset.Iic n, (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) = 1 := by
  have hIic : Finset.Iic n = Finset.range (n + 1) := by
    ext i
    simp [Finset.mem_Iic, Finset.mem_range]
  rw [hIic]
  have hpow := add_pow (p : ℝ) (1 - (p : ℝ)) n
  have hone : ((p : ℝ) + (1 - (p : ℝ))) ^ n = 1 := by ring_nf
  rw [hone] at hpow
  calc
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i)
        = ∑ i ∈ Finset.range (n + 1), (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * (n.choose i : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
    _ = 1 := hpow.symm

private lemma choose_mul_descFactorial (n i j : ℕ) (hji : j ≤ i) (hin : i ≤ n) :
    n.choose i * i.descFactorial j = n.descFactorial j * (n - j).choose (i - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : n.choose i * i.descFactorial j = n.descFactorial j * (n - j).choose (i - j) :=
      ih (by omega)
    have hchoose : (i - j) * (n - j).choose (i - j) =
        (n - j) * (n - (j + 1)).choose (i - (j + 1)) := by
      have ha : n - j = (n - (j + 1)) + 1 := by omega
      have hb : i - j = (i - (j + 1)) + 1 := by omega
      rw [ha, hb, mul_comm]
      exact (Nat.add_one_mul_choose_eq (n - (j + 1)) (i - (j + 1))).symm
    rw [Nat.descFactorial_succ i j, Nat.descFactorial_succ n j]
    calc
      n.choose i * ((i - j) * i.descFactorial j)
          = (i - j) * (n.choose i * i.descFactorial j) := by ring
      _ = (i - j) * (n.descFactorial j * (n - j).choose (i - j)) := by rw [h1]
      _ = n.descFactorial j * ((i - j) * (n - j).choose (i - j)) := by ring
      _ = n.descFactorial j * ((n - j) * (n - (j + 1)).choose (i - (j + 1))) := by rw [hchoose]
      _ = (n - j) * n.descFactorial j * (n - (j + 1)).choose (i - (j + 1)) := by ring

private lemma sum_binomial_mul_descFactorial (n j : ℕ) (p : I) :
    ∑ i ∈ Finset.Iic n,
        (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * (i.descFactorial j : ℝ) =
      (n.descFactorial j : ℝ) * (p : ℝ) ^ j := by
  by_cases hjn : j ≤ n
  · have hsplit :
        ∑ i ∈ Finset.Iic n,
            (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * (i.descFactorial j : ℝ) =
          ∑ i ∈ Finset.Icc j n,
            (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * (i.descFactorial j : ℝ) := by
      symm
      refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hnot ↦ ?_)
      · simp only [Finset.mem_Icc, Finset.mem_Iic] at hi ⊢
        exact hi.2
      · simp only [Finset.mem_Iic, Finset.mem_Icc, not_and] at hi hnot
        have hij : i < j := by omega
        simp [Nat.descFactorial_eq_zero_iff_lt.mpr hij]
    rw [hsplit]
    have hreindex :
        ∑ i ∈ Finset.Icc j n,
            (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * (i.descFactorial j : ℝ) =
          ∑ m ∈ Finset.Iic (n - j),
            (n.descFactorial j : ℝ) * (p : ℝ) ^ j *
              (((n - j).choose m : ℝ) * (p : ℝ) ^ m * (1 - p : ℝ) ^ ((n - j) - m)) := by
      refine Finset.sum_bij (fun i _ ↦ i - j) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
        (fun m hm ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Finset.mem_Icc, Finset.mem_Iic] at hi ⊢
        omega
      · simp only [Finset.mem_Icc] at hi₁ hi₂
        omega
      · refine ⟨m + j, ?_, by omega⟩
        simp only [Finset.mem_Iic, Finset.mem_Icc] at hm ⊢
        omega
      · simp only [Finset.mem_Icc] at hi
        have hcd : ((n.choose i : ℝ) * (i.descFactorial j : ℝ)) =
            (n.descFactorial j : ℝ) * ((n - j).choose (i - j) : ℝ) := by
          exact_mod_cast choose_mul_descFactorial n i j hi.1 hi.2
        have hpow : (p : ℝ) ^ i = (p : ℝ) ^ j * (p : ℝ) ^ (i - j) := by
          rw [← pow_add, Nat.add_sub_of_le hi.1]
        have hsub : n - i = (n - j) - (i - j) := by omega
        rw [hsub, hpow]
        calc
          (n.choose i : ℝ) * ((p : ℝ) ^ j * (p : ℝ) ^ (i - j)) *
              (1 - p : ℝ) ^ ((n - j) - (i - j)) * (i.descFactorial j : ℝ)
              = ((n.choose i : ℝ) * (i.descFactorial j : ℝ)) * (p : ℝ) ^ j *
                  (p : ℝ) ^ (i - j) * (1 - p : ℝ) ^ ((n - j) - (i - j)) := by ring
          _ = ((n.descFactorial j : ℝ) * ((n - j).choose (i - j) : ℝ)) * (p : ℝ) ^ j *
                (p : ℝ) ^ (i - j) * (1 - p : ℝ) ^ ((n - j) - (i - j)) := by rw [hcd]
          _ = (n.descFactorial j : ℝ) * (p : ℝ) ^ j *
                (((n - j).choose (i - j) : ℝ) * (p : ℝ) ^ (i - j) *
                  (1 - p : ℝ) ^ ((n - j) - (i - j))) := by ring
    rw [hreindex, ← Finset.mul_sum, sum_binomial_weights, mul_one]
  · have hlt : n < j := by omega
    have hzero : ∀ i ∈ Finset.Iic n, i.descFactorial j = 0 := fun i hi ↦
      Nat.descFactorial_eq_zero_iff_lt.mpr (by simp only [Finset.mem_Iic] at hi; omega)
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
    simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [hzero i hi]

private lemma sum_stirlingSecond_mul_descFactorial_Icc (n k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 (min k n),
        (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) = (n : ℝ) ^ k := by
  have hnat : (n : ℝ) ^ k =
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) := by
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n k
  rw [hnat]
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
    omega
  · simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hj hnot
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.stirlingSecond_succ_zero]
    · have hnj : n < j := by omega
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hnj]

private lemma mul_descFactorial_add_eq (n j : ℕ) (hn : 1 ≤ n) :
    j * n.descFactorial j + n * (n - 1).descFactorial j = n * n.descFactorial j := by
  rcases j with _ | m
  · simp
  · by_cases hmn : m + 1 ≤ n
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      change (m + 1) * (n' + 1).descFactorial (m + 1) + (n' + 1) * n'.descFactorial (m + 1) =
        (n' + 1) * (n' + 1).descFactorial (m + 1)
      rw [Nat.succ_descFactorial_succ n' m, Nat.descFactorial_succ n' m]
      have hadd : (m + 1) + (n' - m) = n' + 1 := by omega
      calc
        (m + 1) * ((n' + 1) * n'.descFactorial m) +
            (n' + 1) * ((n' - m) * n'.descFactorial m)
            = ((m + 1) + (n' - m)) * ((n' + 1) * n'.descFactorial m) := by ring
        _ = (n' + 1) * ((n' + 1) * n'.descFactorial m) := by rw [hadd]
    · have h1 : n.descFactorial (m + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have h2 : (n - 1).descFactorial (m + 1) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h1, h2]
      simp

private lemma convexOn_exp_mul (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (x * c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := convexOn_exp.2 (Set.mem_univ (x * c)) (Set.mem_univ (y * c)) ha hb hab
  simpa only [smul_eq_mul, add_mul, mul_assoc] using h

/-- Finite binomial sum expansion for the `k`-th raw moment `𝔼(R^k)`. -/
theorem binomialRawMoment_eq_sum (n k : ℕ) (p : I) :
    binomialRawMoment n k p =
      ∑ i ∈ Finset.Iic n,
        (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * (i : ℝ) ^ k := by
  rw [binomialRawMoment_def, ProbabilityTheory.integral_binomial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_mul]

/-- Normalized `k`-th raw moment `𝔼(R^k) / n^k` as a finite binomial sum. -/
theorem binomialRawMoment_div_pow_eq_sum {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (p : I) :
    binomialRawMoment n k p / (n : ℝ) ^ k =
      ∑ i ∈ Finset.Iic n,
        (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * ((i : ℝ) / n) ^ k := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk : (n : ℝ) ^ k ≠ 0 := (pow_pos hnpos k).ne'
  rw [div_eq_iff hnk, binomialRawMoment_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow]
  field_simp [hnk]

/-- Trivial upper bound `𝔼(R^k) ≤ n^k`. -/
theorem binomialRawMoment_le_pow (n k : ℕ) (p : I) :
    binomialRawMoment n k p ≤ (n : ℝ) ^ k := by
  rw [binomialRawMoment_eq_sum]
  calc
    ∑ i ∈ Finset.Iic n,
        (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * (i : ℝ) ^ k
        ≤ ∑ i ∈ Finset.Iic n,
            (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * (n : ℝ) ^ k := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hw : 0 ≤ (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) :=
            ProbabilityTheory.binomial_nonneg
          have hpow : (i : ℝ) ^ k ≤ (n : ℝ) ^ k := by
            have hin : (i : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast Finset.mem_Iic.mp hi
            gcongr
          exact mul_le_mul_of_nonneg_left hpow hw
    _ = (∑ i ∈ Finset.Iic n,
            (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i)) * (n : ℝ) ^ k := by
          rw [Finset.sum_mul]
    _ = (n : ℝ) ^ k := by rw [sum_binomial_weights, one_mul]

/-- Trivial Jensen lower bound `(n p)^k ≤ 𝔼(R^k)`. -/
theorem pow_mul_le_binomialRawMoment (n k : ℕ) (p : I) :
    ((n : ℝ) * p) ^ k ≤ binomialRawMoment n k p := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ k) := convexOn_pow k
  have hjensen := hconv.map_sum_le
    (t := Finset.Iic n)
    (w := fun i ↦ (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i))
    (p := fun i : ℕ ↦ (i : ℝ))
    (fun i _ ↦ ProbabilityTheory.binomial_nonneg)
    (sum_binomial_weights n p)
    (fun i _ ↦ Nat.cast_nonneg i)
  have hmean :
      ∑ i ∈ Finset.Iic n,
          ((n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i)) * (i : ℝ) = (n : ℝ) * p := by
    have h1 := sum_binomial_mul_descFactorial n 1 p
    simpa [Nat.descFactorial_one, pow_one] using h1
  simp only [smul_eq_mul] at hjensen
  rw [hmean] at hjensen
  simpa only [binomialRawMoment_eq_sum] using hjensen

/-- Knoblauch's Stirling-number expansion for `𝔼(R^k)`:
`𝔼(R^k) = ∑_{j=1}^{min(k, n)} S(k, j) (n)_j p^j` for `1 ≤ k`. -/
theorem binomialRawMoment_eq_sum_stirlingWeight {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p : I) :
    binomialRawMoment n k p = ∑ j ∈ Finset.Icc 1 (min k n), stirlingWeight k n p j := by
  rw [binomialRawMoment_eq_sum]
  have hpow : ∀ i : ℕ, (i : ℝ) ^ k =
      ∑ j ∈ Finset.range (k + 1), (Nat.stirlingSecond k j : ℝ) * (i.descFactorial j : ℝ) :=
    fun i ↦ by exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial i k
  calc
    ∑ i ∈ Finset.Iic n,
        (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) * (i : ℝ) ^ k
        = ∑ i ∈ Finset.Iic n,
            ∑ j ∈ Finset.range (k + 1),
              (Nat.stirlingSecond k j : ℝ) *
                ((n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) *
                  (i.descFactorial j : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hpow i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j ∈ Finset.range (k + 1),
          (Nat.stirlingSecond k j : ℝ) *
            ∑ i ∈ Finset.Iic n,
              (n.choose i : ℝ) * (p : ℝ) ^ i * (1 - p : ℝ) ^ (n - i) *
                (i.descFactorial j : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
    _ = ∑ j ∈ Finset.range (k + 1), stirlingWeight k n p j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_binomial_mul_descFactorial, stirlingWeight_def]
          ring
    _ = ∑ j ∈ Finset.Icc 1 (min k n), stirlingWeight k n p j := by
          symm
          refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
          · simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
            omega
          · simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hj hnot
            by_cases hj0 : j = 0
            · subst hj0
              exact stirlingWeight_zero_right k n (p : ℝ) hk
            · have hnj : n < j := by omega
              rw [stirlingWeight_def, Nat.descFactorial_eq_zero_iff_lt.mpr hnj]
              simp

/-- Normalized Stirling-number expansion:
`𝔼(R^k) / n^k = ∑_{j=1}^{min(k, n)} S(k, j) ((n)_j / n^k) p^j`. -/
theorem binomialRawMoment_div_pow_eq_sum_stirling {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (p : I) :
    binomialRawMoment n k p / (n : ℝ) ^ k =
      ∑ j ∈ Finset.Icc 1 (min k n),
        (Nat.stirlingSecond k j : ℝ) * ((n.descFactorial j : ℝ) / (n : ℝ) ^ k) * (p : ℝ) ^ j := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk : (n : ℝ) ^ k ≠ 0 := (pow_pos hnpos k).ne'
  rw [div_eq_iff hnk, binomialRawMoment_eq_sum_stirlingWeight hk n p, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stirlingWeight_def]
  field_simp [hnk]

/-- The sample-size probabilities `ℙ(S = j) = S(k, j) (n)_j / n^k` sum to `1`. -/
theorem sum_sample_size_prob_eq_one {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (min k n),
        (Nat.stirlingSecond k j : ℝ) * ((n.descFactorial j : ℝ) / (n : ℝ) ^ k) = 1 := by
  have hn0 : (n : ℝ) ^ k ≠ 0 := by positivity
  calc
    ∑ j ∈ Finset.Icc 1 (min k n),
        (Nat.stirlingSecond k j : ℝ) * ((n.descFactorial j : ℝ) / (n : ℝ) ^ k)
        = (∑ j ∈ Finset.Icc 1 (min k n),
            (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ)) / (n : ℝ) ^ k := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (n : ℝ) ^ k / (n : ℝ) ^ k := by rw [sum_stirlingSecond_mul_descFactorial_Icc n k hk]
    _ = 1 := div_self hn0

/-- Improved upper bound `𝔼(R^k) ≤ n^k p` for `1 ≤ k`. -/
theorem binomialRawMoment_le_pow_mul_p {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (p : I) :
    binomialRawMoment n k p ≤ (n : ℝ) ^ k * p := by
  rw [binomialRawMoment_eq_sum_stirlingWeight hk n p]
  calc
    ∑ j ∈ Finset.Icc 1 (min k n), stirlingWeight k n p j
        ≤ ∑ j ∈ Finset.Icc 1 (min k n),
            (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) * (p : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [stirlingWeight_def]
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hpow : (p : ℝ) ^ j ≤ (p : ℝ) := by
            have hp0 : 0 ≤ (p : ℝ) := p.2.1
            have hp1 : (p : ℝ) ≤ 1 := p.2.2
            simpa only [pow_one] using pow_le_pow_of_le_one hp0 hp1 hj1
          have hcoeff : 0 ≤ (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) := by
            positivity
          exact mul_le_mul_of_nonneg_left hpow hcoeff
    _ = (∑ j ∈ Finset.Icc 1 (min k n),
            (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ)) * (p : ℝ) := by
          rw [Finset.sum_mul]
    _ = (n : ℝ) ^ k * p := by rw [sum_stirlingSecond_mul_descFactorial_Icc n k hk]

/-- Expected distinct sample size identity `𝔼(S) = n (1 - (1 - 1/n)^k)`. -/
theorem expected_sample_size_eq {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 (min k n),
        (j : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) / (n : ℝ) ^ k) =
      (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk : (n : ℝ) ^ k ≠ 0 := by positivity
  have hsum_prev :
      ∑ j ∈ Finset.Icc 1 (min k n),
          (Nat.stirlingSecond k j : ℝ) * ((n - 1).descFactorial j : ℝ) =
        ((n - 1 : ℕ) : ℝ) ^ k := by
    have hsub := sum_stirlingSecond_mul_descFactorial_Icc (n - 1) k hk
    rw [← hsub]
    symm
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢
      omega
    · simp only [Finset.mem_Icc, not_and] at hj hnot
      have hlt : n - 1 < j := by omega
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
  have hterm : ∀ j : ℕ,
      (j : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ)) =
        (n : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) -
          (Nat.stirlingSecond k j : ℝ) * ((n - 1).descFactorial j : ℝ)) := by
    intro j
    have hnat : ((j * n.descFactorial j + n * (n - 1).descFactorial j : ℕ) : ℝ) =
        ((n * n.descFactorial j : ℕ) : ℝ) := by
      exact_mod_cast mul_descFactorial_add_eq n j hn
    push_cast at hnat
    have hdiff : (j : ℝ) * (n.descFactorial j : ℝ) =
        (n : ℝ) * ((n.descFactorial j : ℝ) - ((n - 1).descFactorial j : ℝ)) := by linarith
    calc
      (j : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ))
          = (Nat.stirlingSecond k j : ℝ) * ((j : ℝ) * (n.descFactorial j : ℝ)) := by ring
      _ = (Nat.stirlingSecond k j : ℝ) *
            ((n : ℝ) * ((n.descFactorial j : ℝ) - ((n - 1).descFactorial j : ℝ))) := by rw [hdiff]
      _ = (n : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) -
            (Nat.stirlingSecond k j : ℝ) * ((n - 1).descFactorial j : ℝ)) := by ring
  have hnum :
      ∑ j ∈ Finset.Icc 1 (min k n),
          (j : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ)) =
        (n : ℝ) * ((n : ℝ) ^ k - ((n - 1 : ℕ) : ℝ) ^ k) := by
    calc
      ∑ j ∈ Finset.Icc 1 (min k n),
          (j : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ))
          = ∑ j ∈ Finset.Icc 1 (min k n),
              (n : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) -
                (Nat.stirlingSecond k j : ℝ) * ((n - 1).descFactorial j : ℝ)) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = (n : ℝ) *
            ((∑ j ∈ Finset.Icc 1 (min k n),
                (Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ)) -
              (∑ j ∈ Finset.Icc 1 (min k n),
                (Nat.stirlingSecond k j : ℝ) * ((n - 1).descFactorial j : ℝ))) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = (n : ℝ) * ((n : ℝ) ^ k - ((n - 1 : ℕ) : ℝ) ^ k) := by
            rw [sum_stirlingSecond_mul_descFactorial_Icc n k hk, hsum_prev]
  have hsub1 : ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 - 1 / (n : ℝ) := by
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hnpos.ne']
  calc
    ∑ j ∈ Finset.Icc 1 (min k n),
        (j : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ) / (n : ℝ) ^ k)
        = (∑ j ∈ Finset.Icc 1 (min k n),
            (j : ℝ) * ((Nat.stirlingSecond k j : ℝ) * (n.descFactorial j : ℝ))) / (n : ℝ) ^ k := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ((n : ℝ) * ((n : ℝ) ^ k - ((n - 1 : ℕ) : ℝ) ^ k)) / (n : ℝ) ^ k := by rw [hnum]
    _ = (n : ℝ) * ((n : ℝ) ^ k / (n : ℝ) ^ k - ((n - 1 : ℕ) : ℝ) ^ k / (n : ℝ) ^ k) := by
          rw [mul_div_assoc, sub_div]
    _ = (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k) := by
          rw [div_self hnk, ← div_pow, hsub1]

/-- Sample-size Jensen lower bound `n^k p^(n (1 - (1 - 1/n)^k)) ≤ 𝔼(R^k)`. -/
theorem jensen_sample_size_lower_bound {k n : ℕ} {p : I} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hp : 0 < (p : ℝ)) :
    (n : ℝ) ^ k * (p : ℝ) ^ ((n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k)) ≤
      binomialRawMoment n k p := by
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  rw [← le_div_iff₀' hnk, binomialRawMoment_div_pow_eq_sum_stirling hk hn p]
  let w : ℕ → ℝ := fun j ↦ (Nat.stirlingSecond k j : ℝ) * ((n.descFactorial j : ℝ) / (n : ℝ) ^ k)
  have hw_nonneg : ∀ j ∈ Finset.Icc 1 (min k n), 0 ≤ w j := fun j _ ↦ by
    dsimp only [w]
    positivity
  have hw_sum : ∑ j ∈ Finset.Icc 1 (min k n), w j = 1 :=
    sum_sample_size_prob_eq_one hk hn
  have hmean : ∑ j ∈ Finset.Icc 1 (min k n), w j * (j : ℝ) =
      (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k) := by
    rw [← expected_sample_size_eq hk hn]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w]
    ring
  have hjensen := (convexOn_exp_mul (Real.log (p : ℝ))).map_sum_le
    (t := Finset.Icc 1 (min k n)) (w := w) (p := fun j : ℕ ↦ (j : ℝ))
    hw_nonneg hw_sum (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  rw [hmean] at hjensen
  have hlhs : Real.exp ((n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k) * Real.log (p : ℝ)) =
      (p : ℝ) ^ ((n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k)) := by
    rw [Real.rpow_def_of_pos hp, mul_comm]
  have hrhs : ∑ j ∈ Finset.Icc 1 (min k n), w j * Real.exp ((j : ℝ) * Real.log (p : ℝ)) =
      ∑ j ∈ Finset.Icc 1 (min k n), w j * (p : ℝ) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm (j : ℝ), ← Real.rpow_def_of_pos hp, Real.rpow_natCast]
  rw [hlhs, hrhs] at hjensen
  exact hjensen

/-- The sample-size Jensen lower bound improves the trivial bound `(n p)^k`. -/
theorem sample_size_bound_improves_trivial {k n : ℕ} {p : I} (hn : 1 ≤ n)
    (hp : 0 < (p : ℝ)) :
    ((n : ℝ) * p) ^ k ≤ (n : ℝ) ^ k * (p : ℝ) ^ ((n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1n : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hnpos]
    exact_mod_cast hn
  have hge : (-2 : ℝ) ≤ -1 / (n : ℝ) := by
    rw [neg_div]
    linarith
  have hbern : 1 + (k : ℝ) * (-1 / (n : ℝ)) ≤ (1 + (-1 / (n : ℝ))) ^ k :=
    one_add_mul_le_pow hge k
  have hexp : (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k) ≤ (k : ℝ) := by
    have hbern' : 1 - (k : ℝ) / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ k := by
      have hl : 1 + (k : ℝ) * (-1 / (n : ℝ)) = 1 - (k : ℝ) / (n : ℝ) := by ring
      have hr : 1 + (-1 / (n : ℝ)) = 1 - 1 / (n : ℝ) := by ring
      rwa [hl, hr] at hbern
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_left hbern' 1) hnpos.le
    have hsimp : (n : ℝ) * (1 - (1 - (k : ℝ) / (n : ℝ))) = (k : ℝ) := by
      field_simp [hnpos.ne']
      ring
    linarith
  have hrpow : (p : ℝ) ^ (k : ℝ) ≤ (p : ℝ) ^ ((n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k)) :=
    Real.rpow_le_rpow_of_exponent_ge hp p.2.2 hexp
  rw [mul_pow, ← Real.rpow_natCast (p : ℝ) k]
  exact mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- Asymptotic elementary bounds: for any `ε > 0` and all sufficiently large `n`,
`n^k p^(n (1 - (e + ε)^(-k/n))) ≤ 𝔼(R^k) ≤ n^k p` uniformly for `1 ≤ k` and `0 < p ≤ 1`. -/
theorem intro_asymptotic_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (k : ℕ) (p : I), 1 ≤ k → 0 < (p : ℝ) →
      (n : ℝ) ^ k * (p : ℝ) ^ ((n : ℝ) * (1 - (Real.exp 1 + ε) ^ (-(k : ℝ) / n))) ≤
        binomialRawMoment n k p ∧ binomialRawMoment n k p ≤ (n : ℝ) ^ k * p := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ n) Filter.atTop
      (nhds (Real.exp (-1))) := by
    simpa [sub_eq_add_neg, neg_div] using Real.tendsto_one_add_div_pow_exp (-1 : ℝ)
  have hlt : (Real.exp 1 + ε)⁻¹ < Real.exp (-1) := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith)
  have hev_lt : ∀ᶠ n : ℕ in Filter.atTop, (Real.exp 1 + ε)⁻¹ < (1 - 1 / (n : ℝ)) ^ n :=
    htend.eventually (lt_mem_nhds hlt)
  filter_upwards [hev_lt, Filter.eventually_ge_atTop 1] with n hinv hn
  intro k p hk hp
  refine ⟨?_, binomialRawMoment_le_pow_mul_p hk n p⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbase_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
    have h1n : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hnpos]
      exact_mod_cast hn
    linarith
  have heps_pos : 0 < Real.exp 1 + ε := by linarith [Real.exp_pos 1]
  have hkn_nonneg : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hrpow_cmp : ((Real.exp 1 + ε)⁻¹) ^ ((k : ℝ) / (n : ℝ)) ≤
      ((1 - 1 / (n : ℝ)) ^ n) ^ ((k : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow (inv_nonneg.mpr heps_pos.le) hinv.le hkn_nonneg
  have hlhs_eq : ((Real.exp 1 + ε)⁻¹) ^ ((k : ℝ) / (n : ℝ)) =
      (Real.exp 1 + ε) ^ (-(k : ℝ) / (n : ℝ)) := by
    rw [← Real.rpow_neg_one (Real.exp 1 + ε), ← Real.rpow_mul heps_pos.le]
    congr 1
    ring
  have hrhs_eq : ((1 - 1 / (n : ℝ)) ^ n) ^ ((k : ℝ) / (n : ℝ)) = (1 - 1 / (n : ℝ)) ^ k := by
    rw [← Real.rpow_natCast (1 - 1 / (n : ℝ)) n, ← Real.rpow_mul hbase_nonneg]
    have hmul : (n : ℝ) * ((k : ℝ) / (n : ℝ)) = (k : ℝ) := mul_div_cancel₀ (k : ℝ) hnpos.ne'
    rw [hmul, Real.rpow_natCast]
  rw [hlhs_eq, hrhs_eq] at hrpow_cmp
  have hexp : (n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k) ≤
      (n : ℝ) * (1 - (Real.exp 1 + ε) ^ (-(k : ℝ) / (n : ℝ))) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hrpow_cmp 1) hnpos.le
  have hp_le : (p : ℝ) ^ ((n : ℝ) * (1 - (Real.exp 1 + ε) ^ (-(k : ℝ) / (n : ℝ)))) ≤
      (p : ℝ) ^ ((n : ℝ) * (1 - (1 - 1 / (n : ℝ)) ^ k)) :=
    Real.rpow_le_rpow_of_exponent_ge hp p.2.2 hexp
  exact le_trans (mul_le_mul_of_nonneg_left hp_le (by positivity))
    (jensen_sample_size_lower_bound hk hn hp)

end

end Papers.arxiv_2504_05766
