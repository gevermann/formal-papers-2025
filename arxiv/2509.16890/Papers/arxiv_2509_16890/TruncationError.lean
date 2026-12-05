module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavita Dhanda, Alan Haynes, Silmi Prasala,
   "Counting $2\times 2$ matrices with fixed determinant and bounded coefficients",
   arXiv:2509.16890, https://arxiv.org/abs/2509.16890, DOI:
   https://doi.org/10.1017/s0305004126101881. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16890.DivisorStratification

import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Truncation Error Bound for Determinant Counting

This module bounds the cumulative truncation error `∑_{d ∣ n} E_d` arising when removing the
upper-left entry bound `|(a_e * r_{d/e} - n / d) / q_d| ≤ X` in Section 2 of Dhanda, Haynes,
and Prasala (`arXiv:2509.16890`).

## Main declarations

* `exists_pos_sum_innerErr_le`: for every `ε > 0`, there exists `C > 0` such that for all `n > 0`
  and `X ≥ 1`, the cumulative truncation error over `d ∈ n.divisors`, `e ∈ d.divisors`,
  `q_d ∈ qdFinset n X d`, and `a_e ∈ aeFinset X d e q_d` of `(innerErrFinset n X d e q_d a_e).card`
  is at most `C * (σ_0(n) * X * (1 + log X) + n * X ^ ε)`.

## Source correspondence

* `DetsV1.5.tex`:
  * Truncation error analysis (lines 161–188 and 199–202):
    `exists_pos_sum_innerErr_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_16890

section TruncationErrorBound

private lemma natAbs_le_iff_abs_le (x : ℤ) (m : ℕ) : x.natAbs ≤ m ↔ |x| ≤ (m : ℤ) := by
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩ <;> simp

private lemma one_add_log_le_rpow {α y : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hy : 1 ≤ y) :
    1 + Real.log y ≤ (2 / α) * y ^ α := by
  have hy_pos : 0 < y := (zero_lt_one : (0 : ℝ) < 1).trans_le hy
  have h1 : Real.log (y ^ α) ≤ y ^ α - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow hy_pos] at h1
  have h2 : α * Real.log y ≤ y ^ α := by linarith
  have h3 : Real.log y ≤ y ^ α / α := (le_div_iff₀' hα0).mpr h2
  have hone_le_yα : (1 : ℝ) ≤ y ^ α := Real.one_le_rpow hy hα0.le
  have hdiv_ge : y ^ α ≤ y ^ α / α := by
    rw [le_div_iff₀ hα0]
    nlinarith
  have h4 : (2 / α) * y ^ α = 2 * (y ^ α / α) := by ring
  linarith

private lemma sum_Icc_inv_le_one_add_log_nat (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    rw [max_eq_right hN_real]
    have hset : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hharm : 1 + ∑ k ∈ Finset.Icc 2 N, (k : ℝ)⁻¹ = (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [hset, Finset.sum_insert (by simp)]
      norm_num
    rw [hset, Finset.sum_insert (by simp)]
    norm_num
    linarith [hharm, harmonic_le_one_add_log N]

private lemma card_innerErr_zero_le {n X d : ℕ} (hd : d ∈ n.divisors) :
    (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
      ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e = 0 ∨ r' = 0).card : ℝ) ≤
      6 * (X : ℝ) + 6 * (X : ℝ) *
        ∑ e ∈ d.divisors, if d ≤ X then (e : ℝ)⁻¹ else 0 := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  let q1Set : Finset ℤ := {1, -1}
  have hqd_one_sub : ∀ q_d ∈ qdFinset n X d, q_d.natAbs = 1 → q_d ∈ q1Set := by
    intro q_d _ hq1
    simp only [q1Set, Finset.mem_insert, Finset.mem_singleton]
    exact Int.natAbs_eq_iff.mp hq1
  have hq1_card : (q1Set.card : ℝ) ≤ 2 := by
    have : q1Set.card ≤ 2 := Finset.card_insert_le _ _
    exact_mod_cast this
  have hsplit : ∀ (e : ℕ) (q_d a_e : ℤ),
      ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e = 0 ∨ r' = 0).card ≤
        ((innerErrFinset n X d e q_d a_e).filter fun _ ↦ a_e = 0).card +
          ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card := by
    intro e q_d a_e
    have hunion : ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e = 0 ∨ r' = 0) ⊆
        ((innerErrFinset n X d e q_d a_e).filter fun _ ↦ a_e = 0) ∪
          ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0) := by
      intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_union] at hr' ⊢
      rcases hr'.2 with h1 | h2
      · exact Or.inl ⟨hr'.1, h1⟩
      · exact Or.inr ⟨hr'.1, h2⟩
    exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
  have ha0_bound : (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
      (((innerErrFinset n X d e q_d a_e).filter fun _ ↦ a_e = 0).card : ℝ)) ≤ 6 * (X : ℝ) := by
    have hterm : ∀ e ∈ d.divisors, ∀ q_d ∈ qdFinset n X d, ∀ a_e ∈ aeFinset X d e q_d,
        (((innerErrFinset n X d e q_d a_e).filter fun _ ↦ a_e = 0).card : ℝ) ≤
          if e = d ∧ q_d ∈ q1Set ∧ a_e = 0 then 3 * (X : ℝ) else 0 := by
      intro e he q_d hqd a_e hae
      by_cases ha0 : a_e = 0
      · subst ha0
        rw [mem_aeFinset] at hae
        have hg1 : (d / e) * q_d.natAbs = 1 := by
          have hg2 := hae.2
          rw [Int.gcd, Int.natAbs_natCast] at hg2
          simpa using hg2
        have hde1 : d / e = 1 := (mul_eq_one.mp hg1).1
        have hq1 : q_d.natAbs = 1 := (mul_eq_one.mp hg1).2
        have hed : e = d := by
          have hmul := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors he)
          rw [hde1, mul_one] at hmul
          exact hmul
        have h0 : |0| ≤ ((X / e : ℕ) : ℤ) := by
          norm_num
          exact Nat.cast_nonneg _
        have hqd_le : 1 ≤ X / d := by
          have h1 := (natAbs_le_iff_abs_le q_d (X / d)).mpr (mem_qdFinset.mp hqd).1
          omega
        have hdX : d ≤ X := by
          linarith [(Nat.le_div_iff_mul_le hd_pos).mp hqd_le]
        have hq_mem : q_d ∈ q1Set := hqd_one_sub q_d hqd hq1
        simp only [hed, hq_mem, and_self, ↓reduceIte]
        have hsub : ((innerErrFinset n X d d q_d 0).filter fun _ ↦ (0 : ℤ) = 0) ⊆
            Finset.Icc (-(d : ℤ)) (d : ℤ) := by
          intro r' hr'
          simp only [Finset.mem_filter, mem_innerErrFinset, mem_innerMainFinset] at hr'
          have habs1 : |q_d| = 1 := (Int.abs_eq_natAbs q_d).trans (by exact_mod_cast hq1)
          rw [habs1, mul_one] at hr'
          exact Finset.mem_Icc.mpr (abs_le.mp hr'.1.1.1)
        have hcard_le : ((innerErrFinset n X d d q_d 0).filter fun _ ↦ (0 : ℤ) = 0).card ≤
            2 * d + 1 := by
          calc ((innerErrFinset n X d d q_d 0).filter fun _ ↦ (0 : ℤ) = 0).card
              ≤ (Finset.Icc (-(d : ℤ)) (d : ℤ)).card := Finset.card_le_card hsub
            _ = 2 * d + 1 := by rw [Int.card_Icc]; omega
        have h3X : ((2 * d + 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
          exact_mod_cast (show 2 * d + 1 ≤ 3 * X by omega)
        exact (Nat.cast_le.mpr hcard_le).trans h3X
      · simp [ha0]
    have hite_split : ∀ (e : ℕ) (q_d a_e : ℤ),
        (if e = d ∧ q_d ∈ q1Set ∧ a_e = 0 then 3 * (X : ℝ) else 0) =
          (if d = e then 1 else 0) * (if q_d ∈ q1Set then 1 else 0) *
            (if (0 : ℤ) = a_e then 3 * (X : ℝ) else 0) := by
      intro e q_d a_e
      by_cases h1 : e = d <;> by_cases h2 : q_d ∈ q1Set <;> by_cases h3 : a_e = 0 <;>
        simp [h1, h2, h3, eq_comm (a := d), eq_comm (a := (0 : ℤ))]
    calc (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
            (((innerErrFinset n X d e q_d a_e).filter fun _ ↦ a_e = 0).card : ℝ))
        ≤ ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
            (if e = d ∧ q_d ∈ q1Set ∧ a_e = 0 then 3 * (X : ℝ) else 0) :=
          Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun q_d hqd ↦
            Finset.sum_le_sum fun a_e hae ↦ hterm e he q_d hqd a_e hae
      _ ≤ ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ insert 0 (aeFinset X d e q_d),
            (if e = d ∧ q_d ∈ q1Set ∧ a_e = 0 then 3 * (X : ℝ) else 0) := by
          refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun q_d _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun _ _ _ ↦ ?_
          split_ifs <;> positivity
      _ ≤ ∑ e ∈ d.divisors, ∑ q_d ∈ q1Set ∪ qdFinset n X d,
            ∑ a_e ∈ insert 0 (aeFinset X d e q_d),
              (if e = d ∧ q_d ∈ q1Set ∧ a_e = 0 then 3 * (X : ℝ) else 0) := by
          refine Finset.sum_le_sum fun e _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ ?_
          refine Finset.sum_nonneg fun _ _ ↦ ?_
          split_ifs <;> positivity
      _ ≤ ∑ e ∈ insert d d.divisors, ∑ q_d ∈ q1Set ∪ qdFinset n X d,
            ∑ a_e ∈ insert 0 (aeFinset X d e q_d),
              (if e = d ∧ q_d ∈ q1Set ∧ a_e = 0 then 3 * (X : ℝ) else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _) fun _ _ _ ↦ ?_
          refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
          split_ifs <;> positivity
      _ = (q1Set.card : ℝ) * (3 * (X : ℝ)) := by
          simp_rw [hite_split, ← Finset.mul_sum, Finset.sum_ite_eq]
          simp only [Finset.mem_insert, true_or, ↓reduceIte]
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [← Finset.sum_mul, Finset.sum_ite_eq]
          simp only [Finset.mem_insert, true_or, ↓reduceIte, one_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr Finset.subset_union_left, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (3 * (X : ℝ)) := by
          nlinarith [hq1_card, Nat.cast_nonneg (α := ℝ) X]
      _ = 6 * (X : ℝ) := by ring
  have hr0_bound : (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
      (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card : ℝ)) ≤
      6 * (X : ℝ) * ∑ e ∈ d.divisors, if d ≤ X then (e : ℝ)⁻¹ else 0 := by
    have hinner_r0 : ∀ e ∈ d.divisors, ∀ q_d ∈ qdFinset n X d,
        (∑ a_e ∈ aeFinset X d e q_d,
          (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card : ℝ)) ≤
          if d ≤ X ∧ q_d ∈ q1Set then 3 * ((X : ℝ) * (e : ℝ)⁻¹) else 0 := by
      intro e he q_d hqd
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have he_le_d : e ≤ d := Nat.divisor_le he
      by_cases hcond : d ≤ X ∧ q_d.natAbs = 1
      · have hq_mem : q_d ∈ q1Set := hqd_one_sub q_d hqd hcond.2
        simp only [hcond.1, hq_mem, and_self, ↓reduceIte]
        have heX : e ≤ X := he_le_d.trans hcond.1
        have hXe1 : 1 ≤ X / e := (Nat.le_div_iff_mul_le he_pos).mpr (by omega)
        have hae_sub : aeFinset X d e q_d ⊆
            Finset.Icc (-((X / e : ℕ) : ℤ)) ((X / e : ℕ) : ℤ) := by
          intro a_e hae
          rw [mem_aeFinset] at hae
          exact Finset.mem_Icc.mpr (abs_le.mp hae.1)
        have hae_card : (aeFinset X d e q_d).card ≤ 2 * (X / e) + 1 := by
          calc (aeFinset X d e q_d).card
              ≤ (Finset.Icc (-((X / e : ℕ) : ℤ)) ((X / e : ℕ) : ℤ)).card :=
                Finset.card_le_card hae_sub
            _ = 2 * (X / e) + 1 := by rw [Int.card_Icc]; omega
        have hterm_le : ∀ a_e ∈ aeFinset X d e q_d,
            (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card : ℝ) ≤ 1 := by
          intro a_e _
          have hsub : ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0) ⊆ {0} := by
            intro r' hr'
            simp only [Finset.mem_filter, Finset.mem_singleton] at hr' ⊢
            exact hr'.2
          exact_mod_cast (Finset.card_le_card hsub).trans (by norm_num)
        calc (∑ a_e ∈ aeFinset X d e q_d,
              (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card : ℝ))
            ≤ ∑ _a_e ∈ aeFinset X d e q_d, (1 : ℝ) := Finset.sum_le_sum hterm_le
          _ = ((aeFinset X d e q_d).card : ℝ) := by simp
          _ ≤ ((2 * (X / e) + 1 : ℕ) : ℝ) := by exact_mod_cast hae_card
          _ ≤ 3 * ((X / e : ℕ) : ℝ) := by
              exact_mod_cast (show 2 * (X / e) + 1 ≤ 3 * (X / e) by omega)
          _ ≤ 3 * ((X : ℝ) * (e : ℝ)⁻¹) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              have he_real : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
              rw [← div_eq_mul_inv, le_div_iff₀ he_real]
              exact_mod_cast Nat.div_mul_le_self X e
      · have hzero : ∀ a_e ∈ aeFinset X d e q_d,
            ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card = 0 := by
          intro a_e _
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r' hr' hr0
          subst hr0
          rw [mem_innerErrFinset, mem_innerMainFinset] at hr'
          have hq_dvd_nd : q_d ∣ ((n / d : ℕ) : ℤ) := by
            have h1 := hr'.1.2
            simpa using h1
          have hq_nat_dvd : q_d.natAbs ∣ n / d :=
            Int.ofNat_dvd.mp (Int.natAbs_dvd.mpr hq_dvd_nd)
          have hq_gcd := (mem_qdFinset.mp hqd).2.2
          simp only [Int.gcd, Int.natAbs_natCast] at hq_gcd
          have hq1 : q_d.natAbs = 1 :=
            Nat.dvd_one.mp (hq_gcd ▸ Nat.dvd_gcd dvd_rfl hq_nat_dvd)
          have hdX : d ≤ X := by
            have h1 := (natAbs_le_iff_abs_le q_d (X / d)).mpr (mem_qdFinset.mp hqd).1
            have h2 : 1 ≤ X / d := by omega
            linarith [(Nat.le_div_iff_mul_le hd_pos).mp h2]
          exact hcond ⟨hdX, hq1⟩
        have hsum0 : (∑ a_e ∈ aeFinset X d e q_d,
            (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card : ℝ)) = 0 := by
          refine Finset.sum_eq_zero fun a_e hae ↦ ?_
          exact_mod_cast hzero a_e hae
        rw [hsum0]
        split_ifs <;> positivity
    calc (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
            (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card : ℝ))
        ≤ ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
            (if d ≤ X ∧ q_d ∈ q1Set then 3 * ((X : ℝ) * (e : ℝ)⁻¹) else 0) :=
          Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun q_d hqd ↦ hinner_r0 e he q_d hqd
      _ ≤ ∑ e ∈ d.divisors, ∑ q_d ∈ q1Set ∪ qdFinset n X d,
            (if d ≤ X ∧ q_d ∈ q1Set then 3 * ((X : ℝ) * (e : ℝ)⁻¹) else 0) := by
          refine Finset.sum_le_sum fun e _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ ?_
          split_ifs <;> positivity
      _ = ∑ e ∈ d.divisors,
            if d ≤ X then (q1Set.card : ℝ) * (3 * ((X : ℝ) * (e : ℝ)⁻¹)) else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          by_cases hdX : d ≤ X
          · simp [hdX, Finset.sum_ite_mem]
          · simp [hdX]
      _ ≤ ∑ e ∈ d.divisors, if d ≤ X then 6 * ((X : ℝ) * (e : ℝ)⁻¹) else 0 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          split_ifs with hdX
          · nlinarith [hq1_card, show (0 : ℝ) ≤ (X : ℝ) * (e : ℝ)⁻¹ by positivity]
          · exact le_rfl
      _ = 6 * (X : ℝ) * ∑ e ∈ d.divisors, if d ≤ X then (e : ℝ)⁻¹ else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> ring
  calc (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
          ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e = 0 ∨ r' = 0).card : ℝ)
      ≤ ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
          ((((innerErrFinset n X d e q_d a_e).filter fun _ ↦ a_e = 0).card : ℝ) +
            (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card : ℝ)) := by
        refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum fun q_d _ ↦
          Finset.sum_le_sum fun a_e _ ↦ ?_
        exact_mod_cast hsplit e q_d a_e
    _ = (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
          (((innerErrFinset n X d e q_d a_e).filter fun _ ↦ a_e = 0).card : ℝ)) +
        (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
          (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ r' = 0).card : ℝ)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 6 * (X : ℝ) + 6 * (X : ℝ) *
          ∑ e ∈ d.divisors, if d ≤ X then (e : ℝ)⁻¹ else 0 := by
        linarith

private lemma card_innerErr_nonzero_qd_rpow_le {n X d e : ℕ} (hX : 1 ≤ X)
    (hd : d ∈ n.divisors) (he : e ∈ d.divisors) {q_d : ℤ} (hqd : q_d ∈ qdFinset n X d)
    {C₁ α : ℝ} (hC₁_pos : 0 < C₁) (hα_nonneg : 0 ≤ α)
    (hC₁ : ∀ m : ℕ, (m.divisors.card : ℝ) ≤ C₁ * (m : ℝ) ^ α) :
    (∑ a_e ∈ aeFinset X d e q_d,
      ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e ≠ 0 ∧ r' ≠ 0).card : ℝ) ≤
      2 * C₁ * (((n / d) / q_d.natAbs : ℕ) : ℝ) * ((q_d.natAbs * X : ℕ) : ℝ) ^ α := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have he_pos : 0 < e := Nat.pos_of_mem_divisors he
  have hnd_pos : 0 < n / d := Nat.div_pos (Nat.divisor_le hd) hd_pos
  rw [mem_qdFinset] at hqd
  rcases hqd with ⟨hqd_abs, hqd_ne, _⟩
  set Q : ℕ := q_d.natAbs
  have hQ_pos : 0 < Q := Int.natAbs_pos.mpr hqd_ne
  have hQ_int_pos : (0 : ℤ) < (Q : ℤ) := Nat.cast_pos.mpr hQ_pos
  have hdvd_qd_iff : ∀ x : ℤ, q_d ∣ x ↔ (Q : ℤ) ∣ x := by
    intro x
    rcases Int.natAbs_eq_iff.mp (rfl : q_d.natAbs = Q) with hpos | hneg
    · rw [hpos]
    · rw [hneg, neg_dvd]
  set nd : ℕ := n / d
  let cSet : Finset ℤ :=
    ((Finset.Icc 1 (nd / Q)).image fun t : ℕ ↦
      -(Q : ℤ) * (X : ℤ) + (nd : ℤ) - (Q : ℤ) * (t : ℤ)).filter fun c ↦
        c ≠ 0 ∧ |c| ≤ (Q : ℤ) * (X : ℤ)
  let pairSet : Finset (Σ _ : ℤ, ℤ) :=
    (aeFinset X d e q_d).sigma fun a_e ↦
      (innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e ≠ 0 ∧ r' ≠ 0
  have hpair_card : (pairSet.card : ℝ) =
      ∑ a_e ∈ aeFinset X d e q_d,
        (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e ≠ 0 ∧ r' ≠ 0).card : ℝ) := by
    simp only [pairSet, Finset.card_sigma, Nat.cast_sum]
  rw [← hpair_card]
  let fiber : ℤ → Finset (Σ _ : ℤ, ℤ) := fun c ↦ pairSet.filter fun p ↦ p.1 * p.2 = c
  have hunion : pairSet = cSet.biUnion fiber := by
    ext p
    simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
    constructor
    · intro hp
      refine ⟨p.1 * p.2, ?_, hp, rfl⟩
      dsimp only [pairSet] at hp
      rw [Finset.mem_sigma, mem_aeFinset, Finset.mem_filter, mem_innerErrFinset,
        mem_innerMainFinset] at hp
      rcases hp with ⟨hae, ⟨⟨hr'_abs, hqd_dvd⟩, htrunc⟩, ha0, hr0⟩
      have hae_nat : p.1.natAbs ≤ X / e := (natAbs_le_iff_abs_le _ _).mpr hae.1
      have hr'_nat : p.2.natAbs ≤ e * Q := by
        have h1 : |p.2| ≤ ((e * Q : ℕ) : ℤ) := by
          have habs_qd : |q_d| = (Q : ℤ) := Int.abs_eq_natAbs q_d
          push_cast
          rw [← habs_qd]
          exact hr'_abs
        exact (natAbs_le_iff_abs_le _ _).mpr h1
      have hc_abs : (p.1 * p.2).natAbs ≤ Q * X := by
        rw [Int.natAbs_mul]
        calc p.1.natAbs * p.2.natAbs ≤ (X / e) * (e * Q) := Nat.mul_le_mul hae_nat hr'_nat
          _ = ((X / e) * e) * Q := by ring
          _ ≤ X * Q := Nat.mul_le_mul_right Q (Nat.div_mul_le_self X e)
          _ = Q * X := by ring
      have hc_abs_int : |p.1 * p.2| ≤ (Q : ℤ) * (X : ℤ) := by
        have h1 : |p.1 * p.2| ≤ ((Q * X : ℕ) : ℤ) := (natAbs_le_iff_abs_le _ _).mp hc_abs
        push_cast at h1
        exact h1
      have hc_bounds : -(Q : ℤ) * (X : ℤ) ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ (Q : ℤ) * (X : ℤ) := by
        have h2 := abs_le.mp hc_abs_int
        exact ⟨by linarith [h2.1], h2.2⟩
      set b : ℤ := (p.1 * p.2 - (nd : ℤ)) / q_d
      have hb_mul : p.1 * p.2 - (nd : ℤ) = q_d * b :=
        (Int.mul_ediv_cancel' hqd_dvd).symm
      have hb_not_or : b < -(X : ℤ) ∨ (X : ℤ) < b := by
        rw [abs_le, not_and_or, not_le, not_le] at htrunc
        exact htrunc
      have hc_lt : p.1 * p.2 < -(Q : ℤ) * (X : ℤ) + (nd : ℤ) := by
        rcases Int.natAbs_eq_iff.mp (rfl : q_d.natAbs = Q) with hpos | hneg
        · rw [hpos] at hb_mul
          have hb_lt_X : b < (X : ℤ) := by nlinarith
          have hb_le : b ≤ -(X : ℤ) - 1 := by omega
          nlinarith
        · rw [hneg] at hb_mul
          have hnegb_lt_X : -b < (X : ℤ) := by nlinarith
          have hb_ge : (X : ℤ) + 1 ≤ b := by omega
          nlinarith
      have hQ_dvd_c : (Q : ℤ) ∣ (p.1 * p.2 - (nd : ℤ)) := (hdvd_qd_iff _).mp hqd_dvd
      have hQ_dvd_num : (Q : ℤ) ∣ ((nd : ℤ) - (p.1 * p.2 + (Q : ℤ) * (X : ℤ))) := by
        have heq : (nd : ℤ) - (p.1 * p.2 + (Q : ℤ) * (X : ℤ)) =
            -(p.1 * p.2 - (nd : ℤ)) - (Q : ℤ) * (X : ℤ) := by ring
        rw [heq]
        exact dvd_sub (dvd_neg.mpr hQ_dvd_c) (dvd_mul_right _ _)
      set num : ℤ := (nd : ℤ) - (p.1 * p.2 + (Q : ℤ) * (X : ℤ))
      have hnum_pos : 0 < num := by dsimp [num]; linarith
      have hnum_le : num ≤ (nd : ℤ) := by dsimp [num]; linarith
      set t : ℕ := (num / (Q : ℤ)).toNat
      have ht_int : (t : ℤ) = num / (Q : ℤ) :=
        Int.toNat_of_nonneg (Int.ediv_nonneg hnum_pos.le hQ_int_pos.le)
      have hQt_eq : (Q : ℤ) * (t : ℤ) = num := by
        rw [ht_int]
        exact Int.mul_ediv_cancel' hQ_dvd_num
      have ht1 : 1 ≤ t := by
        have h1 : 0 < (t : ℤ) := by nlinarith
        omega
      have ht_le : t ≤ nd / Q := by
        refine (Nat.le_div_iff_mul_le hQ_pos).mpr ?_
        have : (t : ℤ) * (Q : ℤ) ≤ (nd : ℤ) := by linarith
        exact_mod_cast this
      dsimp [cSet]
      rw [Finset.mem_filter, Finset.mem_image]
      refine ⟨⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, ?_⟩, mul_ne_zero ha0 hr0, hc_abs_int⟩
      dsimp [num] at hQt_eq
      linarith
    · rintro ⟨_, _, hp, _⟩
      exact hp
  have hfiber_bound : ∀ c ∈ cSet,
      (fiber c).card ≤ 2 * (c.natAbs.divisors.card) := by
    intro c hc
    have hc_ne : c ≠ 0 := (Finset.mem_filter.mp hc).2.1
    have hc_nat_ne : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc_ne
    let target : Finset (ℕ × Bool) := c.natAbs.divisors ×ˢ (Finset.univ : Finset Bool)
    have htarget_card : target.card = 2 * c.natAbs.divisors.card := by
      simp only [target, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      ring
    rw [← htarget_card]
    refine Finset.card_le_card_of_injOn (fun p ↦ (p.1.natAbs, decide (0 ≤ p.1))) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hp_eq : p.1 * p.2 = c := hp.2
      have hdvd : p.1.natAbs ∣ c.natAbs := by
        rw [← hp_eq, Int.natAbs_mul]
        exact dvd_mul_right _ _
      rw [Finset.mem_coe]
      simp only [target, Finset.mem_product, Finset.mem_univ, and_true, Nat.mem_divisors]
      exact ⟨hdvd, hc_nat_ne⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      simp only [Prod.mk.injEq, decide_eq_decide] at hEq
      have ha_eq : p₁.1 = p₂.1 := by
        rcases Int.natAbs_eq_iff.mp (rfl : p₂.1.natAbs = p₂.1.natAbs) with h2 | h2
        · rcases Int.natAbs_eq_iff.mp hEq.1 with h1 | h1
          · omega
          · by_cases h0 : 0 ≤ p₁.1
            · have h0' : 0 ≤ p₂.1 := hEq.2.mp h0
              omega
            · have h0' : ¬ 0 ≤ p₂.1 := fun h ↦ h0 (hEq.2.mpr h)
              omega
        · rcases Int.natAbs_eq_iff.mp hEq.1 with h1 | h1
          · by_cases h0 : 0 ≤ p₁.1
            · have h0' : 0 ≤ p₂.1 := hEq.2.mp h0
              omega
            · have h0' : ¬ 0 ≤ p₂.1 := fun h ↦ h0 (hEq.2.mpr h)
              omega
          · omega
      have ha1_ne : p₁.1 ≠ 0 := by
        intro ha0
        rw [ha0, zero_mul] at hp₁
        exact hc_ne hp₁.2.symm
      have hr_eq : p₁.2 = p₂.2 := by
        have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by
          rw [hp₁.2, ← hp₂.2, ha_eq]
        exact Int.eq_of_mul_eq_mul_left ha1_ne hmul
      rcases p₁ with ⟨a₁, r₁⟩
      rcases p₂ with ⟨a₂, r₂⟩
      dsimp only at ha_eq hr_eq
      subst ha_eq hr_eq
      rfl
  have hfiber_rpow : ∀ c ∈ cSet,
      ((fiber c).card : ℝ) ≤ 2 * C₁ * ((Q * X : ℕ) : ℝ) ^ α := by
    intro c hc
    have hc_abs_le : c.natAbs ≤ Q * X := by
      have habs_int : |c| ≤ ((Q * X : ℕ) : ℤ) := by
        push_cast
        exact (Finset.mem_filter.mp hc).2.2
      exact (natAbs_le_iff_abs_le _ _).mpr habs_int
    have hdiv_rpow : (c.natAbs.divisors.card : ℝ) ≤ C₁ * ((Q * X : ℕ) : ℝ) ^ α :=
      (hC₁ c.natAbs).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hc_abs_le) hα_nonneg)
        hC₁_pos.le)
    have hcast : ((fiber c).card : ℝ) ≤ 2 * (c.natAbs.divisors.card : ℝ) := by
      exact_mod_cast hfiber_bound c hc
    linarith
  have hcSet_card : (cSet.card : ℝ) ≤ ((nd / Q : ℕ) : ℝ) := by
    have hle : cSet.card ≤ (Finset.Icc 1 (nd / Q)).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact_mod_cast hle
  calc (pairSet.card : ℝ)
      = ((cSet.biUnion fiber).card : ℝ) := by rw [hunion]
    _ ≤ ∑ c ∈ cSet, ((fiber c).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ cSet, (2 * C₁ * ((Q * X : ℕ) : ℝ) ^ α) :=
        Finset.sum_le_sum hfiber_rpow
    _ = (cSet.card : ℝ) * (2 * C₁ * ((Q * X : ℕ) : ℝ) ^ α) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((nd / Q : ℕ) : ℝ) * (2 * C₁ * ((Q * X : ℕ) : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_right hcSet_card (by positivity)
    _ = 2 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ α := by
        dsimp [nd]; ring

/-- Cumulative truncation error bound: for every `ε > 0`, there exists `C > 0` such that for all
`n > 0` and `X ≥ 1`, the sum over `d ∈ n.divisors`, `e ∈ d.divisors`, `q_d ∈ qdFinset n X d`, and
`a_e ∈ aeFinset X d e q_d` of `(innerErrFinset n X d e q_d a_e).card` is at most
`C * (σ_0(n) * X * (1 + log X) + n * X ^ ε)`. -/
theorem exists_pos_sum_innerErr_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {n X : ℕ}, 0 < n → 1 ≤ X →
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        ∑ a_e ∈ aeFinset X d e q_d, (innerErrFinset n X d e q_d a_e).card : ℝ) ≤
      C * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) +
        (n : ℝ) * (X : ℝ) ^ ε) := by
  set ε' : ℝ := min (2 * ε / 3) 1
  have hε'_pos : 0 < ε' := lt_min (by linarith) zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le_eps : (3 / 2 : ℝ) * ε' ≤ ε := by
    have hle : ε' ≤ 2 * ε / 3 := min_le_left _ _
    linarith
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε'_pos)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_sum_divisors_card_div_rpow_le hε'_pos
  set K : ℝ := 4 * C₁ * (4 / ε') * C₂
  have hK_pos : 0 < K := by positivity
  refine ⟨12 + K, by positivity, fun {n X} hn hX ↦ ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_one : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_one
  have hsplit_inner : ∀ (d e : ℕ) (q_d a_e : ℤ),
      ((innerErrFinset n X d e q_d a_e).card : ℝ) =
        (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e = 0 ∨ r' = 0).card : ℝ) +
          (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e ≠ 0 ∧ r' ≠ 0).card : ℝ) := by
    intro d e q_d a_e
    have hnat : ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e = 0 ∨ r' = 0).card +
        ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ ¬ (a_e = 0 ∨ r' = 0)).card =
          (innerErrFinset n X d e q_d a_e).card :=
      Finset.card_filter_add_card_filter_not
        (fun r' ↦ a_e = 0 ∨ r' = 0) (s := innerErrFinset n X d e q_d a_e)
    have hnot_or : ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ ¬ (a_e = 0 ∨ r' = 0)) =
        ((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e ≠ 0 ∧ r' ≠ 0) := by
      ext r'
      simp only [Finset.mem_filter, not_or]
    rw [← hnot_or, ← hnat, Nat.cast_add]
  have hzero_total :
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        ∑ a_e ∈ aeFinset X d e q_d,
          (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e = 0 ∨ r' = 0).card : ℝ)) ≤
      12 * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ))) := by
    have hstep1 :
        (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          ∑ a_e ∈ aeFinset X d e q_d,
            (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e = 0 ∨ r' = 0).card : ℝ)) ≤
        ∑ d ∈ n.divisors, (6 * (X : ℝ) + 6 * (X : ℝ) *
          ∑ e ∈ d.divisors, if d ≤ X then (e : ℝ)⁻¹ else 0) :=
      Finset.sum_le_sum fun d hd ↦ card_innerErr_zero_le hd
    have hstep2 : (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, if d ≤ X then (e : ℝ)⁻¹ else 0) ≤
        (ArithmeticFunction.sigma 0 n : ℝ) * (1 + Real.log (X : ℝ)) := by
      have hsub : ∀ d ∈ n.divisors,
          (∑ e ∈ d.divisors, if d ≤ X then (e : ℝ)⁻¹ else 0) ≤
            ∑ k ∈ Finset.Icc 1 X, (k : ℝ)⁻¹ := by
        intro d _
        by_cases hdX : d ≤ X
        · simp only [hdX, ↓reduceIte]
          have hsub_Icc : d.divisors ⊆ Finset.Icc 1 X := fun e he ↦
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he, (Nat.divisor_le he).trans hdX⟩
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity
        · simp only [hdX, ↓reduceIte, Finset.sum_const_zero]
          exact Finset.sum_nonneg fun _ _ ↦ by positivity
      calc (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, if d ≤ X then (e : ℝ)⁻¹ else 0)
          ≤ ∑ _d ∈ n.divisors, ∑ k ∈ Finset.Icc 1 X, (k : ℝ)⁻¹ := Finset.sum_le_sum hsub
        _ = (ArithmeticFunction.sigma 0 n : ℝ) * ∑ k ∈ Finset.Icc 1 X, (k : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, ArithmeticFunction.sigma_zero_apply]
        _ ≤ (ArithmeticFunction.sigma 0 n : ℝ) * (1 + Real.log (X : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h1 := sum_Icc_inv_le_one_add_log_nat X
            rwa [max_eq_right hX_one] at h1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← ArithmeticFunction.sigma_zero_apply, ← Finset.mul_sum] at hstep1
    have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log (X : ℝ) := by linarith
    have hmul_log : (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) ≤
        (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) :=
      le_mul_of_one_le_right (by positivity) hlog_ge1
    have hprod_step : 6 * (X : ℝ) * (∑ d ∈ n.divisors, ∑ e ∈ d.divisors,
        if d ≤ X then (e : ℝ)⁻¹ else 0) ≤
        6 * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ))) := by
      calc 6 * (X : ℝ) * (∑ d ∈ n.divisors, ∑ e ∈ d.divisors,
              if d ≤ X then (e : ℝ)⁻¹ else 0)
          ≤ 6 * (X : ℝ) * ((ArithmeticFunction.sigma 0 n : ℝ) * (1 + Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
        _ = 6 * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ))) := by ring
    linarith
  have hnonzero_total :
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        ∑ a_e ∈ aeFinset X d e q_d,
          (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e ≠ 0 ∧ r' ≠ 0).card : ℝ)) ≤
      K * ((n : ℝ) * (X : ℝ) ^ ε) := by
    have hd_bound : ∀ d ∈ n.divisors,
        (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
          (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e ≠ 0 ∧ r' ≠ 0).card : ℝ)) ≤
        4 * C₁ * (4 / ε') * ((d.divisors.card : ℝ) / (d : ℝ) ^ (1 + ε')) *
          ((n : ℝ) * (X : ℝ) ^ ε) := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_real_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hqd_sum_bound : ∀ e ∈ d.divisors,
          (∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
            (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e ≠ 0 ∧ r' ≠ 0).card : ℝ)) ≤
          4 * C₁ * (4 / ε') * (1 / (d : ℝ) ^ (1 + ε')) * ((n : ℝ) * (X : ℝ) ^ ε) := by
        intro e he
        let Qset : Finset ℕ := Finset.Icc 1 (X / d)
        have hterm_Q : ∀ Q ∈ Qset,
            (∑ q_d ∈ qdFinset n X d,
              if q_d.natAbs = Q then
                (∑ a_e ∈ aeFinset X d e q_d,
                  (((innerErrFinset n X d e q_d a_e).filter fun r' ↦
                    a_e ≠ 0 ∧ r' ≠ 0).card : ℝ))
              else 0) ≤
            4 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ (ε' / 2) := by
          intro Q _
          calc (∑ q_d ∈ qdFinset n X d,
                if q_d.natAbs = Q then
                  (∑ a_e ∈ aeFinset X d e q_d,
                    (((innerErrFinset n X d e q_d a_e).filter fun r' ↦
                      a_e ≠ 0 ∧ r' ≠ 0).card : ℝ))
                else 0)
              ≤ ∑ q_d ∈ qdFinset n X d,
                  if q_d.natAbs = Q then
                    2 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ (ε' / 2)
                  else 0 := by
                refine Finset.sum_le_sum fun q_d hqd ↦ ?_
                split_ifs with hQeq
                · rw [← hQeq]
                  exact card_innerErr_nonzero_qd_rpow_le hX hd he hqd
                    hC₁_pos (half_pos hε'_pos).le hC₁
                · exact le_rfl
            _ ≤ ∑ q_d ∈ ({(Q : ℤ), -(Q : ℤ)} : Finset ℤ) ∪ qdFinset n X d,
                  if q_d.natAbs = Q then
                    2 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ (ε' / 2)
                  else 0 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
                  fun _ _ _ ↦ ?_
                split_ifs <;> positivity
            _ = ∑ _q_d ∈ ({(Q : ℤ), -(Q : ℤ)} : Finset ℤ),
                  2 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ (ε' / 2) := by
                rw [← Finset.sum_subset Finset.subset_union_left]
                · refine Finset.sum_congr rfl fun q_d hq_pair ↦ ?_
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq_pair
                  have hQeq : q_d.natAbs = Q := by
                    rcases hq_pair with rfl | rfl <;> simp
                  simp [hQeq]
                · intro q_d _ hnot_pair
                  split_ifs with hQeq
                  · exfalso
                    apply hnot_pair
                    simp only [Finset.mem_insert, Finset.mem_singleton]
                    exact Int.natAbs_eq_iff.mp hQeq
                  · rfl
            _ ≤ 2 * (2 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ (ε' / 2)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have : ({(Q : ℤ), -(Q : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_insert_le _ _
                exact_mod_cast this
            _ = 4 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ (ε' / 2) := by ring
        have hsum_Q :
            (∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
              (((innerErrFinset n X d e q_d a_e).filter fun r' ↦
                a_e ≠ 0 ∧ r' ≠ 0).card : ℝ)) ≤
            ∑ Q ∈ Qset, 4 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ (ε' / 2) := by
          have hgroup :
              (∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
                (((innerErrFinset n X d e q_d a_e).filter fun r' ↦
                  a_e ≠ 0 ∧ r' ≠ 0).card : ℝ)) =
              ∑ Q ∈ Qset, ∑ q_d ∈ qdFinset n X d,
                if q_d.natAbs = Q then
                  (∑ a_e ∈ aeFinset X d e q_d,
                    (((innerErrFinset n X d e q_d a_e).filter fun r' ↦
                      a_e ≠ 0 ∧ r' ≠ 0).card : ℝ))
                else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q_d hqd ↦ ?_
            have hQ_mem : q_d.natAbs ∈ Qset := by
              rw [mem_qdFinset] at hqd
              have hle : q_d.natAbs ≤ X / d := (natAbs_le_iff_abs_le _ _).mpr hqd.1
              exact Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hqd.2.1, hle⟩
            symm
            exact (Finset.sum_ite_eq Qset q_d.natAbs _).trans (ite_eq_left hQ_mem)
          rw [hgroup]
          exact Finset.sum_le_sum hterm_Q
        by_cases hXd0 : X / d = 0
        · have hQempty : Qset = ∅ := by simp [Qset, hXd0]
          rw [hQempty, Finset.sum_empty] at hsum_Q
          exact hsum_Q.trans (by positivity)
        · have hXd1 : 1 ≤ X / d := Nat.pos_of_ne_zero hXd0
          have hXd_real1 : (1 : ℝ) ≤ ((X / d : ℕ) : ℝ) := by exact_mod_cast hXd1
          have hXd_le_div : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ hd_real_pos]
            exact_mod_cast Nat.div_mul_le_self X d
          have hQ_bound : ∀ Q ∈ Qset,
              4 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ (ε' / 2) ≤
              4 * C₁ * ((n : ℝ) / (d : ℝ)) *
                ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) * (X : ℝ) ^ (ε' / 2) * (Q : ℝ)⁻¹ := by
            intro Q hQ
            rcases Finset.mem_Icc.mp hQ with ⟨hQ1, hQXd⟩
            have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ1
            have hQ_le_Xd : (Q : ℝ) ≤ (X : ℝ) / (d : ℝ) :=
              (Nat.cast_le.mpr hQXd).trans hXd_le_div
            have hnd_div : (((n / d) / Q : ℕ) : ℝ) ≤ ((n : ℝ) / (d : ℝ)) * (Q : ℝ)⁻¹ := by
              calc (((n / d) / Q : ℕ) : ℝ)
                  ≤ ((n / d : ℕ) : ℝ) / (Q : ℝ) := by
                    rw [le_div_iff₀ hQ_pos]
                    exact_mod_cast Nat.div_mul_le_self (n / d) Q
                _ ≤ ((n : ℝ) / (d : ℝ)) / (Q : ℝ) := by
                    refine div_le_div_of_nonneg_right ?_ hQ_pos.le
                    rw [le_div_iff₀ hd_real_pos]
                    exact_mod_cast Nat.div_mul_le_self n d
                _ = ((n : ℝ) / (d : ℝ)) * (Q : ℝ)⁻¹ := div_eq_mul_inv _ _
            have hQX_rpow : ((Q * X : ℕ) : ℝ) ^ (ε' / 2) ≤
                ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) * (X : ℝ) ^ (ε' / 2) := by
              push_cast
              rw [Real.mul_rpow (Nat.cast_nonneg Q) (Nat.cast_nonneg X)]
              exact mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (Nat.cast_nonneg Q) hQ_le_Xd (half_pos hε'_pos).le)
                (by positivity)
            calc 4 * C₁ * (((n / d) / Q : ℕ) : ℝ) * ((Q * X : ℕ) : ℝ) ^ (ε' / 2)
                ≤ 4 * C₁ * (((n : ℝ) / (d : ℝ)) * (Q : ℝ)⁻¹) *
                    (((X : ℝ) / (d : ℝ)) ^ (ε' / 2) * (X : ℝ) ^ (ε' / 2)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hnd_div (by positivity))
                    hQX_rpow (by positivity) (by positivity)
              _ = 4 * C₁ * ((n : ℝ) / (d : ℝ)) *
                    ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) * (X : ℝ) ^ (ε' / 2) * (Q : ℝ)⁻¹ := by ring
          have hlog_Xd : ∑ Q ∈ Qset, (Q : ℝ)⁻¹ ≤
              (4 / ε') * ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) := by
            have h1 := sum_Icc_inv_le_one_add_log_nat (X / d)
            rw [max_eq_right hXd_real1] at h1
            have h2 := one_add_log_le_rpow (half_pos hε'_pos) (by linarith) hXd_real1
            have h3 : (2 / (ε' / 2)) * ((X / d : ℕ) : ℝ) ^ (ε' / 2) ≤
                (4 / ε') * ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) := by
              have hdiv_eq : 2 / (ε' / 2) = 4 / ε' := by
                field_simp [hε'_pos.ne']
                norm_num
              rw [hdiv_eq]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hXd_le_div (half_pos hε'_pos).le)
                (by positivity)
            exact h1.trans (h2.trans h3)
          have hpow_comb : ((n : ℝ) / (d : ℝ)) *
              ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) * (X : ℝ) ^ (ε' / 2) *
              ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) ≤
              (1 / (d : ℝ) ^ (1 + ε')) * ((n : ℝ) * (X : ℝ) ^ ε) := by
            have hadd_half : ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) *
                ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) = ((X : ℝ) / (d : ℝ)) ^ ε' := by
              rw [← Real.rpow_add (by positivity)]
              congr 1
              ring
            have hdiv_pow : ((X : ℝ) / (d : ℝ)) ^ ε' = (X : ℝ) ^ ε' / (d : ℝ) ^ ε' :=
              Real.div_rpow hX_pos.le hd_real_pos.le ε'
            have hX_pow : (X : ℝ) ^ ε' * (X : ℝ) ^ (ε' / 2) ≤ (X : ℝ) ^ ε := by
              rw [← Real.rpow_add hX_pos]
              have hexp : ε' + ε' / 2 = (3 / 2 : ℝ) * ε' := by ring
              rw [hexp]
              exact Real.rpow_le_rpow_of_exponent_le hX_one hε'_le_eps
            have hd_pow : (d : ℝ) * (d : ℝ) ^ ε' = (d : ℝ) ^ (1 + ε') := by
              rw [Real.rpow_add hd_real_pos, Real.rpow_one]
            calc ((n : ℝ) / (d : ℝ)) * ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) *
                  (X : ℝ) ^ (ε' / 2) * ((X : ℝ) / (d : ℝ)) ^ (ε' / 2)
                = ((n : ℝ) / (d : ℝ)) * (((X : ℝ) / (d : ℝ)) ^ (ε' / 2) *
                    ((X : ℝ) / (d : ℝ)) ^ (ε' / 2)) * (X : ℝ) ^ (ε' / 2) := by ring
              _ = ((n : ℝ) * ((X : ℝ) ^ ε' * (X : ℝ) ^ (ε' / 2))) /
                    ((d : ℝ) * (d : ℝ) ^ ε') := by
                  rw [hadd_half, hdiv_pow]
                  ring
              _ ≤ ((n : ℝ) * (X : ℝ) ^ ε) / (d : ℝ) ^ (1 + ε') := by
                  rw [hd_pow]
                  exact div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hX_pow (Nat.cast_nonneg n)) (by positivity)
              _ = (1 / (d : ℝ) ^ (1 + ε')) * ((n : ℝ) * (X : ℝ) ^ ε) := by ring
          calc (∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
                (((innerErrFinset n X d e q_d a_e).filter fun r' ↦
                  a_e ≠ 0 ∧ r' ≠ 0).card : ℝ))
              ≤ ∑ Q ∈ Qset, 4 * C₁ * ((n : ℝ) / (d : ℝ)) *
                  ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) * (X : ℝ) ^ (ε' / 2) * (Q : ℝ)⁻¹ :=
                hsum_Q.trans (Finset.sum_le_sum hQ_bound)
            _ = 4 * C₁ * ((n : ℝ) / (d : ℝ)) *
                  ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) * (X : ℝ) ^ (ε' / 2) *
                  ∑ Q ∈ Qset, (Q : ℝ)⁻¹ := by
                rw [Finset.mul_sum]
            _ ≤ 4 * C₁ * ((n : ℝ) / (d : ℝ)) *
                  ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) * (X : ℝ) ^ (ε' / 2) *
                  ((4 / ε') * ((X : ℝ) / (d : ℝ)) ^ (ε' / 2)) :=
                mul_le_mul_of_nonneg_left hlog_Xd (by positivity)
            _ = 4 * C₁ * (4 / ε') * (((n : ℝ) / (d : ℝ)) *
                  ((X : ℝ) / (d : ℝ)) ^ (ε' / 2) * (X : ℝ) ^ (ε' / 2) *
                  ((X : ℝ) / (d : ℝ)) ^ (ε' / 2)) := by ring
            _ ≤ 4 * C₁ * (4 / ε') * ((1 / (d : ℝ) ^ (1 + ε')) * ((n : ℝ) * (X : ℝ) ^ ε)) :=
                mul_le_mul_of_nonneg_left hpow_comb (by positivity)
            _ = 4 * C₁ * (4 / ε') * (1 / (d : ℝ) ^ (1 + ε')) * ((n : ℝ) * (X : ℝ) ^ ε) := by ring
      calc (∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d, ∑ a_e ∈ aeFinset X d e q_d,
              (((innerErrFinset n X d e q_d a_e).filter fun r' ↦
                a_e ≠ 0 ∧ r' ≠ 0).card : ℝ))
          ≤ ∑ _e ∈ d.divisors,
              4 * C₁ * (4 / ε') * (1 / (d : ℝ) ^ (1 + ε')) * ((n : ℝ) * (X : ℝ) ^ ε) :=
            Finset.sum_le_sum hqd_sum_bound
        _ = (d.divisors.card : ℝ) *
              (4 * C₁ * (4 / ε') * (1 / (d : ℝ) ^ (1 + ε')) * ((n : ℝ) * (X : ℝ) ^ ε)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 4 * C₁ * (4 / ε') * ((d.divisors.card : ℝ) / (d : ℝ) ^ (1 + ε')) *
              ((n : ℝ) * (X : ℝ) ^ ε) := by ring
    calc (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
            ∑ a_e ∈ aeFinset X d e q_d,
              (((innerErrFinset n X d e q_d a_e).filter fun r' ↦
                a_e ≠ 0 ∧ r' ≠ 0).card : ℝ))
        ≤ ∑ d ∈ n.divisors,
            4 * C₁ * (4 / ε') * ((d.divisors.card : ℝ) / (d : ℝ) ^ (1 + ε')) *
              ((n : ℝ) * (X : ℝ) ^ ε) :=
          Finset.sum_le_sum hd_bound
      _ = (4 * C₁ * (4 / ε') *
            (∑ d ∈ n.divisors, (d.divisors.card : ℝ) / (d : ℝ) ^ (1 + ε'))) *
            ((n : ℝ) * (X : ℝ) ^ ε) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (4 * C₁ * (4 / ε') * C₂) * ((n : ℝ) * (X : ℝ) ^ ε) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC₂ n) (by positivity))
            (by positivity)
  have hexpand_tot : (12 + K) * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) *
      (1 + Real.log (X : ℝ)) + (n : ℝ) * (X : ℝ) ^ ε) =
      12 * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ))) +
        K * ((n : ℝ) * (X : ℝ) ^ ε) +
        (12 * ((n : ℝ) * (X : ℝ) ^ ε) +
          K * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)))) := by
    ring
  have hrem_nn : 0 ≤ 12 * ((n : ℝ) * (X : ℝ) ^ ε) +
      K * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ))) := by
    positivity
  calc (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          ∑ a_e ∈ aeFinset X d e q_d, (innerErrFinset n X d e q_d a_e).card : ℝ)
      = (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          ∑ a_e ∈ aeFinset X d e q_d,
            (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e = 0 ∨ r' = 0).card : ℝ)) +
        (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          ∑ a_e ∈ aeFinset X d e q_d,
            (((innerErrFinset n X d e q_d a_e).filter fun r' ↦ a_e ≠ 0 ∧ r' ≠ 0).card : ℝ)) := by
        simp_rw [hsplit_inner, Finset.sum_add_distrib]
    _ ≤ 12 * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ))) +
          K * ((n : ℝ) * (X : ℝ) ^ ε) := add_le_add hzero_total hnonzero_total
    _ ≤ (12 + K) * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) +
          (n : ℝ) * (X : ℝ) ^ ε) := by
        linarith

end TruncationErrorBound

end Papers.arxiv_2509_16890
