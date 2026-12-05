module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghao Liang, Qunying Liao, "Two classes
   of NMDS codes from Roth-Lempel codes", arXiv:2506.19346 (v1),
   https://arxiv.org/abs/2506.19346v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19346.SubsetSum

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Vanishing Criteria for Subset-Sum Counts over Finite Fields

This module formalizes Lemmas 2.4 and 2.5 from
Section 2 of Zhonghao Liang and Qunying Liao, *"Two classes of NMDS codes from Roth-Lempel codes"*
(`arXiv:2506.19346v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with sharp boundary counterexamples.

## Main declarations

* `Papers.arxiv_2506_19346.subsetSumCount_field_eq_zero_iff`: characterization of
  `#N(k, b, 𝔽_q) = 0` for `2 ≤ k ≤ q - 2`.
* `Papers.arxiv_2506_19346.subsetSumCount_units_eq_zero_iff`: sharp characterization of
  `#N(k, b, 𝔽_q^*) = 0` for `2 ≤ k ≤ q - 3`.
* `Papers.arxiv_2506_19346.subsetSumCount_units_ne_zero_of_ne_zero`: nonvanishing of
  `#N(k, b, 𝔽_q^*)` for `1 ≤ k ≤ q - 2` and `b ≠ 0`.
* `Papers.arxiv_2506_19346.subsetSumCount_units_zero_eq_zero_iff`,
  `Papers.arxiv_2506_19346.subsetSumCount_units_zero_eq_zero_iff_of_three_le`: exact
  characterization of `#N(k - 1, 0, 𝔽_q^*) = 0`.
* `Papers.arxiv_2506_19346.errata_lemma2_4_counterexample`,
  `Papers.arxiv_2506_19346.errata_lemma2_5_counterexample`: boundary counterexamples at
  `(q = 5, k = 3 = q - 2)` and `(q = 8, k = 2)`.
-/

public section

namespace Papers.arxiv_2506_19346

private lemma neg_one_pow_eq_or (n : ℕ) : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 :=
  (Nat.even_or_odd n).imp Even.neg_one_pow Odd.neg_one_pow

private lemma int_add_neg_one_pow_ne_zero {A B : ℤ} (k : ℕ) (hB : 0 ≤ B) (hAB : B < A) :
    A + (-1 : ℤ) ^ k * B ≠ 0 := by
  rcases neg_one_pow_eq_or k with h | h <;> rw [h] <;> linarith

private lemma int_add_liWan_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {A C : ℤ} (k : ℕ) (b : F) (hC : 0 ≤ C) (hAC : ((Fintype.card F : ℤ) - 1) * C < A) :
    A + (-1 : ℤ) ^ k * liWanWeight b * C ≠ 0 := by
  have hq2 : (2 : ℤ) ≤ Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have hli : |liWanWeight b| ≤ (Fintype.card F : ℤ) - 1 := by
    rw [liWanWeight_def]
    split_ifs <;> [rw [abs_of_nonneg (by omega)]; (rw [abs_neg, abs_one]; omega)]
  have habs : |(-1 : ℤ) ^ k * liWanWeight b * C| ≤ ((Fintype.card F : ℤ) - 1) * C := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hli hC
  have hneg := neg_le_of_abs_le habs
  linarith

private lemma choose_mul_choose_le_add_choose {A B r s : ℕ} :
    A.choose r * B.choose s ≤ (A + B).choose (r + s) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ A.choose ij.1 * B.choose ij.2)
    (a := (r, s)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_antidiagonal.mpr rfl)

private lemma choose_le_choose_of_two_mul_le {N r s : ℕ} (hrs : r ≤ s) (hsN : 2 * s ≤ N) :
    N.choose r ≤ N.choose s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have hstep : N.choose (r + d) ≤ N.choose (r + d + 1) := by
      have hmul := Nat.choose_succ_right_eq N (r + d)
      have hle : N.choose (r + d) * (r + d + 1) ≤ N.choose (r + d) * (N - (r + d)) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [← hmul] at hle
      exact Nat.le_of_mul_le_mul_right hle (by omega)
    exact h1.trans (by simpa [Nat.add_assoc] using hstep)

private lemma choose_le_choose_of_le_sub {N r s : ℕ} (hrs : r ≤ s) (hsn : s ≤ N - r) :
    N.choose r ≤ N.choose s := by
  by_cases hs2 : 2 * s ≤ N
  · exact choose_le_choose_of_two_mul_le hrs hs2
  · rw [← Nat.choose_symm (by omega : s ≤ N)]
    exact choose_le_choose_of_two_mul_le (by omega) (by omega)

private lemma choose_lt_choose_of_lt {a b r : ℕ} (hr : 1 ≤ r) (hrb : r ≤ b) (hab : a < b) :
    a.choose r < b.choose r := by
  have h1 : a.choose r ≤ (b - 1).choose r := Nat.choose_le_choose r (by omega)
  have hrec := Nat.choose_succ_succ (b - 1) (r - 1)
  rw [show (b - 1).succ = b by omega, show (r - 1).succ = r by omega] at hrec
  have hpos : 0 < (b - 1).choose (r - 1) := Nat.choose_pos (by omega)
  omega

private lemma choose_two_le_of_two_le {N r : ℕ} (hr2 : 2 ≤ r) (hrN : r ≤ N - 2) :
    N * (N - 1) / 2 ≤ N.choose r := by
  rw [← Nat.choose_two_right]
  exact choose_le_choose_of_le_sub hr2 (by omega)

private lemma mul_pred_mul_choose {n k : ℕ} (hn2 : 2 ≤ n) (hk2 : 2 ≤ k) :
    k * (k - 1) * n.choose k = n * (n - 1) * (n - 2).choose (k - 2) := by
  have h1 := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  have h2 := Nat.add_one_mul_choose_eq (n - 2) (k - 2)
  rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h1
  rw [show n - 2 + 1 = n - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h2
  calc k * (k - 1) * n.choose k
      = (k - 1) * (n.choose k * k) := by ring
    _ = (k - 1) * (n * (n - 1).choose (k - 1)) := by rw [← h1]
    _ = n * ((n - 1).choose (k - 1) * (k - 1)) := by ring
    _ = n * ((n - 1) * (n - 2).choose (k - 2)) := by rw [← h2]
    _ = n * (n - 1) * (n - 2).choose (k - 2) := by ring

private lemma card_eq_pow_finrank_aux (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] :
    Fintype.card F = p ^ Module.finrank (ZMod p) F := by
  rw [Module.card_eq_pow_finrank (K := ZMod p) (V := F), ZMod.card]

private lemma even_card_iff_ringChar_eq_two {F : Type*} [Field F] [Fintype F] :
    Even (Fintype.card F) ↔ ringChar F = 2 := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hchar : CharP F p := ringChar.charP F
  have halg : Algebra (ZMod p) F := ZMod.algebra F p
  have hdvd : p ∣ Fintype.card F := ringChar_dvd_card
  constructor
  · intro hev
    have h2 : 2 ∣ Fintype.card F := even_iff_two_dvd.mp hev
    have hpow : Fintype.card F = p ^ Module.finrank (ZMod p) F :=
      card_eq_pow_finrank_aux F p
    rw [hpow] at h2
    have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    exact (Nat.Prime.dvd_iff_eq hp.out Nat.prime_two.ne_one).mp h2p
  · intro hp2
    rw [even_iff_two_dvd, ← hp2]
    exact hdvd

private lemma even_half_of_char_two {F : Type*} [Field F] [Fintype F]
    (hp2 : ringChar F = 2) {Q : ℕ} (hQ : Fintype.card F = 2 * Q) (hQ2 : 2 ≤ Q) : Even Q := by
  have hchar2 : CharP F 2 := hp2 ▸ ringChar.charP F
  have halg2 : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hpow : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F :=
    card_eq_pow_finrank_aux F 2
  have hd2 : 2 ≤ Module.finrank (ZMod 2) F := by
    rcases hdim : Module.finrank (ZMod 2) F with _ | _ | d <;> rw [hdim] at hpow <;> omega
  have hQ_pow : Q = 2 ^ (Module.finrank (ZMod 2) F - 1) := by
    have : 2 * Q = 2 * 2 ^ (Module.finrank (ZMod 2) F - 1) := by
      rw [← pow_succ', show Module.finrank (ZMod 2) F - 1 + 1 =
        Module.finrank (ZMod 2) F by omega, ← hpow, hQ]
    omega
  exact even_iff_two_dvd.mpr (hQ_pow ▸ dvd_pow_self 2 (by omega))

/-- **Lemma 2.4 (`\label{subsetsumneq0}`, field case)**: For `2 ≤ k ≤ q - 2`,
`#N(k, b, 𝔽_q) = 0` if and only if `q` is even and `(k, b) ∈ {(2, 0), (q - 2, 0)}`. -/
theorem subsetSumCount_field_eq_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ Fintype.card F - 2) (b : F) :
    subsetSumCount (Finset.univ : Finset F) k b = 0 ↔
      Even (Fintype.card F) ∧ ((k = 2 ∧ b = 0) ∨ (k = Fintype.card F - 2 ∧ b = 0)) := by
  set p := ringChar F
  set q := Fintype.card F
  have hkq' : k ≤ q - 2 := hkq
  have hp : p.Prime := CharP.char_is_prime F p
  have hp_dvd : p ∣ q := ringChar_dvd_card
  have hq4 : 4 ≤ q := by omega
  have hq_pos : (0 : ℤ) < q := by exact_mod_cast Fintype.card_pos
  have hf := subsetSumCount_field_eq (by omega : k ≤ q) b
  have hzero_iff : subsetSumCount (Finset.univ : Finset F) k b = 0 ↔
      (q : ℤ) * (subsetSumCount (Finset.univ : Finset F) k b : ℤ) = 0 :=
    ⟨fun h ↦ by rw [h]; simp, fun h ↦ by exact_mod_cast (mul_eq_zero.mp h).resolve_left (by omega)⟩
  rw [hzero_iff, hf]
  by_cases hpk : p ∣ k
  · simp only [show ringChar F ∣ k from hpk, not_true_eq_false, ↓reduceIte]
    rcases hpk with ⟨m, hm⟩
    rcases hp_dvd with ⟨Q, hQ⟩
    have hm_div : k / p = m := by rw [hm, Nat.mul_div_cancel_left _ hp.pos]
    have hQ_div : q / p = Q := by rw [hQ, Nat.mul_div_cancel_left _ hp.pos]
    rw [hm_div, hQ_div]
    have hm1 : 1 ≤ m := by
      rcases m with _ | m
      · simp at hm; omega
      · exact Nat.succ_pos m
    have hmQ : m ≤ Q - 1 := by
      have h2 : m < Q := Nat.lt_of_mul_lt_mul_left (by omega : p * m < p * Q)
      omega
    by_cases hp2 : p = 2
    · have hev : Even q := even_iff_two_dvd.mpr (hp2 ▸ ⟨Q, hQ⟩)
      have hk2m : k = 2 * m := by rw [hm, hp2]
      have hq2Q : q = 2 * Q := by rw [hQ, hp2]
      have hQ_even : Even Q := even_half_of_char_two hp2 hq2Q (by omega)
      by_cases hb0 : b = 0
      · subst hb0
        have hli : liWanWeight (0 : F) = (q : ℤ) - 1 := liWanWeight_zero
        rw [hli, show (-1 : ℤ) ^ (k + m) = (-1 : ℤ) ^ m by
          rw [hk2m, show 2 * m + m = m + 2 * m by ring, pow_add, pow_mul]; norm_num]
        by_cases hm1_eq : m = 1
        · subst hm1_eq
          have hk_eq : k = 2 := by omega
          simp only [hk_eq, hev, true_and, true_or, pow_one, neg_one_mul, Nat.choose_one_right]
          have hch2 : (q.choose 2 : ℤ) = ((q : ℤ) - 1) * (Q : ℤ) := by
            rw [Nat.choose_two_right, hq2Q, show 2 * Q * (2 * Q - 1) / 2 = (2 * Q - 1) * Q by
              rw [show 2 * Q * (2 * Q - 1) = 2 * ((2 * Q - 1) * Q) by ring,
                Nat.mul_div_cancel_left _ (by norm_num)]]
            push_cast [show 1 ≤ 2 * Q by omega]
            ring
          rw [hch2, ← show (q : ℤ) = Fintype.card F from rfl]
          ring
        · by_cases hmQ_eq : m = Q - 1
          · subst hmQ_eq
            have hk_eq : k = q - 2 := by omega
            have hm_odd : Odd (Q - 1) := by
              rcases hQ_even with ⟨t, ht⟩
              exact ⟨t - 1, by omega⟩
            rw [hm_odd.neg_one_pow]
            simp only [hk_eq, hev, true_and, or_true, neg_one_mul]
            have hchQ : (Q.choose (Q - 1) : ℤ) = (Q : ℤ) := by
              rw [Nat.choose_symm_of_eq_add (by omega : Q = (Q - 1) + 1), Nat.choose_one_right]
            have hchq : (q.choose (q - 2) : ℤ) = ((q : ℤ) - 1) * (Q : ℤ) := by
              rw [← Nat.choose_symm (by omega : q - 2 ≤ q), show q - (q - 2) = 2 by omega,
                Nat.choose_two_right, hq2Q, show 2 * Q * (2 * Q - 1) / 2 = (2 * Q - 1) * Q by
                rw [show 2 * Q * (2 * Q - 1) = 2 * ((2 * Q - 1) * Q) by ring,
                  Nat.mul_div_cancel_left _ (by norm_num)]]
              push_cast [show 1 ≤ 2 * Q by omega]
              ring
            rw [hchQ, hchq, ← show (q : ℤ) = Fintype.card F from rfl]
            ring
          · have hk_ne2 : k ≠ 2 := by omega
            have hk_neq2 : k ≠ q - 2 := by omega
            simp only [hk_ne2, hk_neq2, false_and, or_false, and_false, iff_false]
            have hstrict : (q - 1) * Q.choose m < q.choose k := by
              have hid1 := mul_pred_mul_choose (by omega : 2 ≤ q) hk2
              have hid2 : m * Q.choose m = Q * (Q - 1).choose (m - 1) := by
                have h1 := Nat.add_one_mul_choose_eq (Q - 1) (m - 1)
                rw [show Q - 1 + 1 = Q by omega, show m - 1 + 1 = m by omega] at h1
                linarith
              have hQ4 : 4 ≤ Q := by omega
              have h1 : (k - 1) * (Q - 1).choose (m - 1) < (q - 2).choose (k - 2) := by
                by_cases hm2 : m = 2
                · subst hm2
                  have hk_eq : k = 4 := by omega
                  simp only [Nat.reduceSubDiff, Nat.choose_one_right, hk_eq]
                  have hch2 : (q - 2).choose 2 = (Q - 1) * (2 * Q - 3) := by
                    rw [Nat.choose_two_right, hq2Q,
                      show 2 * Q - 2 = 2 * (Q - 1) by omega,
                      show 2 * (Q - 1) - 1 = 2 * Q - 3 by omega,
                      show 2 * (Q - 1) * (2 * Q - 3) = 2 * ((Q - 1) * (2 * Q - 3)) by ring,
                      Nat.mul_div_cancel_left _ (by norm_num)]
                  rw [hch2]
                  have h2Q3 : 5 ≤ 2 * Q - 3 := by omega
                  have hQ1_pos : 1 ≤ Q - 1 := by omega
                  nlinarith
                · have hvand : (Q - 1).choose (m - 1) * (Q - 1).choose (m - 1) ≤
                      (q - 2).choose (k - 2) := by
                    have h := choose_mul_choose_le_add_choose (A := Q - 1) (B := Q - 1)
                      (r := m - 1) (s := m - 1)
                    rwa [show (Q - 1) + (Q - 1) = q - 2 by omega,
                      show (m - 1) + (m - 1) = k - 2 by omega] at h
                  have hquad := choose_two_le_of_two_le
                    (N := Q - 1) (r := m - 1) (by omega) (by omega)
                  rw [show Q - 1 - 1 = Q - 2 by omega] at hquad
                  have hdiv_eq : 2 * ((Q - 1) * (Q - 2) / 2) = (Q - 1) * (Q - 2) := by
                    have hd := Nat.mul_div_cancel' (Nat.even_mul_pred_self (Q - 1)).two_dvd
                    rwa [show Q - 1 - 1 = Q - 2 by omega] at hd
                  have hdiv2 : (Q - 1) * (Q - 2) ≤ 2 * ((Q - 1).choose (m - 1)) := by omega
                  have hm3 : 3 ≤ m := by omega
                  have hQ5 : 5 ≤ Q := by omega
                  have hQ2_ge3 : 3 ≤ Q - 2 := by omega
                  have hk_bound : k - 1 < 2 * (Q - 2) := by omega
                  have hQ_sub : Q - 1 = (Q - 2) + 1 := by omega
                  have hmid : k - 1 < (Q - 1).choose (m - 1) := by nlinarith
                  exact lt_of_lt_of_le
                    (Nat.mul_lt_mul_of_pos_right hmid (Nat.choose_pos (by omega))) hvand
              have h2 : q * (q - 1) * ((k - 1) * (Q - 1).choose (m - 1)) <
                  q * (q - 1) * (q - 2).choose (k - 2) :=
                Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (by omega) (by omega))
              rw [← hid1] at h2
              have h3 : q * (q - 1) * ((k - 1) * (Q - 1).choose (m - 1)) =
                  k * (k - 1) * ((q - 1) * Q.choose m) := by
                calc q * (q - 1) * ((k - 1) * (Q - 1).choose (m - 1))
                    = 2 * (k - 1) * (q - 1) * (Q * (Q - 1).choose (m - 1)) := by rw [hq2Q]; ring
                  _ = 2 * (k - 1) * (q - 1) * (m * Q.choose m) := by rw [hid2]
                  _ = k * (k - 1) * ((q - 1) * Q.choose m) := by rw [hk2m]; ring
              rw [h3] at h2
              exact Nat.lt_of_mul_lt_mul_left h2
            have hint : ((q : ℤ) - 1) * (Q.choose m : ℤ) < (q.choose k : ℤ) := by
              have hcast : (((q - 1) * Q.choose m : ℕ) : ℤ) < (q.choose k : ℤ) := by
                exact_mod_cast hstrict
              push_cast [show 1 ≤ q by omega] at hcast
              exact hcast
            rw [mul_assoc]
            exact int_add_neg_one_pow_ne_zero m (mul_nonneg (by omega) (Nat.cast_nonneg _)) hint
      · rw [liWanWeight_of_ne_zero hb0]
        simp only [hb0, and_false, or_false, iff_false]
        have hlt : Q.choose m < q.choose k := by
          by_cases hmQ_eq : m = Q - 1
          · subst hmQ_eq
            rw [Nat.choose_symm_of_eq_add (by omega : Q = (Q - 1) + 1), Nat.choose_one_right]
            have hq_le : q ≤ q.choose k := by
              calc q = q.choose 1 := (Nat.choose_one_right q).symm
                _ ≤ q.choose k := choose_le_choose_of_le_sub (N := q) (by omega) (by omega)
            omega
          · have hmQ2 : m ≤ Q - 2 := by omega
            by_cases hmk : k ≤ q - m
            · exact lt_of_lt_of_le
                (choose_lt_choose_of_lt (a := Q) (b := q) (r := m) hm1 (by omega) (by omega))
                (choose_le_choose_of_le_sub (N := q) (r := m) (s := k) (by omega) hmk)
            · set r := q - k
              have hr2 : 2 ≤ r := by omega
              have hrm : r < m := by omega
              have hQr : Q - m ≤ r := by omega
              calc Q.choose m
                  = Q.choose (Q - m) := (Nat.choose_symm (by omega : m ≤ Q)).symm
                _ ≤ Q.choose r := choose_le_choose_of_le_sub (N := Q) hQr (by omega)
                _ < q.choose r :=
                    choose_lt_choose_of_lt (a := Q) (b := q) (r := r) (by omega)
                      (by omega) (by omega)
                _ = q.choose k := Nat.choose_symm (by omega : k ≤ q)
        have hint : (Q.choose m : ℤ) < (q.choose k : ℤ) := by exact_mod_cast hlt
        rw [show (q.choose k : ℤ) + (-1 : ℤ) ^ (k + m) * (-1) * (Q.choose m : ℤ) =
            (q.choose k : ℤ) + (-1 : ℤ) ^ (k + m + 1) * (Q.choose m : ℤ) by rw [pow_succ]]
        exact int_add_neg_one_pow_ne_zero (k + m + 1) (by positivity) hint
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hnot_ev : ¬ Even q := fun hev ↦ hp2 (even_card_iff_ringChar_eq_two.mp hev)
      simp only [hnot_ev, false_and, iff_false]
      have hQ2 : 2 ≤ Q := by
        rcases Q with _ | _ | Q
        · simp at hQ; omega
        · simp at hQ; omega
        · omega
      have hq_ge3Q : 3 * Q ≤ q := by nlinarith
      have hk_ge3m : 3 * m ≤ k := by nlinarith
      have hqk_ge : 3 * (Q - m) ≤ q - k := by
        have h1 : p * (Q - m) = q - k := by
          rw [Nat.mul_sub_left_distrib, ← hQ, ← hm]
        have h2 : 3 * (Q - m) ≤ p * (Q - m) := Nat.mul_le_mul_right (Q - m) hp3
        omega
      have hstrict : (q - 1) * Q.choose m < q.choose k := by
        have hid1 := mul_pred_mul_choose (by omega : 2 ≤ q) hk2
        have hid2 : m * Q.choose m = Q * (Q - 1).choose (m - 1) := by
          have h1 := Nat.add_one_mul_choose_eq (Q - 1) (m - 1)
          rw [show Q - 1 + 1 = Q by omega, show m - 1 + 1 = m by omega] at h1
          linarith
        have hvand : (Q - 1).choose (m - 1) * (q - Q - 1).choose (k - m - 1) ≤
            (q - 2).choose (k - 2) := by
          have h := choose_mul_choose_le_add_choose (A := Q - 1) (B := q - Q - 1)
            (r := m - 1) (s := k - m - 1)
          rwa [show (Q - 1) + (q - Q - 1) = q - 2 by omega,
            show (m - 1) + (k - m - 1) = k - 2 by omega] at h
        have hB : q - Q - 1 ≤ (q - Q - 1).choose (k - m - 1) := by
          calc q - Q - 1 = (q - Q - 1).choose 1 := (Nat.choose_one_right (q - Q - 1)).symm
            _ ≤ (q - Q - 1).choose (k - m - 1) :=
                choose_le_choose_of_le_sub (N := q - Q - 1) (by omega) (by omega)
        have h1 : (k - 1) * (Q - 1).choose (m - 1) < (q - 2).choose (k - 2) := by
          have hk_sub : k + p ≤ q := by
            have h1 : p * (m + 1) ≤ q := by rw [hQ]; exact Nat.mul_le_mul_left p (by omega)
            have h2 : p * (m + 1) = p * m + p := by ring
            omega
          have hB_lt : k - 1 < (q - Q - 1).choose (k - m - 1) := by
            by_cases hs1 : k - m - 1 = 1
            · rw [hs1, Nat.choose_one_right]
              have hp3_eq : p = 3 := by
                by_contra hp4
                have h4m : 4 * m ≤ k := by rw [hm]; exact Nat.mul_le_mul_right m (by omega)
                omega
              have hm1_eq : m = 1 := by
                have : 3 * m = k := by rw [← hp3_eq]; exact hm.symm
                omega
              have hk3 : k = 3 := by
                have : 3 * m = k := by rw [← hp3_eq]; exact hm.symm
                omega
              omega
            · have hB_sub : 2 ≤ (q - Q - 1) - (k - m - 1) := by omega
              have h2 := choose_two_le_of_two_le (N := q - Q - 1) (r := k - m - 1)
                (by omega) (by omega)
              have hdiv_eq : 2 * ((q - Q - 1) * (q - Q - 1 - 1) / 2) =
                  (q - Q - 1) * (q - Q - 1 - 1) :=
                Nat.mul_div_cancel' (Nat.even_mul_pred_self (q - Q - 1)).two_dvd
              have hB4 : 4 ≤ q - Q - 1 := by omega
              have hquadB : 3 * (q - Q - 1) ≤ (q - Q - 1) * (q - Q - 1 - 1) := by
                have hmul := Nat.mul_le_mul_right (q - Q - 1) (by omega : 3 ≤ q - Q - 1 - 1)
                rwa [mul_comm (q - Q - 1 - 1) (q - Q - 1)] at hmul
              omega
          calc (k - 1) * (Q - 1).choose (m - 1)
              < (q - Q - 1).choose (k - m - 1) * (Q - 1).choose (m - 1) :=
                Nat.mul_lt_mul_of_pos_right hB_lt (Nat.choose_pos (by omega))
            _ = (Q - 1).choose (m - 1) * (q - Q - 1).choose (k - m - 1) := mul_comm _ _
            _ ≤ (q - 2).choose (k - 2) := hvand
        have h2 : q * (q - 1) * ((k - 1) * (Q - 1).choose (m - 1)) <
            q * (q - 1) * (q - 2).choose (k - 2) :=
          Nat.mul_lt_mul_of_pos_left h1 (Nat.mul_pos (by omega) (by omega))
        rw [← hid1] at h2
        have h3 : q * (q - 1) * ((k - 1) * (Q - 1).choose (m - 1)) =
            k * (k - 1) * ((q - 1) * Q.choose m) := by
          calc q * (q - 1) * ((k - 1) * (Q - 1).choose (m - 1))
              = p * (k - 1) * (q - 1) * (Q * (Q - 1).choose (m - 1)) := by rw [hQ]; ring
            _ = p * (k - 1) * (q - 1) * (m * Q.choose m) := by rw [hid2]
            _ = k * (k - 1) * ((q - 1) * Q.choose m) := by rw [hm]; ring
        rw [h3] at h2
        exact Nat.lt_of_mul_lt_mul_left h2
      have hint : ((q : ℤ) - 1) * (Q.choose m : ℤ) < (q.choose k : ℤ) := by
        have hcast : (((q - 1) * Q.choose m : ℕ) : ℤ) < (q.choose k : ℤ) := by
          exact_mod_cast hstrict
        push_cast [show 1 ≤ q by omega] at hcast
        exact hcast
      exact int_add_liWan_ne_zero (k + m) b (by positivity) hint
  · simp only [show ¬ ringChar F ∣ k from hpk, not_false_eq_true, ↓reduceIte]
    have hpos_ch : (0 : ℤ) < (q.choose k : ℤ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hne : ((q.choose k : ℤ) = 0) ↔ False := ⟨fun h ↦ by omega, False.elim⟩
    rw [hne, false_iff, not_and]
    intro hev hk_cases
    have hp2 : p = 2 := even_card_iff_ringChar_eq_two.mp hev
    apply hpk
    rw [hp2]
    rcases hk_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact dvd_refl 2
    · exact Nat.dvd_sub (even_iff_two_dvd.mp hev) (dvd_refl 2)

/-- **Lemma 2.4 (`\label{subsetsumneq0}`, sharp unit-set case)**: Over `𝔽_q^*`, for
`2 ≤ k ≤ q - 3`, `#N(k, b, 𝔽_q^*) = 0` iff `q` is even and `(k, b) ∈ {(2, 0), (q - 3, 0)}`.
(For `k = q - 2` and odd `q ≥ 5`, `#N(q - 2, 0, 𝔽_q^*) = 0` also holds since
`∑_{x ∈ 𝔽_q^*} x = 0`; see `errata_lemma2_4_counterexample`.) -/
theorem subsetSumCount_units_eq_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ Fintype.card F - 3) (b : F) :
    subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) k b = 0 ↔
      Even (Fintype.card F) ∧ ((k = 2 ∧ b = 0) ∨ (k = Fintype.card F - 3 ∧ b = 0)) := by
  let p := ringChar F
  let q := Fintype.card F
  have hkq' : k ≤ q - 3 := hkq
  have hp : p.Prime := CharP.char_is_prime F p
  have hp_dvd : p ∣ q := ringChar_dvd_card
  have hq5 : 5 ≤ q := by omega
  have hq_pos : (0 : ℤ) < q := by exact_mod_cast Fintype.card_pos
  have hu := subsetSumCount_units_eq (by omega : k ≤ q - 1) b
  change (q : ℤ) * (subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) k b : ℤ) =
    ((q - 1).choose k : ℤ) +
      (-1 : ℤ) ^ (k + k / p) * liWanWeight b * ((q / p - 1).choose (k / p) : ℤ) at hu
  have hzero_iff : subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) k b = 0 ↔
      (q : ℤ) * (subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) k b : ℤ) = 0 :=
    ⟨fun h ↦ by rw [h]; simp, fun h ↦ by exact_mod_cast (mul_eq_zero.mp h).resolve_left (by omega)⟩
  rw [hzero_iff, hu]
  rcases hp_dvd with ⟨Q, hQ⟩
  have hQ_div : q / p = Q := by rw [hQ, Nat.mul_div_cancel_left _ hp.pos]
  rw [hQ_div]
  set m := k / p
  have hdiv_mod : p * m + k % p = k := Nat.div_add_mod k p
  have hmod_lt : k % p < p := Nat.mod_lt k hp.pos
  have hm_le : m ≤ Q - 1 := by
    have h2 : m < Q := Nat.lt_of_mul_lt_mul_left (by omega : p * m < p * Q)
    omega
  have hquad_q1 : (q - 1) < (q - 1).choose k := by
    have h2 := choose_two_le_of_two_le (N := q - 1) (r := k) hk2 (by omega)
    have hmul : 2 * ((q - 1) * (q - 2) / 2) = (q - 1) * (q - 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self (q - 1)).two_dvd
    have hq3' : 3 ≤ q - 2 := by omega
    have hq4' : q - 1 = (q - 2) + 1 := by omega
    have hq_le : 2 * (q - 1) < (q - 1) * (q - 2) := by nlinarith
    have h2' : (q - 1) * (q - 2) / 2 ≤ (q - 1).choose k := by
      simpa only [show q - 1 - 1 = q - 2 by omega] using h2
    omega
  by_cases hm0 : m = 0
  · rw [hm0, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have h2 : ((q : ℤ) - 1) * 1 < ((q - 1).choose k : ℤ) := by
      rw [mul_one]
      have hcast : ((q - 1 : ℕ) : ℤ) < ((q - 1).choose k : ℤ) := by exact_mod_cast hquad_q1
      push_cast [show 1 ≤ q by omega] at hcast
      exact hcast
    have hne_val := int_add_liWan_ne_zero (F := F) (k + 0) b zero_le_one h2
    rw [mul_one] at hne_val
    have hne : (((q - 1).choose k : ℤ) + (-1 : ℤ) ^ (k + 0) * liWanWeight b = 0) ↔ False :=
      ⟨hne_val, False.elim⟩
    rw [hne, false_iff, not_and]
    intro hev _
    have hp2 : p = 2 := even_card_iff_ringChar_eq_two.mp hev
    have hkm : k / p = 0 := hm0
    rw [hp2] at hkm
    omega
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    by_cases hp2 : p = 2
    · have hev : Even q := even_iff_two_dvd.mpr (hp2 ▸ ⟨Q, hQ⟩)
      have hq2Q : q = 2 * Q := by rw [hQ, hp2]
      have hQ_even : Even Q := even_half_of_char_two hp2 hq2Q (by omega)
      have hQ4 : 4 ≤ Q := by rcases hQ_even with ⟨t, ht⟩; omega
      have h2m_le : 2 * m ≤ k := by rw [← hp2]; exact Nat.mul_div_le k p
      have hmQ2 : m ≤ Q - 2 := by omega
      have hmod2 : k % p = 0 ∨ k % p = 1 := by
        have : k % 2 < 2 := Nat.mod_lt k (by norm_num)
        omega
      by_cases hb0 : b = 0
      · subst hb0
        have hli : liWanWeight (0 : F) = (q : ℤ) - 1 := liWanWeight_zero
        rw [hli]
        rcases hmod2 with hr0 | hr1
        · have hk2m : k = 2 * m := by
            have hdm := hdiv_mod
            rw [hp2] at hdm hr0
            rw [hr0, add_zero] at hdm
            exact hdm.symm
          by_cases hm1_eq : m = 1
          · have hk2_eq : k = 2 := by omega
            have hm_div : m = 1 := hm1_eq
            rw [hm_div]
            simp only [hk2_eq, show Even (Fintype.card F) from hev, true_and, true_or, iff_true,
              Nat.choose_two_right, Nat.choose_one_right]
            have hsign : (-1 : ℤ) ^ (2 + 1) = -1 := by norm_num
            rw [hsign]
            have hch2 : (((q - 1) * (q - 1 - 1) / 2 : ℕ) : ℤ) =
                ((q : ℤ) - 1) * ((Q : ℤ) - 1) := by
              rw [show q - 1 = 2 * Q - 1 by omega, show 2 * Q - 1 - 1 = 2 * (Q - 1) by omega,
                show (2 * Q - 1) * (2 * (Q - 1)) = 2 * ((2 * Q - 1) * (Q - 1)) by ring,
                Nat.mul_div_cancel_left _ (by norm_num)]
              push_cast [show 1 ≤ Q by omega, show 1 ≤ 2 * Q by omega]
              have hq_cast : (q : ℤ) = 2 * (Q : ℤ) := by exact_mod_cast hq2Q
              rw [hq_cast]
            rw [hch2, Nat.cast_sub (by omega : 1 ≤ Q), Nat.cast_one]
            ring
          · have hk_ne2 : k ≠ 2 := by omega
            have hk_neq3 : k ≠ q - 3 := by omega
            simp only [hk_ne2, show k ≠ Fintype.card F - 3 from hk_neq3, false_and, or_false,
              and_false, iff_false]
            have hstrict : (q - 1) * (Q - 1).choose m < (q - 1).choose k := by
              by_cases hQ4_eq : Q = 4
              · have hm2 : m = 2 := by omega
                have hk4 : k = 4 := by omega
                have hq8 : q = 8 := by omega
                rw [hq8, hQ4_eq, hm2, hk4]
                decide
              · have hQ6 : 6 ≤ Q := by rcases hQ_even with ⟨t, ht⟩; omega
                have hvand : (Q - 1).choose m * Q.choose m ≤ (q - 1).choose k := by
                  have h := choose_mul_choose_le_add_choose (A := Q - 1) (B := Q) (r := m) (s := m)
                  rwa [show (Q - 1) + Q = q - 1 by omega, show m + m = k by omega] at h
                have hQch : q - 1 < Q.choose m := by
                  have h2 := choose_two_le_of_two_le (N := Q) (r := m) (by omega) hmQ2
                  have hdiv : 2 * (Q * (Q - 1) / 2) = Q * (Q - 1) :=
                    Nat.mul_div_cancel' (Nat.even_mul_pred_self Q).two_dvd
                  have hQ1 : Q = (Q - 1) + 1 := by omega
                  have hq1 : q - 1 < 2 * Q := by omega
                  have hquadQ : 2 * (q - 1) < Q * (Q - 1) := by nlinarith
                  omega
                calc (q - 1) * (Q - 1).choose m
                    < Q.choose m * (Q - 1).choose m :=
                      Nat.mul_lt_mul_of_pos_right hQch (Nat.choose_pos (by omega))
                  _ = (Q - 1).choose m * Q.choose m := mul_comm _ _
                  _ ≤ (q - 1).choose k := hvand
            have hint : ((q : ℤ) - 1) * ((Q - 1).choose m : ℤ) < ((q - 1).choose k : ℤ) := by
              have hcast : (((q - 1) * (Q - 1).choose m : ℕ) : ℤ) < ((q - 1).choose k : ℤ) := by
                exact_mod_cast hstrict
              push_cast [show 1 ≤ q by omega] at hcast
              exact hcast
            rw [mul_assoc]
            exact int_add_neg_one_pow_ne_zero (k + m)
              (mul_nonneg (by omega) (Nat.cast_nonneg _)) hint
        · have hk2m1 : k = 2 * m + 1 := by
            have hdm := hdiv_mod
            rw [hp2] at hdm hr1
            rw [hr1] at hdm
            exact hdm.symm
          by_cases hmQ2_eq : m = Q - 2
          · have hkq3_eq : k = q - 3 := by omega
            rw [hmQ2_eq]
            simp only [hkq3_eq, show Even (Fintype.card F) from hev,
              show q - 3 = Fintype.card F - 3 from rfl, true_and, or_true, iff_true]
            have hodd : Odd (q - 3 + (Q - 2)) := by
              rcases hQ_even with ⟨t, ht⟩
              exact ⟨3 * t - 3, by omega⟩
            rw [hodd.neg_one_pow]
            have hchQ : ((Q - 1).choose (Q - 2) : ℤ) = (Q : ℤ) - 1 := by
              rw [Nat.choose_symm_of_eq_add (by omega : Q - 1 = (Q - 2) + 1), Nat.choose_one_right]
              exact Nat.cast_sub (by omega)
            have hchq : ((q - 1).choose (q - 3) : ℤ) = ((q : ℤ) - 1) * ((Q : ℤ) - 1) := by
              rw [← Nat.choose_symm (by omega : q - 3 ≤ q - 1),
                show q - 1 - (q - 3) = 2 by omega, Nat.choose_two_right,
                show q - 1 = 2 * Q - 1 by omega,
                show (2 * Q - 1) * (2 * Q - 1 - 1) = 2 * ((2 * Q - 1) * (Q - 1)) by
                  have hsub : 2 * Q - 1 - 1 = 2 * (Q - 1) := by omega
                  rw [hsub]; ring,
                Nat.mul_div_cancel_left _ (by norm_num)]
              push_cast [show 1 ≤ Q by omega, show 1 ≤ 2 * Q by omega]
              have hq_cast : (q : ℤ) = 2 * (Q : ℤ) := by exact_mod_cast hq2Q
              rw [hq_cast]
            rw [hchQ, hchq]
            ring
          · have hk_ne2 : k ≠ 2 := by omega
            have hk_neq3 : k ≠ q - 3 := by omega
            simp only [hk_ne2, show k ≠ Fintype.card F - 3 from hk_neq3, false_and, or_false,
              and_false, iff_false]
            have hstrict : (q - 1) * (Q - 1).choose m < (q - 1).choose k := by
              by_cases hQ4_eq : Q = 4
              · have hm1_eq : m = 1 := by omega
                have hk3 : k = 3 := by omega
                have hq8 : q = 8 := by omega
                rw [hq8, hQ4_eq, hm1_eq, hk3]
                decide
              · have hQ6 : 6 ≤ Q := by rcases hQ_even with ⟨t, ht⟩; omega
                have hvand : (Q - 1).choose m * Q.choose (m + 1) ≤ (q - 1).choose k := by
                  have h := choose_mul_choose_le_add_choose (A := Q - 1) (B := Q)
                    (r := m) (s := m + 1)
                  rwa [show (Q - 1) + Q = q - 1 by omega, show m + (m + 1) = k by omega] at h
                have hQch : q - 1 < Q.choose (m + 1) := by
                  have h2 := choose_two_le_of_two_le (N := Q) (r := m + 1) (by omega) (by omega)
                  have hdiv : 2 * (Q * (Q - 1) / 2) = Q * (Q - 1) :=
                    Nat.mul_div_cancel' (Nat.even_mul_pred_self Q).two_dvd
                  have hQ1 : Q = (Q - 1) + 1 := by omega
                  have hq1 : q - 1 < 2 * Q := by omega
                  have hquadQ : 2 * (q - 1) < Q * (Q - 1) := by nlinarith
                  omega
                calc (q - 1) * (Q - 1).choose m
                    < Q.choose (m + 1) * (Q - 1).choose m :=
                      Nat.mul_lt_mul_of_pos_right hQch (Nat.choose_pos (by omega))
                  _ = (Q - 1).choose m * Q.choose (m + 1) := mul_comm _ _
                  _ ≤ (q - 1).choose k := hvand
            have hint : ((q : ℤ) - 1) * ((Q - 1).choose m : ℤ) < ((q - 1).choose k : ℤ) := by
              have hcast : (((q - 1) * (Q - 1).choose m : ℕ) : ℤ) < ((q - 1).choose k : ℤ) := by
                exact_mod_cast hstrict
              push_cast [show 1 ≤ q by omega] at hcast
              exact hcast
            rw [mul_assoc]
            exact int_add_neg_one_pow_ne_zero (k + m)
              (mul_nonneg (by omega) (Nat.cast_nonneg _)) hint
      · have hli_b : liWanWeight b = -1 := liWanWeight_of_ne_zero hb0
        rw [hli_b]
        simp only [hb0, and_false, or_false, iff_false]
        have hk_mul : 2 * m ≤ k := by rw [← hp2]; exact Nat.mul_div_le k p
        have hk_le_2m1 : k ≤ 2 * m + 1 := by
          have : k % p < 2 := hp2 ▸ hmod_lt
          have hdm2 : 2 * m + k % p = k := by rw [← hp2]; exact hdiv_mod
          omega
        have hlt : (Q - 1).choose m < (q - 1).choose k := by
          by_cases hmQ2_eq : m = Q - 2
          · rw [hmQ2_eq, Nat.choose_symm_of_eq_add (by omega : Q - 1 = (Q - 2) + 1),
              Nat.choose_one_right]
            exact lt_trans (by omega : Q - 1 < q - 1) hquad_q1
          · have hmQ3 : m ≤ Q - 3 := by omega
            have hQ_gt : 1 < Q.choose m := by
              have h1 := choose_lt_choose_of_lt (a := 1) (b := Q) (r := 1)
                (by omega) (by omega) (by omega)
              rw [Nat.choose_one_right, Nat.choose_one_right] at h1
              have h2 := choose_le_choose_of_le_sub (N := Q) (r := 1) (s := m) hm1 (by omega)
              rw [Nat.choose_one_right] at h2
              omega
            by_cases hm_half : 2 * m ≤ Q - 1
            · have hvand : (Q - 1).choose m * Q.choose m ≤ (q - 1).choose (2 * m) := by
                have h := choose_mul_choose_le_add_choose (A := Q - 1) (B := Q) (r := m) (s := m)
                rwa [show (Q - 1) + Q = q - 1 by omega, show m + m = 2 * m by omega] at h
              have hstep1 : (Q - 1).choose m < (q - 1).choose (2 * m) := by
                have hmul_lt : (Q - 1).choose m * 1 < (Q - 1).choose m * Q.choose m :=
                  Nat.mul_lt_mul_of_pos_left hQ_gt (Nat.choose_pos (by omega))
                rw [mul_one] at hmul_lt
                exact lt_of_lt_of_le hmul_lt hvand
              exact lt_of_lt_of_le hstep1
                (choose_le_choose_of_le_sub (N := q - 1) hk_mul (by omega))
            · set m' := Q - 1 - m
              set k' := q - 1 - k
              have hm'1 : 1 ≤ m' := by omega
              have hm'Q3 : m' ≤ Q - 3 := by omega
              have hQ'_gt : 1 < Q.choose m' := by
                have h1 := choose_lt_choose_of_lt (a := 1) (b := Q) (r := 1)
                  (by omega) (by omega) (by omega)
                rw [Nat.choose_one_right, Nat.choose_one_right] at h1
                have h2 := choose_le_choose_of_le_sub (N := Q) (r := 1) (s := m') hm'1 (by omega)
                rw [Nat.choose_one_right] at h2
                omega
              have hvand : (Q - 1).choose m' * Q.choose m' ≤ (q - 1).choose (2 * m') := by
                have h := choose_mul_choose_le_add_choose (A := Q - 1) (B := Q)
                  (r := m') (s := m')
                rwa [show (Q - 1) + Q = q - 1 by omega, show m' + m' = 2 * m' by omega] at h
              have hstep1 : (Q - 1).choose m' < (q - 1).choose (2 * m') := by
                have hmul_lt : (Q - 1).choose m' * 1 < (Q - 1).choose m' * Q.choose m' :=
                  Nat.mul_lt_mul_of_pos_left hQ'_gt (Nat.choose_pos (by omega))
                rw [mul_one] at hmul_lt
                exact lt_of_lt_of_le hmul_lt hvand
              rw [← Nat.choose_symm (by omega : m ≤ Q - 1),
                ← Nat.choose_symm (by omega : k ≤ q - 1)]
              exact lt_of_lt_of_le hstep1
                (choose_le_choose_of_le_sub (N := q - 1) (by omega) (by omega))
        have hint : ((Q - 1).choose m : ℤ) < ((q - 1).choose k : ℤ) := by exact_mod_cast hlt
        rw [show ((q - 1).choose k : ℤ) + (-1 : ℤ) ^ (k + m) * (-1) * ((Q - 1).choose m : ℤ) =
            ((q - 1).choose k : ℤ) + (-1 : ℤ) ^ (k + m + 1) * ((Q - 1).choose m : ℤ) by
          rw [pow_succ]]
        exact int_add_neg_one_pow_ne_zero (k + m + 1) (by positivity) hint
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hnot_ev : ¬ Even q := fun hev ↦ hp2 (even_card_iff_ringChar_eq_two.mp hev)
      simp only [show ¬ Even (Fintype.card F) from hnot_ev, false_and, iff_false]
      have hq_rel : 3 * Q ≤ q := by
        have : 3 * Q ≤ p * Q := Nat.mul_le_mul_right Q hp3
        omega
      have hk_mul : p * m ≤ k := by rw [← hdiv_mod]; omega
      have h3m_le : 3 * m ≤ k := (Nat.mul_le_mul_right m hp3).trans hk_mul
      have hstrict : (q - 1) * (Q - 1).choose m < (q - 1).choose k := by
        by_cases hmQ_eq : m = Q - 1
        · rw [hmQ_eq, Nat.choose_self, mul_one]
          exact hquad_q1
        · have hmQ2 : m ≤ Q - 2 := by omega
          have hQ3 : 3 ≤ Q := by omega
          have hvand : (Q - 1).choose m * (q - Q).choose (k - m) ≤ (q - 1).choose k := by
            have h := choose_mul_choose_le_add_choose (A := Q - 1) (B := q - Q)
              (r := m) (s := k - m)
            have hsumA : (Q - 1) + (q - Q) = q - 1 := by omega
            have hsumB : m + (k - m) = k := by omega
            rwa [hsumA, hsumB] at h
          have hB : q - 1 < (q - Q).choose (k - m) := by
            have hkm2 : 2 ≤ k - m := by omega
            have hkmB : k - m ≤ (q - Q) - 2 := by
              have hQm1 : 1 ≤ Q - m - 1 := by omega
              have h3Qm1 : 3 * (Q - m - 1) ≤ p * (Q - m - 1) :=
                Nat.mul_le_mul_right (Q - m - 1) hp3
              have hp_split : p * (Q - m - 1) + p + p * m = q := by
                have hsub : (Q - m - 1) + 1 + m = Q := by omega
                calc p * (Q - m - 1) + p + p * m
                    = p * ((Q - m - 1) + 1 + m) := by ring
                  _ = q := by rw [hsub, ← hQ]
              omega
            have h2 := choose_two_le_of_two_le (N := q - Q) (r := k - m) hkm2 hkmB
            have hdiv_eq : 2 * ((q - Q) * (q - Q - 1) / 2) = (q - Q) * (q - Q - 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self (q - Q)).two_dvd
            have hqQ : 6 ≤ q - Q := by omega
            have hquadB : 2 * (q - 1) < (q - Q) * (q - Q - 1) := by
              have h1 : 5 * (q - Q) ≤ (q - Q - 1) * (q - Q) :=
                Nat.mul_le_mul_right (q - Q) (by omega)
              rw [mul_comm (q - Q - 1) (q - Q)] at h1
              omega
            omega
          calc (q - 1) * (Q - 1).choose m
              < (q - Q).choose (k - m) * (Q - 1).choose m :=
                Nat.mul_lt_mul_of_pos_right hB (Nat.choose_pos (by omega))
            _ = (Q - 1).choose m * (q - Q).choose (k - m) := mul_comm _ _
            _ ≤ (q - 1).choose k := hvand
      have hint : ((q : ℤ) - 1) * ((Q - 1).choose m : ℤ) < ((q - 1).choose k : ℤ) := by
        have hcast : (((q - 1) * (Q - 1).choose m : ℕ) : ℤ) < ((q - 1).choose k : ℤ) := by
          exact_mod_cast hstrict
        push_cast [show 1 ≤ q by omega] at hcast
        exact hcast
      exact int_add_liWan_ne_zero (k + m) b (by positivity) hint

/-- **Lemma 2.5**: For `2 ≤ k ≤ q - 1`, `#N(k - 1, 0, 𝔽_q^*) = 0` if and
only if `p = 2` and `k ∈ {2, 3, q - 2, q - 1}`, or `p ≠ 2` and `k ∈ {2, q - 1}`. -/
theorem subsetSumCount_units_zero_eq_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ Fintype.card F - 1) :
    subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (k - 1) 0 = 0 ↔
      (ringChar F = 2 ∧ (k = 2 ∨ k = 3 ∨ k = Fintype.card F - 2 ∨ k = Fintype.card F - 1)) ∨
      (ringChar F ≠ 2 ∧ (k = 2 ∨ k = Fintype.card F - 1)) := by
  let D : Finset F := Finset.univ.filter (· ≠ (0 : F))
  let q := Fintype.card F
  let p := ringChar F
  have hkq' : k ≤ q - 1 := hkq
  have hq3 : 3 ≤ q := by omega
  have h_k2 : subsetSumCount D 1 0 = 0 := by
    rw [subsetSumCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
    rw [Finset.sum_singleton]
    exact (Finset.mem_filter.mp
      ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_singleton_self x))).2
  have h_kq1 : subsetSumCount D (q - 2) 0 = 0 := by
    have hp : p.Prime := CharP.char_is_prime F p
    have hp_dvd : p ∣ q := ringChar_dvd_card
    have hu := subsetSumCount_units_eq (by omega : q - 2 ≤ q - 1) (0 : F)
    change (q : ℤ) * (subsetSumCount D (q - 2) (0 : F) : ℤ) =
      ((q - 1).choose (q - 2) : ℤ) +
        (-1 : ℤ) ^ ((q - 2) + (q - 2) / p) * liWanWeight (0 : F) *
          ((q / p - 1).choose ((q - 2) / p) : ℤ) at hu
    rw [show liWanWeight (0 : F) = (q : ℤ) - 1 from liWanWeight_zero] at hu
    rcases hp_dvd with ⟨Q, hQ⟩
    have hQ_div : q / p = Q := by rw [hQ, Nat.mul_div_cancel_left _ hp.pos]
    have hQ1 : 1 ≤ Q := by
      rcases Q with _ | Q
      · simp at hQ; omega
      · exact Nat.succ_pos Q
    have hdiv_q2 : (q - 2) / p = Q - 1 := by
      have hp2 : 2 ≤ p := hp.two_le
      have heq : q - 2 = p * (Q - 1) + (p - 2) := by
        have hmul : p * (Q - 1) + p = p * Q := by
          cases Q with
          | zero => omega
          | succ Q' => simp only [Nat.add_sub_cancel]; ring
        omega
      rw [heq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega : p - 2 < p), add_zero]
    rw [hQ_div, hdiv_q2, Nat.choose_self, Nat.cast_one, mul_one,
      Nat.choose_symm_of_eq_add (by omega : q - 1 = (q - 2) + 1), Nat.choose_one_right] at hu
    have hodd : Odd ((q - 2) + (Q - 1)) := by
      by_cases hp2 : p = 2
      · have hq2Q : q = 2 * Q := by rw [hQ, hp2]
        have hQ2 : 2 ≤ Q := by omega
        rcases even_half_of_char_two hp2 hq2Q hQ2 with ⟨t, ht⟩
        exact ⟨3 * t - 2, by omega⟩
      · rcases hp.odd_of_ne_two hp2 with ⟨t, ht⟩
        have hp_ge2 : 2 ≤ p := hp.two_le
        have ht1 : 1 ≤ t := by omega
        have hq_eq : q = 2 * t * Q + Q := by rw [hQ, ht]; ring
        have hQ_mul : 2 ≤ (t + 1) * Q := by nlinarith
        have h2mul : 2 * ((t + 1) * Q) = q + Q := by
          calc 2 * ((t + 1) * Q) = 2 * t * Q + Q + Q := by ring
            _ = q + Q := by rw [hq_eq]
        exact ⟨(t + 1) * Q - 2, by omega⟩
    rw [hodd.neg_one_pow] at hu
    have hq_pos : (0 : ℤ) < q := by exact_mod_cast Fintype.card_pos
    have hzero : (q : ℤ) * (subsetSumCount D (q - 2) 0 : ℤ) = 0 := by
      rw [hu]; push_cast [show 1 ≤ q by omega]; ring
    exact_mod_cast (mul_eq_zero.mp hzero).resolve_left (by omega)
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    simp only [Nat.reduceSubDiff, true_or, and_true]
    exact ⟨fun _ ↦ em (p = 2), fun _ ↦ h_k2⟩
  · by_cases hk_eqq1 : k = q - 1
    · subst hk_eqq1
      rw [show q - 1 - 1 = q - 2 by omega]
      simp only [show q - 1 = Fintype.card F - 1 from rfl, or_true, and_true]
      exact ⟨fun _ ↦ em (p = 2), fun _ ↦ h_kq1⟩
    · have h24 := subsetSumCount_units_eq_zero_iff (F := F) (k := k - 1) (by omega) (by omega) 0
      rw [h24, even_card_iff_ringChar_eq_two]
      simp only [hk_eq2, false_or, and_true]
      constructor
      · rintro ⟨hp2, h1 | h2⟩
        · exact Or.inl ⟨hp2, Or.inl (by omega)⟩
        · exact Or.inl ⟨hp2, Or.inr (by omega)⟩
      · rintro (⟨hp2, h1 | h2⟩ | ⟨_, h⟩)
        · exact ⟨hp2, Or.inl (by omega)⟩
        · exact ⟨hp2, Or.inr (by omega)⟩
        · exact False.elim (hk_eqq1 h)

/-- **Lemma 2.5 (`\label{subsetsum0}`, `3 ≤ k ≤ q - 1` form)**: When `3 ≤ k ≤ q - 1`,
`#N(k - 1, 0, 𝔽_q^*) = 0` holds if and only if `k ∈ {3, q - 2, q - 1}` and `p = 2`, or
`k = q - 1` and `p ≠ 2`. -/
theorem subsetSumCount_units_zero_eq_zero_iff_of_three_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {k : ℕ} (hk3 : 3 ≤ k) (hkq : k ≤ Fintype.card F - 1) :
    subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (k - 1) 0 = 0 ↔
      (ringChar F = 2 ∧ (k = 3 ∨ k = Fintype.card F - 2 ∨ k = Fintype.card F - 1)) ∨
      (ringChar F ≠ 2 ∧ k = Fintype.card F - 1) := by
  rw [subsetSumCount_units_zero_eq_zero_iff (by omega) hkq]
  simp [show k ≠ 2 by omega]

/-- **Lemma 2.4 (`\label{subsetsumneq0}`, nonzero-target corollary)**: For `1 ≤ k ≤ q - 2` and
`b ≠ 0`, `#N(k, b, 𝔽_q^*) ≠ 0`. -/
theorem subsetSumCount_units_ne_zero_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ Fintype.card F - 2) {b : F} (hb : b ≠ 0) :
    subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) k b ≠ 0 := by
  let p := ringChar F
  let q := Fintype.card F
  have hkq' : k ≤ q - 2 := hkq
  have hp : p.Prime := CharP.char_is_prime F p
  have hp_dvd : p ∣ q := ringChar_dvd_card
  have hq3 : 3 ≤ q := by omega
  have hu := subsetSumCount_units_eq (by omega : k ≤ q - 1) b
  change (q : ℤ) * (subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) k b : ℤ) =
    ((q - 1).choose k : ℤ) +
      (-1 : ℤ) ^ (k + k / p) * liWanWeight b * ((q / p - 1).choose (k / p) : ℤ) at hu
  rw [liWanWeight_of_ne_zero hb] at hu
  rcases hp_dvd with ⟨Q, hQ⟩
  rw [show q / p = Q by rw [hQ, Nat.mul_div_cancel_left _ hp.pos]] at hu
  have hm_le : k / p ≤ Q - 1 := by
    have : p * (k / p) ≤ k := Nat.mul_div_le k p
    have : k / p < Q := Nat.lt_of_mul_lt_mul_left (by omega : p * (k / p) < p * Q)
    omega
  have hQq : Q ≤ q := by rw [hQ]; exact Nat.le_mul_of_pos_left Q hp.pos
  have h2Q : 2 * Q ≤ q := by rw [hQ]; exact Nat.mul_le_mul_right Q hp.two_le
  have hlt : (Q - 1).choose (k / p) < (q - 1).choose k := by
    have h3 : q - 1 ≤ (q - 1).choose k := by
      calc q - 1 = (q - 1).choose 1 := (Nat.choose_one_right (q - 1)).symm
        _ ≤ (q - 1).choose k := choose_le_choose_of_le_sub (N := q - 1) hk1 (by omega)
    by_cases hm0 : k / p = 0
    · rw [hm0, Nat.choose_zero_right]
      omega
    · have hm1 : 1 ≤ k / p := Nat.pos_of_ne_zero hm0
      have hQ2 : 2 ≤ Q := by omega
      by_cases hmk : k ≤ (q - 1) - (k / p)
      · exact lt_of_lt_of_le
          (choose_lt_choose_of_lt (a := Q - 1) (b := q - 1) (r := k / p) hm1
            (by omega : k / p ≤ q - 1) (by omega : Q - 1 < q - 1))
          (choose_le_choose_of_le_sub (N := q - 1) (r := k / p) (s := k)
            (Nat.div_le_self k p) hmk)
      · set r := (q - 1) - k with hr_def
        have hmk' : (q - 1) - (k / p) < k := Nat.lt_of_not_ge hmk
        have hr1 : 1 ≤ r := by omega
        have hrm : r < k / p := by omega
        have hk_lt_succ : k < p * (k / p) + p := by
          simpa [mul_add, mul_one] using Nat.lt_mul_div_succ k hp.pos
        have hp2 : 2 ≤ p := hp.two_le
        have hpr : r + 1 ≤ p * r := by
          have := Nat.mul_le_mul_right r hp2
          omega
        have hsym_le : (Q - 1) - (k / p) ≤ r := by
          have hmul_le : p * ((Q - 1) - (k / p)) < p * r := by
            have h1 : p * ((Q - 1) - (k / p)) + p + p * (k / p) = q := by
              have hsub : (Q - 1) - (k / p) + 1 + (k / p) = Q := by omega
              calc p * ((Q - 1) - (k / p)) + p + p * (k / p)
                  = p * (((Q - 1) - (k / p)) + 1 + (k / p)) := by ring
                _ = q := by rw [hsub, ← hQ]
            omega
          exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_le)
        have hr_sub : r ≤ (Q - 1) - ((Q - 1) - (k / p)) := by
          rw [Nat.sub_sub_self hm_le]
          omega
        calc (Q - 1).choose (k / p)
            = (Q - 1).choose ((Q - 1) - (k / p)) := (Nat.choose_symm hm_le).symm
          _ ≤ (Q - 1).choose r := choose_le_choose_of_le_sub (N := Q - 1) hsym_le hr_sub
          _ < (q - 1).choose r :=
              choose_lt_choose_of_lt (a := Q - 1) (b := q - 1) (r := r) hr1
                (by omega : r ≤ q - 1) (by omega : Q - 1 < q - 1)
          _ = (q - 1).choose k := Nat.choose_symm (by omega : k ≤ q - 1)
  intro hzero
  rw [hzero, Nat.cast_zero, mul_zero] at hu
  have hint : (((Q - 1).choose (k / p) : ℕ) : ℤ) < ((q - 1).choose k : ℤ) := by exact_mod_cast hlt
  rw [show ((q - 1).choose k : ℤ) + (-1 : ℤ) ^ (k + k / p) * (-1) * ((Q - 1).choose (k / p) : ℤ) =
      ((q - 1).choose k : ℤ) + (-1 : ℤ) ^ (k + k / p + 1) * ((Q - 1).choose (k / p) : ℤ) by
    rw [pow_succ]] at hu
  exact int_add_neg_one_pow_ne_zero (k + k / p + 1) (by positivity) hint hu.symm

/-- **Counterexample to unguarded `k = q - 2` in Lemma 2.4**:
Over `𝔽_5 = ZMod 5` (`q = 5`, odd), `k = 3 = q - 2`, and `b = 0`, all four nonzero elements of
`𝔽_5^*` sum to `0`, so every `3`-subset of `𝔽_5^*` has nonzero sum and `#N(3, 0, 𝔽_5^*) = 0`
even though `q = 5` is not even. -/
theorem errata_lemma2_4_counterexample :
    subsetSumCount (Finset.univ.filter (· ≠ (0 : ZMod 5))) 3 (0 : ZMod 5) = 0 ∧
      ¬ Even (Fintype.card (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, by rw [ZMod.card]; decide⟩
  have hu := subsetSumCount_units_eq (F := ZMod 5) (k := 3)
    (by rw [ZMod.card]; decide) (0 : ZMod 5)
  rw [ZMod.card, ZMod.ringChar_zmod_n 5, liWanWeight_zero, ZMod.card] at hu
  have h1 : ((5 - 1).choose 3 : ℤ) = 4 := by decide
  have h2 : ((5 / 5 - 1).choose (3 / 5) : ℤ) = 1 := by decide
  have h3 : (-1 : ℤ) ^ (3 + 3 / 5) = -1 := by decide
  rw [h1, h2, h3] at hu
  omega

/-- **Counterexample to unguarded `k = 2` in Lemma 2.5**:
Over `𝔽_8 = GaloisField 2 3` (`q = 8`, `p = 2`) at `k = 2`,
`#N(k - 1, 0, 𝔽_8^*) = #N(1, 0, 𝔽_8^*) = 0` because no single unit equals `0`,
even though `k = 2 ∉ {3, q - 2, q - 1} = {3, 6, 7}`. -/
theorem errata_lemma2_5_counterexample :
    let F := GaloisField 2 3
    let _ : Fintype F := Fintype.ofFinite (GaloisField 2 3)
    let _ : DecidableEq F := Classical.decEq (GaloisField 2 3)
    subsetSumCount (Finset.univ.filter (· ≠ (0 : F))) (2 - 1) (0 : F) = 0 ∧
      ringChar F = 2 ∧
      ¬ (2 = 3 ∨ 2 = Fintype.card F - 2 ∨ 2 = Fintype.card F - 1) := by
  intro F _ _
  have hcard : Fintype.card F = 8 :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 3 (by norm_num))
  have hchar : ringChar F = 2 := ringChar.eq (GaloisField 2 3) 2
  refine ⟨?_, hchar, by omega⟩
  rw [show 2 - 1 = 1 by norm_num, subsetSumCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro S hS
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_singleton]
  exact (Finset.mem_filter.mp
    ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_singleton_self x))).2

end Papers.arxiv_2506_19346
