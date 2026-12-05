/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Pontus Giselsson, "The
   Symmetry Coefficient of Positively Homogeneous Functions", arXiv:2504.18296,
   https://arxiv.org/abs/2504.18296. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18296.Defs

import Mathlib.Tactic.LinearCombination

/-!
# Appendix Polynomial Factorizations and Closed-Form Evaluations (Section 6)

Formalization of Appendix A (`sections/6_Appendix.tex`) and Table 1
(`sections/1_Introduction.tex`) from Max Nilsson and Pontus Giselsson, *The Symmetry Coefficient
of Positively Homogeneous Functions* (`arXiv:2504.18296`):

- Triangular and tetrahedral number identities (`triangularNum_succ`, `tetrahedralNum_succ`,
  `tetrahedralNum_eq_of_pos`, `tetrahedralNum_fourth_diff`);
- Proposition A.1 (`appendix_prop_one`) factoring `gpNat p u` by `(u + 1)^4`;
- Proposition A.2 (`appendix_prop_two`) and `gpNat_factorization` factoring the remaining
  polynomial into `h1Poly p u * h2Poly p u`;
- Palindromic degree reduction for `p = 8` (`h2Poly_eight_palindromic`) and closed-form root and
  `(fp p (-u₀))⁻¹` evaluations for `p ∈ {3, 4, 6, 8, 10}`.
-/

public section

namespace Papers.arxiv_2504_18296

/-! ### Triangular and Tetrahedral Identities (Section 6) -/

private lemma triangularNum_twice {n : ℤ} (hn : 0 ≤ n) :
    2 * triangularNum n = n * (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hpos
  · simp
  · rw [triangularNum_of_pos hpos]
    have hdvd : (2 : ℤ) ∣ n * (n + 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    exact Int.mul_ediv_cancel' hdvd

/-- Recurrence `T_n = T_{n-1} + n` for triangular numbers (`n ≥ 1`), matching Equation (A.1) in
Section 6. -/
theorem triangularNum_succ {n : ℤ} (hn : 1 ≤ n) :
    triangularNum n = triangularNum (n - 1) + n := by
  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [triangularNum_twice (by omega)]
  conv_rhs => rw [mul_add, triangularNum_twice (by omega)]
  ring

/-- Recurrence `Te_n = Te_{n-1} + T_n` for tetrahedral numbers (`n ≥ 1`), matching Equation (A.2)
in Section 6. -/
theorem tetrahedralNum_succ {n : ℤ} (hn : 1 ≤ n) :
    tetrahedralNum n = tetrahedralNum (n - 1) + triangularNum n := by
  rw [tetrahedralNum_def, ite_eq_right_iff.mpr (by omega)]
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [tetrahedralNum_of_nonpos (by omega), zero_add]
    have hIcc : Finset.Icc (1 : ℤ) 1 = {1} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_singleton]
      omega
    rw [hIcc, Finset.sum_singleton]
  · rw [tetrahedralNum_def, ite_eq_right_iff.mpr (by omega)]
    have hIcc : Finset.Icc (1 : ℤ) n = insert n (Finset.Icc (1 : ℤ) (n - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n ∉ Finset.Icc (1 : ℤ) (n - 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, add_comm]

private lemma tetrahedralNum_eq_of_natCast (m : ℕ) :
    6 * tetrahedralNum (m : ℤ) = (m : ℤ) * ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsucc : tetrahedralNum ((k + 1 : ℕ) : ℤ) =
        tetrahedralNum (k : ℤ) + triangularNum ((k + 1 : ℕ) : ℤ) := by
      simpa [Nat.cast_add] using tetrahedralNum_succ (n := (k : ℤ) + 1) (by omega)
    have htri : 2 * triangularNum ((k + 1 : ℕ) : ℤ) =
        ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) :=
      triangularNum_twice (by omega)
    calc
      6 * tetrahedralNum ((k + 1 : ℕ) : ℤ)
          = 6 * tetrahedralNum (k : ℤ) + 3 * (2 * triangularNum ((k + 1 : ℕ) : ℤ)) := by
            rw [hsucc]; ring
      _ = (k : ℤ) * ((k : ℤ) + 1) * ((k : ℤ) + 2) +
            3 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1)) := by
          rw [ih, htri]
      _ = ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) + 1) * (((k + 1 : ℕ) : ℤ) + 2) := by
          push_cast; ring

private lemma tetrahedralNum_eq_of_ge_neg_two {n : ℤ} (hn : -2 ≤ n) :
    6 * tetrahedralNum n = n * (n + 1) * (n + 2) := by
  rcases le_or_gt n 0 with hle | hgt
  · rw [tetrahedralNum_of_nonpos hle]
    have hcases : n = 0 ∨ n = -1 ∨ n = -2 := by omega
    rcases hcases with rfl | rfl | rfl <;> ring
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    exact tetrahedralNum_eq_of_natCast m

/-- Closed form `6 * Te_n = n * (n + 1) * (n + 2)` for tetrahedral numbers (`n ≥ 0`). -/
theorem tetrahedralNum_eq_of_pos {n : ℤ} (hn : 0 ≤ n) :
    6 * tetrahedralNum n = n * (n + 1) * (n + 2) :=
  tetrahedralNum_eq_of_ge_neg_two (by omega)

/-- Fourth-difference annihilation `Te_n - 4 Te_{n-1} + 6 Te_{n-2} - 4 Te_{n-3} + Te_{n-4} = 0`
for all `n ≠ 1` (Section 6, proof of Proposition A.1). -/
theorem tetrahedralNum_fourth_diff {n : ℤ} (hn : n ≠ 1) :
    tetrahedralNum n - 4 * tetrahedralNum (n - 1) + 6 * tetrahedralNum (n - 2) -
      4 * tetrahedralNum (n - 3) + tetrahedralNum (n - 4) = 0 := by
  rcases le_or_gt n 0 with hle | hgt
  · simp [tetrahedralNum_of_nonpos, show n - 1 ≤ 0 by omega, show n - 2 ≤ 0 by omega,
      show n - 3 ≤ 0 by omega, show n - 4 ≤ 0 by omega, hle]
  · have hn2 : 2 ≤ n := by omega
    apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
    have h0 := tetrahedralNum_eq_of_ge_neg_two (by omega : -2 ≤ n)
    have h1 := tetrahedralNum_eq_of_ge_neg_two (by omega : -2 ≤ n - 1)
    have h2 := tetrahedralNum_eq_of_ge_neg_two (by omega : -2 ≤ n - 2)
    have h3 := tetrahedralNum_eq_of_ge_neg_two (by omega : -2 ≤ n - 3)
    have h4 := tetrahedralNum_eq_of_ge_neg_two (by omega : -2 ≤ n - 4)
    linear_combination h0 - 4 * h1 + 6 * h2 - 4 * h3 + h4

/-! ### Proposition A.1 and Proposition A.2 (Section 6) -/

private def symTetCoeff (M : ℕ) (k : ℤ) : ℤ :=
  tetrahedralNum (min k ((M : ℤ) - k) + 1)

private lemma symTetCoeff_of_neg {M : ℕ} {k : ℤ} (hk : k < 0) :
    symTetCoeff M k = 0 :=
  tetrahedralNum_of_nonpos (by omega)

private lemma symTetCoeff_of_gt {M : ℕ} {k : ℤ} (hk : (M : ℤ) < k) :
    symTetCoeff M k = 0 :=
  tetrahedralNum_of_nonpos (by omega)

private lemma symTetCoeff_symm (M : ℕ) (k : ℤ) :
    symTetCoeff M ((M : ℤ) - k) = symTetCoeff M k := by
  simp only [symTetCoeff]
  have hmin : min ((M : ℤ) - k) ((M : ℤ) - ((M : ℤ) - k)) = min k ((M : ℤ) - k) := by
    rw [sub_sub_cancel, min_comm]
  rw [hmin]

private lemma shift_symTet_sum (M j : ℕ) (hj : j ≤ 4) (u : ℝ) :
    u ^ j * ∑ k ∈ Finset.range (M + 1),
        (symTetCoeff M k : ℝ) * (-1 : ℝ) ^ k * u ^ k =
      ∑ i ∈ Finset.range (M + 5),
        (symTetCoeff M ((i : ℤ) - j) : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ j * u ^ i := by
  have hlen : M + 5 = j + (M + 1) + (4 - j) := by omega
  conv_rhs => rw [hlen, Finset.sum_range_add, Finset.sum_range_add]
  have hlo : ∑ i ∈ Finset.range j,
      (symTetCoeff M ((i : ℤ) - j) : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ j * u ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hij : (i : ℤ) - j < 0 := by have := Finset.mem_range.mp hi; omega
    rw [symTetCoeff_of_neg hij]; simp
  have hhi : ∑ i ∈ Finset.range (4 - j),
      (symTetCoeff M (((j + (M + 1) + i : ℕ) : ℤ) - j) : ℝ) *
        (-1 : ℝ) ^ (j + (M + 1) + i) * (-1 : ℝ) ^ j * u ^ (j + (M + 1) + i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hgt : (M : ℤ) < ((j + (M + 1) + i : ℕ) : ℤ) - j := by omega
    rw [symTetCoeff_of_gt hgt]; simp
  rw [hlo, hhi, zero_add, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hidx : ((j + k : ℕ) : ℤ) - j = (k : ℤ) := by omega
  have hpow : (-1 : ℝ) ^ (j + k) * (-1 : ℝ) ^ j = (-1 : ℝ) ^ k := by
    rw [pow_add]
    calc
      (-1 : ℝ) ^ j * (-1 : ℝ) ^ k * (-1 : ℝ) ^ j
          = (-1 : ℝ) ^ k * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by ring
      _ = (-1 : ℝ) ^ k * ((-1 : ℝ) * (-1 : ℝ)) ^ j := by rw [← mul_pow]
      _ = (-1 : ℝ) ^ k := by norm_num
  rw [hidx]
  calc
    u ^ j * ((symTetCoeff M k : ℝ) * (-1 : ℝ) ^ k * u ^ k)
        = (symTetCoeff M k : ℝ) * (-1 : ℝ) ^ k * u ^ (j + k) := by rw [pow_add]; ring
    _ = (symTetCoeff M k : ℝ) * ((-1 : ℝ) ^ (j + k) * (-1 : ℝ) ^ j) * u ^ (j + k) := by
        rw [hpow]
    _ = (symTetCoeff M k : ℝ) * (-1 : ℝ) ^ (j + k) * (-1 : ℝ) ^ j * u ^ (j + k) := by ring

private def fourthDiffSymTet (M : ℕ) (i : ℤ) : ℤ :=
  symTetCoeff M i - 4 * symTetCoeff M (i - 1) + 6 * symTetCoeff M (i - 2) -
    4 * symTetCoeff M (i - 3) + symTetCoeff M (i - 4)

private lemma fourthDiffSymTet_symm (M : ℕ) (i : ℤ) :
    fourthDiffSymTet M ((M : ℤ) + 4 - i) = fourthDiffSymTet M i := by
  simp only [fourthDiffSymTet]
  have h0 : ((M : ℤ) + 4 - i) = (M : ℤ) - (i - 4) := by ring
  have h1 : ((M : ℤ) + 4 - i) - 1 = (M : ℤ) - (i - 3) := by ring
  have h2 : ((M : ℤ) + 4 - i) - 2 = (M : ℤ) - (i - 2) := by ring
  have h3 : ((M : ℤ) + 4 - i) - 3 = (M : ℤ) - (i - 1) := by ring
  have h4 : ((M : ℤ) + 4 - i) - 4 = (M : ℤ) - i := by ring
  rw [h4, h3, h2, h1, h0]
  rw [symTetCoeff_symm, symTetCoeff_symm, symTetCoeff_symm, symTetCoeff_symm, symTetCoeff_symm]
  ring

private lemma fourthDiffSymTet_zero (p : ℕ) :
    fourthDiffSymTet (2 * (p - 3)) 0 = 1 := by
  simp only [fourthDiffSymTet, symTetCoeff]
  have hm0 : min (0 : ℤ) (((2 * (p - 3) : ℕ) : ℤ) - 0) + 1 = 1 := by omega
  have h1 : tetrahedralNum 1 = 1 := by
    rw [tetrahedralNum_def, ite_eq_right_iff.mpr (by omega)]
    have hIcc : Finset.Icc (1 : ℤ) 1 = {1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_singleton, triangularNum_of_pos (by omega)]
    decide
  have hn1 : min (0 - 1 : ℤ) (((2 * (p - 3) : ℕ) : ℤ) - (0 - 1)) + 1 ≤ 0 := by omega
  have hn2 : min (0 - 2 : ℤ) (((2 * (p - 3) : ℕ) : ℤ) - (0 - 2)) + 1 ≤ 0 := by omega
  have hn3 : min (0 - 3 : ℤ) (((2 * (p - 3) : ℕ) : ℤ) - (0 - 3)) + 1 ≤ 0 := by omega
  have hn4 : min (0 - 4 : ℤ) (((2 * (p - 3) : ℕ) : ℤ) - (0 - 4)) + 1 ≤ 0 := by omega
  rw [hm0, h1, tetrahedralNum_of_nonpos hn1, tetrahedralNum_of_nonpos hn2,
    tetrahedralNum_of_nonpos hn3, tetrahedralNum_of_nonpos hn4]
  ring

private lemma fourthDiffSymTet_mid_zero {p : ℕ} {i : ℤ} (hi1 : 1 ≤ i) (hip : i ≤ (p : ℤ) - 3) :
    fourthDiffSymTet (2 * (p - 3)) i = 0 := by
  have hle : ∀ j : ℤ, 0 ≤ j →
      symTetCoeff (2 * (p - 3)) (i - j) = tetrahedralNum (i + 1 - j) := by
    intro j hj
    simp only [symTetCoeff]
    have hm : min (i - j) (((2 * (p - 3) : ℕ) : ℤ) - (i - j)) = i - j := by omega
    rw [hm]; ring_nf
  have h0 : symTetCoeff (2 * (p - 3)) i = tetrahedralNum (i + 1) := by
    simpa using hle 0 (by omega)
  rw [fourthDiffSymTet, h0, hle 1 (by omega), hle 2 (by omega), hle 3 (by omega),
    hle 4 (by omega)]
  have hfd := tetrahedralNum_fourth_diff (n := i + 1) (by omega)
  simpa [show i + 1 - 1 = i by ring, show i + 1 - 2 = i - 1 by ring,
    show i + 1 - 3 = i - 2 by ring, show i + 1 - 4 = i - 3 by ring] using hfd

private lemma fourthDiffSymTet_pm2 {p : ℕ} (hp : 4 ≤ p) :
    fourthDiffSymTet (2 * (p - 3)) ((p : ℤ) - 2) = -((p : ℤ) - 1) ^ 2 := by
  simp only [fourthDiffSymTet, symTetCoeff]
  have hm0 : min ((p : ℤ) - 2) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 2)) + 1 = (p : ℤ) - 3 := by
    omega
  have hm1 : min ((p : ℤ) - 2 - 1) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 2 - 1)) + 1 =
      (p : ℤ) - 2 := by omega
  have hm2 : min ((p : ℤ) - 2 - 2) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 2 - 2)) + 1 =
      (p : ℤ) - 3 := by omega
  have hm3 : min ((p : ℤ) - 2 - 3) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 2 - 3)) + 1 =
      (p : ℤ) - 4 := by omega
  have hm4 : min ((p : ℤ) - 2 - 4) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 2 - 4)) + 1 =
      (p : ℤ) - 5 := by omega
  rw [hm0, hm1, hm2, hm3, hm4]
  have hfd := tetrahedralNum_fourth_diff (n := (p : ℤ) - 1) (by omega)
  have h1 : (p : ℤ) - 1 - 1 = (p : ℤ) - 2 := by ring
  have h2 : (p : ℤ) - 1 - 2 = (p : ℤ) - 3 := by ring
  have h3 : (p : ℤ) - 1 - 3 = (p : ℤ) - 4 := by ring
  have h4 : (p : ℤ) - 1 - 4 = (p : ℤ) - 5 := by ring
  rw [h1, h2, h3, h4] at hfd
  have hdiff : tetrahedralNum ((p : ℤ) - 3) - 4 * tetrahedralNum ((p : ℤ) - 2) +
      6 * tetrahedralNum ((p : ℤ) - 3) - 4 * tetrahedralNum ((p : ℤ) - 4) +
      tetrahedralNum ((p : ℤ) - 5) =
      tetrahedralNum ((p : ℤ) - 3) - tetrahedralNum ((p : ℤ) - 1) := by
    linear_combination hfd
  rw [hdiff]
  apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
  have ha := tetrahedralNum_eq_of_pos (by omega : 0 ≤ (p : ℤ) - 3)
  have hb := tetrahedralNum_eq_of_pos (by omega : 0 ≤ (p : ℤ) - 1)
  linear_combination ha - hb

private lemma fourthDiffSymTet_pm1 {p : ℕ} (hp : 4 ≤ p) :
    fourthDiffSymTet (2 * (p - 3)) ((p : ℤ) - 1) = 2 * (p : ℤ) * ((p : ℤ) - 2) := by
  simp only [fourthDiffSymTet, symTetCoeff]
  have hm0 : min ((p : ℤ) - 1) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 1)) + 1 = (p : ℤ) - 4 := by
    omega
  have hm1 : min ((p : ℤ) - 1 - 1) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 1 - 1)) + 1 =
      (p : ℤ) - 3 := by omega
  have hm2 : min ((p : ℤ) - 1 - 2) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 1 - 2)) + 1 =
      (p : ℤ) - 2 := by omega
  have hm3 : min ((p : ℤ) - 1 - 3) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 1 - 3)) + 1 =
      (p : ℤ) - 3 := by omega
  have hm4 : min ((p : ℤ) - 1 - 4) (((2 * (p - 3) : ℕ) : ℤ) - ((p : ℤ) - 1 - 4)) + 1 =
      (p : ℤ) - 4 := by omega
  rw [hm0, hm1, hm2, hm3, hm4]
  apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
  have ha := tetrahedralNum_eq_of_pos (by omega : 0 ≤ (p : ℤ) - 4)
  have hb := tetrahedralNum_eq_of_pos (by omega : 0 ≤ (p : ℤ) - 3)
  have hc := tetrahedralNum_eq_of_pos (by omega : 0 ≤ (p : ℤ) - 2)
  linear_combination 2 * ha - 8 * hb + 6 * hc

/-- Proposition A.1 (`prop:appendix 1`, `sections/6_Appendix.tex:16-33`): for even `p ≥ 4`,
`gpNat p u` factors as `(u + 1)^4` times the palindromic tetrahedral-coefficient polynomial of
degree `2 * (p - 3)`. -/
theorem appendix_prop_one {p : ℕ} (hp : 4 ≤ p) (heven : Even p) (u : ℝ) :
    gpNat p u = (u + 1) ^ 4 * ∑ k ∈ Finset.range (2 * (p - 3) + 1),
      (tetrahedralNum (min (k : ℤ) ((2 * (p - 3) : ℤ) - k) + 1) : ℝ) *
        (-1 : ℝ) ^ k * u ^ k := by
  set M : ℕ := 2 * (p - 3)
  set S : ℝ := ∑ k ∈ Finset.range (M + 1),
      (symTetCoeff M k : ℝ) * (-1 : ℝ) ^ k * u ^ k
  have hS_eq :
      (∑ k ∈ Finset.range (2 * (p - 3) + 1),
        (tetrahedralNum (min (k : ℤ) ((2 * (p - 3) : ℤ) - k) + 1) : ℝ) *
          (-1 : ℝ) ^ k * u ^ k) = S := by
    simp only [S, symTetCoeff, M]
    apply Finset.sum_congr rfl
    intro k _
    have hz : ((2 * (p - 3) : ℕ) : ℤ) = (2 * (p - 3) : ℤ) := by omega
    rw [hz]
  rw [hS_eq]
  have hpow4 : (u + 1) ^ 4 * S =
      u ^ 0 * S + 4 * (u ^ 1 * S) + 6 * (u ^ 2 * S) + 4 * (u ^ 3 * S) + u ^ 4 * S := by
    ring
  rw [hpow4, shift_symTet_sum M 0 (by omega) u, shift_symTet_sum M 1 (by omega) u,
    shift_symTet_sum M 2 (by omega) u, shift_symTet_sum M 3 (by omega) u,
    shift_symTet_sum M 4 (by omega) u]
  have hcomb :
      (∑ i ∈ Finset.range (M + 5),
          (symTetCoeff M ((i : ℤ) - (0 : ℕ)) : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ 0 * u ^ i) +
        4 * (∑ i ∈ Finset.range (M + 5),
          (symTetCoeff M ((i : ℤ) - (1 : ℕ)) : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ 1 * u ^ i) +
        6 * (∑ i ∈ Finset.range (M + 5),
          (symTetCoeff M ((i : ℤ) - (2 : ℕ)) : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ 2 * u ^ i) +
        4 * (∑ i ∈ Finset.range (M + 5),
          (symTetCoeff M ((i : ℤ) - (3 : ℕ)) : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ 3 * u ^ i) +
        (∑ i ∈ Finset.range (M + 5),
          (symTetCoeff M ((i : ℤ) - (4 : ℕ)) : ℝ) * (-1 : ℝ) ^ i * (-1 : ℝ) ^ 4 * u ^ i) =
      ∑ i ∈ Finset.range (M + 5),
        (-1 : ℝ) ^ i * (fourthDiffSymTet M i : ℝ) * u ^ i := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [fourthDiffSymTet]
    push_cast
    norm_num
    ring
  rw [hcomb]
  have hlen : M + 5 = 1 + (p - 3) + 1 + 1 + 1 + (p - 3) + 1 := by simp only [M]; omega
  rw [hlen]
  simp only [Finset.sum_range_add, Finset.sum_range_one, add_zero]
  have hzero1 :
      ∑ x ∈ Finset.range (p - 3),
        (-1 : ℝ) ^ (1 + x) * (fourthDiffSymTet M ((1 + x : ℕ) : ℤ) : ℝ) * u ^ (1 + x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx' := Finset.mem_range.mp hx
    rw [show M = 2 * (p - 3) from rfl, fourthDiffSymTet_mid_zero (by omega) (by omega)]
    simp
  have hzero2 :
      ∑ x ∈ Finset.range (p - 3),
        (-1 : ℝ) ^ (1 + (p - 3) + 1 + 1 + 1 + x) *
          (fourthDiffSymTet M ((1 + (p - 3) + 1 + 1 + 1 + x : ℕ) : ℤ) : ℝ) *
          u ^ (1 + (p - 3) + 1 + 1 + 1 + x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx' := Finset.mem_range.mp hx
    have hidx : ((1 + (p - 3) + 1 + 1 + 1 + x : ℕ) : ℤ) =
        (M : ℤ) + 4 - ((p - 3 - x : ℕ) : ℤ) := by simp only [M]; omega
    rw [hidx, fourthDiffSymTet_symm, show M = 2 * (p - 3) from rfl,
      fourthDiffSymTet_mid_zero (by omega) (by omega)]
    simp
  rw [hzero1, hzero2]
  have hidx_0 : ((0 : ℕ) : ℤ) = 0 := rfl
  have hidx_pm2 : ((1 + (p - 3) : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
  have hidx_pm1 : ((1 + (p - 3) + 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hidx_p : ((1 + (p - 3) + 1 + 1 : ℕ) : ℤ) = (M : ℤ) + 4 - ((p : ℤ) - 2) := by
    simp only [M]; omega
  have hidx_top : ((1 + (p - 3) + 1 + 1 + 1 + (p - 3) : ℕ) : ℤ) = (M : ℤ) + 4 - 0 := by
    simp only [M]; omega
  rw [hidx_0, hidx_pm2, hidx_pm1, hidx_p, hidx_top]
  rw [fourthDiffSymTet_symm M ((p : ℤ) - 2), fourthDiffSymTet_symm M 0]
  rw [show M = 2 * (p - 3) from rfl,
    fourthDiffSymTet_zero p, fourthDiffSymTet_pm2 hp, fourthDiffSymTet_pm1 hp]
  have heven_pm2 : (-1 : ℝ) ^ (1 + (p - 3)) = 1 := by
    have : Even (1 + (p - 3)) := by obtain ⟨t, rfl⟩ := heven; exact ⟨t - 1, by omega⟩
    exact this.neg_one_pow
  have hodd_pm1 : (-1 : ℝ) ^ (1 + (p - 3) + 1) = -1 := by
    have : Odd (1 + (p - 3) + 1) := by obtain ⟨t, rfl⟩ := heven; exact ⟨t - 1, by omega⟩
    exact this.neg_one_pow
  have heven_p : (-1 : ℝ) ^ (1 + (p - 3) + 1 + 1) = 1 := by
    rw [show 1 + (p - 3) + 1 + 1 = p by omega]; exact heven.neg_one_pow
  have heven_top : (-1 : ℝ) ^ (1 + (p - 3) + 1 + 1 + 1 + (p - 3)) = 1 := by
    have : Even (1 + (p - 3) + 1 + 1 + 1 + (p - 3)) := ⟨p - 1, by omega⟩
    exact this.neg_one_pow
  rw [heven_pm2, hodd_pm1, heven_p, heven_top]
  have hp_pm2 : 1 + (p - 3) = p - 2 := by omega
  have hp_pm1 : 1 + (p - 3) + 1 = p - 1 := by omega
  have hp_p : 1 + (p - 3) + 1 + 1 = p := by omega
  have hp_top : 1 + (p - 3) + 1 + 1 + 1 + (p - 3) = 2 * (p - 1) := by omega
  rw [hp_top, hp_p, hp_pm1, hp_pm2, gpNat_apply]
  push_cast
  ring

private lemma sum_range_mul_sum_range (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f g : ℕ → ℝ) (u : ℝ) :
    (∑ j ∈ Finset.range a, f j * u ^ j) * (∑ i ∈ Finset.range b, g i * u ^ i) =
      ∑ k ∈ Finset.range (a + b - 1),
        (∑ j ∈ Finset.range a, if j ≤ k ∧ k - j < b then f j * g (k - j) else 0) * u ^ k := by
  rw [Finset.sum_mul]
  have hL : (∑ j ∈ Finset.range a, (f j * u ^ j) * ∑ i ∈ Finset.range b, g i * u ^ i) =
      ∑ j ∈ Finset.range a, ∑ i ∈ Finset.range b, f j * g i * u ^ (j + i) := by
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [pow_add]; ring
  have hR : (∑ k ∈ Finset.range (a + b - 1),
        (∑ j ∈ Finset.range a, if j ≤ k ∧ k - j < b then f j * g (k - j) else 0) * u ^ k) =
      ∑ j ∈ Finset.range a, ∑ k ∈ Finset.range (a + b - 1),
        if j ≤ k ∧ k - j < b then f j * g (k - j) * u ^ k else 0 := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> ring
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hlen : a + b - 1 = j + b + (a - 1 - j) := by omega
  conv_rhs => rw [hlen, Finset.sum_range_add, Finset.sum_range_add]
  have hlo : ∑ k ∈ Finset.range j,
      (if j ≤ k ∧ k - j < b then f j * g (k - j) * u ^ k else 0) = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [ite_eq_right_iff.mpr (by omega)]
  have hhi : ∑ l ∈ Finset.range (a - 1 - j),
      (if j ≤ j + b + l ∧ (j + b + l) - j < b then
        f j * g ((j + b + l) - j) * u ^ (j + b + l) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro l _; rw [ite_eq_right_iff.mpr (by omega)]
  rw [hlo, hhi, zero_add, add_zero]
  symm
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [ite_eq_left_iff.mpr (by omega), show j + i - j = i by omega]

private lemma sum_triangularNum_succ (k : ℕ) :
    ∑ j ∈ Finset.range k, triangularNum ((j : ℤ) + 1) = tetrahedralNum (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hsucc := tetrahedralNum_succ (n := (k : ℤ) + 1) (by omega)
    rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega, hsucc, add_sub_cancel_right]

private lemma sum_triangularNum_rev (m d : ℕ) (hd : d ≤ m) :
    ∑ j ∈ Finset.range d, triangularNum ((m : ℤ) - 1 - (j : ℤ)) =
      tetrahedralNum ((m : ℤ) - 1) - tetrahedralNum ((m : ℤ) - 1 - (d : ℤ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    rw [show (m : ℤ) - 1 - ((d + 1 : ℕ) : ℤ) = ((m : ℤ) - 1 - (d : ℤ)) - 1 by omega]
    rcases eq_or_lt_of_le (show d + 1 ≤ m from hd) with heq | hlt
    · have h0 : (m : ℤ) - 1 - (d : ℤ) = 0 := by omega
      have hneg1 : (0 : ℤ) - 1 = -1 := by ring
      rw [h0, hneg1, triangularNum_of_nonpos (le_refl 0),
        tetrahedralNum_of_nonpos (n := 0) (le_refl 0),
        tetrahedralNum_of_nonpos (n := -1) (by decide)]
      ring
    · have hge : 1 ≤ (m : ℤ) - 1 - (d : ℤ) := by omega
      have hsucc := tetrahedralNum_succ hge
      linarith

/-- Proposition A.2 (`prop:appendix 2`, `sections/6_Appendix.tex:37-79`): for even `p ≥ 4`,
`h1Poly p u * h2Poly p u` equals the palindromic tetrahedral-coefficient polynomial of degree
`2 * (p - 3)`. -/
theorem appendix_prop_two {p : ℕ} (hp : 4 ≤ p) (heven : Even p) (u : ℝ) :
    h1Poly p u * h2Poly p u = ∑ k ∈ Finset.range (2 * (p - 3) + 1),
      (tetrahedralNum (min (k : ℤ) ((2 * (p - 3) : ℤ) - k) + 1) : ℝ) *
        (-1 : ℝ) ^ k * u ^ k := by
  obtain ⟨t, rfl⟩ := heven
  set m : ℕ := t - 1
  have hp_eq : t + t = 2 * m + 2 := by omega
  have hp3 : t + t - 3 = 2 * m - 1 := by omega
  have hp4 : ((t + t : ℕ) : ℤ) - 4 = 2 * (m : ℤ) - 2 := by omega
  have hp1 : t + t - 1 = 2 * m + 1 := by omega
  have hpm : (t + t) / 2 - 1 = m := by omega
  have hdeg : 2 * (t + t - 3) + 1 = 4 * m - 1 := by omega
  let T1 : ℤ → ℤ := fun j ↦ triangularNum (min j (2 * (m : ℤ) - 2 - j) + 1)
  have hT1_symm : ∀ j : ℤ, T1 (2 * (m : ℤ) - 2 - j) = T1 j := by
    intro j
    simp only [T1]
    have hmin : min (2 * (m : ℤ) - 2 - j) (2 * (m : ℤ) - 2 - (2 * (m : ℤ) - 2 - j)) =
        min j (2 * (m : ℤ) - 2 - j) := by
      rw [sub_sub_cancel, min_comm]
    rw [hmin]
  have hh1 : h1Poly (t + t) u =
      ∑ j ∈ Finset.range (2 * m - 1), (T1 j : ℝ) * (-1 : ℝ) ^ j * u ^ j := by
    rw [h1Poly_apply, hp3]
    apply Finset.sum_congr rfl; intro j _; simp only [T1, hp4]
  have hh2 : h2Poly (t + t) u =
      (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * u ^ i) +
        (-1 : ℝ) ^ m * (2 * (m : ℝ) + 1) * u ^ m := by
    rw [h2Poly_apply, hpm, hp1]; push_cast [hp_eq]; ring
  rw [hh1, hh2, mul_add]
  have hprod1 := sum_range_mul_sum_range (2 * m - 1) (2 * m + 1) (by omega) (by omega)
      (fun j ↦ (T1 j : ℝ) * (-1 : ℝ) ^ j) (fun i ↦ (-1 : ℝ) ^ i) u
  have hdim1 : (2 * m - 1) + (2 * m + 1) - 1 = 4 * m - 1 := by omega
  rw [hdim1] at hprod1
  have hprod1' :
      (∑ j ∈ Finset.range (2 * m - 1), (T1 j : ℝ) * (-1 : ℝ) ^ j * u ^ j) *
          (∑ i ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ i * u ^ i) =
        ∑ k ∈ Finset.range (4 * m - 1),
          ((∑ j ∈ Finset.range (2 * m - 1),
              if j ≤ k ∧ k - j < 2 * m + 1 then T1 j else 0 : ℤ) : ℝ) *
            (-1 : ℝ) ^ k * u ^ k := by
    rw [hprod1]
    apply Finset.sum_congr rfl; intro k _
    push_cast; congr 1; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    split_ifs with h
    · have hk : j + (k - j) = k := Nat.add_sub_of_le h.1
      have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) = (-1 : ℝ) ^ k := by rw [← pow_add, hk]
      calc
        (T1 (j : ℤ) : ℝ) * (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j)
            = (T1 (j : ℤ) : ℝ) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j)) := by ring
        _ = (T1 (j : ℤ) : ℝ) * (-1 : ℝ) ^ k := by rw [hpow]
    · ring
  have hprod2 :
      (∑ j ∈ Finset.range (2 * m - 1), (T1 j : ℝ) * (-1 : ℝ) ^ j * u ^ j) *
          ((-1 : ℝ) ^ m * (2 * (m : ℝ) + 1) * u ^ m) =
        ∑ k ∈ Finset.range (4 * m - 1),
          ((if m ≤ k ∧ k - m < 2 * m - 1 then (2 * (m : ℤ) + 1) * T1 (k - m) else 0 : ℤ) : ℝ) *
            (-1 : ℝ) ^ k * u ^ k := by
    have hlen : 4 * m - 1 = m + (2 * m - 1) + m := by omega
    conv_rhs => rw [hlen, Finset.sum_range_add, Finset.sum_range_add]
    have hlo : ∑ k ∈ Finset.range m,
        ((if m ≤ k ∧ k - m < 2 * m - 1 then (2 * (m : ℤ) + 1) * T1 (k - m) else 0 : ℤ) : ℝ) *
          (-1 : ℝ) ^ k * u ^ k = 0 := by
      apply Finset.sum_eq_zero; intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [ite_eq_right_iff.mpr (by omega)]; simp
    have hhi : ∑ l ∈ Finset.range m,
        ((if m ≤ m + (2 * m - 1) + l ∧ (m + (2 * m - 1) + l) - m < 2 * m - 1 then
          (2 * (m : ℤ) + 1) * T1 (((m + (2 * m - 1) + l : ℕ) : ℤ) - m) else 0 : ℤ) : ℝ) *
          (-1 : ℝ) ^ (m + (2 * m - 1) + l) * u ^ (m + (2 * m - 1) + l) = 0 := by
      apply Finset.sum_eq_zero; intro l _; rw [ite_eq_right_iff.mpr (by omega)]; simp
    rw [hlo, hhi, zero_add, add_zero, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [ite_eq_left_iff.mpr (by omega), show ((m + j : ℕ) : ℤ) - (m : ℤ) = (j : ℤ) by omega]
    push_cast; rw [pow_add, pow_add]; ring
  rw [hprod1', hprod2, ← Finset.sum_add_distrib, hdeg]
  let C : ℕ → ℤ := fun k ↦
    (∑ j ∈ Finset.range (2 * m - 1), if j ≤ k ∧ k - j < 2 * m + 1 then T1 j else 0) +
      (if m ≤ k ∧ k - m < 2 * m - 1 then (2 * (m : ℤ) + 1) * T1 (k - m) else 0)
  have hC_symm : ∀ k, k ≤ 4 * m - 2 → C (4 * m - 2 - k) = C k := by
    intro k hk
    simp only [C]
    have hS1 :
        (∑ j ∈ Finset.range (2 * m - 1),
          if j ≤ 4 * m - 2 - k ∧ (4 * m - 2 - k) - j < 2 * m + 1 then T1 j else 0) =
        ∑ j ∈ Finset.range (2 * m - 1),
          if j ≤ k ∧ k - j < 2 * m + 1 then T1 j else 0 := by
      rw [← Finset.sum_range_reflect (fun j ↦ if j ≤ k ∧ k - j < 2 * m + 1 then T1 j else 0)
        (2 * m - 1)]
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show 2 * m - 1 - 1 - j = 2 * m - 2 - j by omega]
      have hcond : (j ≤ 4 * m - 2 - k ∧ (4 * m - 2 - k) - j < 2 * m + 1) ↔
          (2 * m - 2 - j ≤ k ∧ k - (2 * m - 2 - j) < 2 * m + 1) := by omega
      have hT : T1 (j : ℤ) = T1 ((2 * m - 2 - j : ℕ) : ℤ) := by
        rw [show ((2 * m - 2 - j : ℕ) : ℤ) = 2 * (m : ℤ) - 2 - (j : ℤ) by omega, hT1_symm]
      by_cases h1 : j ≤ 4 * m - 2 - k ∧ (4 * m - 2 - k) - j < 2 * m + 1
      · have h2 := hcond.mp h1
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd h2 hc), hT]
      · have h2 : ¬ (2 * m - 2 - j ≤ k ∧ k - (2 * m - 2 - j) < 2 * m + 1) := mt hcond.mpr h1
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2)]
    have hS2 :
        (if m ≤ 4 * m - 2 - k ∧ (4 * m - 2 - k) - m < 2 * m - 1 then
          (2 * (m : ℤ) + 1) * T1 (((4 * m - 2 - k : ℕ) : ℤ) - (m : ℤ)) else 0) =
        (if m ≤ k ∧ k - m < 2 * m - 1 then
          (2 * (m : ℤ) + 1) * T1 ((k : ℤ) - (m : ℤ)) else 0) := by
      have hcond : (m ≤ 4 * m - 2 - k ∧ (4 * m - 2 - k) - m < 2 * m - 1) ↔
          (m ≤ k ∧ k - m < 2 * m - 1) := by omega
      by_cases h1 : m ≤ 4 * m - 2 - k ∧ (4 * m - 2 - k) - m < 2 * m - 1
      · have h2 := hcond.mp h1
        rw [ite_eq_left_iff.mpr (fun hc ↦ absurd h1 hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd h2 hc),
          show ((4 * m - 2 - k : ℕ) : ℤ) - (m : ℤ) =
            2 * (m : ℤ) - 2 - ((k : ℤ) - (m : ℤ)) by omega, hT1_symm]
      · have h2 : ¬ (m ≤ k ∧ k - m < 2 * m - 1) := mt hcond.mpr h1
        rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h1),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc h2)]
    rw [hS1, hS2]
  have hC_lo : ∀ k, k ≤ 2 * m - 1 → C k = tetrahedralNum ((k : ℤ) + 1) := by
    intro k hk
    rcases lt_or_ge k m with hlt | hge
    · have hS2 :
          (if m ≤ k ∧ k - m < 2 * m - 1 then (2 * (m : ℤ) + 1) * T1 (k - m) else 0) = 0 :=
        ite_eq_right_iff.mpr (by omega)
      simp only [C]
      rw [hS2, add_zero, show 2 * m - 1 = (k + 1) + (2 * m - 2 - k) by omega,
        Finset.sum_range_add]
      have hhi : ∑ x ∈ Finset.range (2 * m - 2 - k),
          (if k + 1 + x ≤ k ∧ k - (k + 1 + x) < 2 * m + 1 then T1 ((k + 1 + x : ℕ) : ℤ) else 0) =
          0 := by
        apply Finset.sum_eq_zero; intro x _; rw [ite_eq_right_iff.mpr (by omega)]
      rw [hhi, add_zero]
      have hlo : ∑ j ∈ Finset.range (k + 1),
          (if j ≤ k ∧ k - j < 2 * m + 1 then T1 (j : ℤ) else 0) =
          ∑ j ∈ Finset.range (k + 1), triangularNum ((j : ℤ) + 1) := by
        apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [ite_eq_left_iff.mpr (by omega)]
        simp only [T1, show min (j : ℤ) (2 * (m : ℤ) - 2 - (j : ℤ)) = (j : ℤ) by omega]
      rw [hlo, sum_triangularNum_succ]
      push_cast
      rfl
    · simp only [C]
      have hS2 : (if m ≤ k ∧ k - m < 2 * m - 1 then
            (2 * (m : ℤ) + 1) * T1 ((k : ℤ) - (m : ℤ)) else 0) =
          (2 * (m : ℤ) + 1) * triangularNum (((k : ℤ) - (m : ℤ)) + 1) := by
        rw [ite_eq_left_iff.mpr (by omega)]
        simp only [T1, show min ((k : ℤ) - (m : ℤ))
          (2 * (m : ℤ) - 2 - ((k : ℤ) - (m : ℤ))) = (k : ℤ) - (m : ℤ) by omega]
      have hS1 :
          (∑ j ∈ Finset.range (2 * m - 1), if j ≤ k ∧ k - j < 2 * m + 1 then T1 j else 0) =
            ∑ j ∈ Finset.range (k + 1), T1 j := by
        rcases eq_or_lt_of_le hk with rfl | hlt'
        · rw [show 2 * m - 1 + 1 = (2 * m - 1) + 1 by omega, Finset.sum_range_succ]
          have hT0 : T1 ((2 * m - 1 : ℕ) : ℤ) = 0 := by
            simp only [T1, show min ((2 * m - 1 : ℕ) : ℤ)
              (2 * (m : ℤ) - 2 - ((2 * m - 1 : ℕ) : ℤ)) + 1 = 0 by omega,
              triangularNum_of_nonpos (le_refl 0)]
          rw [hT0, add_zero]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [ite_eq_left_iff.mpr (by omega)]
        · rw [show 2 * m - 1 = (k + 1) + (2 * m - 2 - k) by omega, Finset.sum_range_add]
          have hhi : ∑ x ∈ Finset.range (2 * m - 2 - k),
              (if k + 1 + x ≤ k ∧ k - (k + 1 + x) < 2 * m + 1 then
                T1 ((k + 1 + x : ℕ) : ℤ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro x _; rw [ite_eq_right_iff.mpr (by omega)]
          rw [hhi, add_zero]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [ite_eq_left_iff.mpr (by omega)]
      rw [hS1, hS2, show k + 1 = m + (k + 1 - m) by omega, Finset.sum_range_add]
      have hlow : ∑ j ∈ Finset.range m, T1 (j : ℤ) = tetrahedralNum (m : ℤ) := by
        rw [← sum_triangularNum_succ m]
        apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        simp only [T1, show min (j : ℤ) (2 * (m : ℤ) - 2 - (j : ℤ)) = (j : ℤ) by omega]
      have hupp : ∑ j ∈ Finset.range (k + 1 - m), T1 ((m + j : ℕ) : ℤ) =
          tetrahedralNum ((m : ℤ) - 1) -
            tetrahedralNum ((m : ℤ) - 1 - ((k + 1 - m : ℕ) : ℤ)) := by
        rw [← sum_triangularNum_rev m (k + 1 - m) (by omega)]
        apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        simp only [T1, show min ((m + j : ℕ) : ℤ)
          (2 * (m : ℤ) - 2 - ((m + j : ℕ) : ℤ)) + 1 = (m : ℤ) - 1 - (j : ℤ) by omega]
      rw [show ((k + 1 - m : ℕ) : ℤ) = (k : ℤ) + 1 - (m : ℤ) by omega] at hupp
      rw [hlow, hupp]
      apply mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0)
      have htm := tetrahedralNum_eq_of_ge_neg_two (by omega : -2 ≤ (m : ℤ))
      have htm1 := tetrahedralNum_eq_of_ge_neg_two (by omega : -2 ≤ (m : ℤ) - 1)
      have htr := tetrahedralNum_eq_of_ge_neg_two
        (by omega : -2 ≤ (m : ℤ) - 1 - ((k : ℤ) + 1 - (m : ℤ)))
      have htk := tetrahedralNum_eq_of_ge_neg_two (by omega : -2 ≤ (k : ℤ) + 1)
      have htri := triangularNum_twice (by omega : 0 ≤ (k : ℤ) - (m : ℤ) + 1)
      linear_combination htm + htm1 - htr + 3 * (2 * (m : ℤ) + 1) * htri - htk
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  have hCk : C k = tetrahedralNum (min (k : ℤ) ((2 * (t + t - 3) : ℤ) - k) + 1) := by
    rw [show (2 * (t + t - 3) : ℤ) = 4 * (m : ℤ) - 2 by omega]
    rcases le_or_gt k (2 * m - 1) with hle | hgt
    · rw [show min (k : ℤ) (4 * (m : ℤ) - 2 - k) = k by omega]
      exact hC_lo k hle
    · have hle' : 4 * m - 2 - k ≤ 2 * m - 1 := by omega
      rw [show min (k : ℤ) (4 * (m : ℤ) - 2 - k) = ((4 * m - 2 - k : ℕ) : ℤ) by omega,
        ← hC_symm k (by omega)]
      simpa [Nat.cast_sub (show k ≤ 4 * m - 2 by omega)] using hC_lo (4 * m - 2 - k) hle'
  have hC_eq :
      ((∑ j ∈ Finset.range (2 * m - 1), if j ≤ k ∧ k - j < 2 * m + 1 then T1 j else 0) +
        (if m ≤ k ∧ k - m < 2 * m - 1 then (2 * (m : ℤ) + 1) * T1 (k - m) else 0) : ℤ) = C k :=
    rfl
  calc
    ((∑ j ∈ Finset.range (2 * m - 1), if j ≤ k ∧ k - j < 2 * m + 1 then T1 j else 0 : ℤ) : ℝ) *
          (-1 : ℝ) ^ k * u ^ k +
        ((if m ≤ k ∧ k - m < 2 * m - 1 then (2 * (m : ℤ) + 1) * T1 (k - m) else 0 : ℤ) : ℝ) *
          (-1 : ℝ) ^ k * u ^ k
        = (C k : ℝ) * (-1 : ℝ) ^ k * u ^ k := by rw [← hC_eq, Int.cast_add]; ring
    _ = (tetrahedralNum (min (k : ℤ) ((2 * (t + t - 3) : ℤ) - k) + 1) : ℝ) *
          (-1 : ℝ) ^ k * u ^ k := by rw [hCk]

/-- Combined Appendix A polynomial factorization (`prop:appendix 1` + `prop:appendix 2`):
`gpNat p u = (u + 1)^4 * h1Poly p u * h2Poly p u` for even `p ≥ 4`. -/
theorem gpNat_factorization {p : ℕ} (hp : 4 ≤ p) (heven : Even p) (u : ℝ) :
    gpNat p u = (u + 1) ^ 4 * h1Poly p u * h2Poly p u := by
  rw [appendix_prop_one hp heven u, ← appendix_prop_two hp heven u]
  ring

/-! ### Palindromic Reduction and Exact Closed-Form Evaluations (`p ∈ {3, 4, 6, 8, 10}`) -/

/-- Exact Appendix Example 1 constant `β₁ := 1 + 7^(1/3) * ((13 - 9√2)^(1/3) + (13 + 9√2)^(1/3))`
(`sections/6_Appendix.tex:99`). -/
noncomputable def alpha8Beta1 : ℝ :=
  1 + (7 : ℝ) ^ ((1 : ℝ) / 3) *
    ((13 - 9 * Real.sqrt 2) ^ ((1 : ℝ) / 3) + (13 + 9 * Real.sqrt 2) ^ ((1 : ℝ) / 3))

theorem alpha8Beta1_def :
    alpha8Beta1 =
      1 + (7 : ℝ) ^ ((1 : ℝ) / 3) *
        ((13 - 9 * Real.sqrt 2) ^ ((1 : ℝ) / 3) + (13 + 9 * Real.sqrt 2) ^ ((1 : ℝ) / 3)) := by
  rfl

/-- Exact Appendix Example 1 constant `β₂ := √(β₁² - 36)` (`sections/6_Appendix.tex:100`). -/
noncomputable def alpha8Beta2 : ℝ :=
  Real.sqrt (alpha8Beta1 ^ 2 - 36)

theorem alpha8Beta2_def :
    alpha8Beta2 = Real.sqrt (alpha8Beta1 ^ 2 - 36) := by rfl

/-- Exact Appendix Example 1 constant `β₃ := β₁ + β₂` (`sections/6_Appendix.tex:101`). -/
noncomputable def alpha8Beta3 : ℝ :=
  alpha8Beta1 + alpha8Beta2

theorem alpha8Beta3_def :
    alpha8Beta3 = alpha8Beta1 + alpha8Beta2 := by rfl

/-- Exact Appendix Example 1 closed form for `α(|·|^8)` (`eq:alpha8`,
`sections/6_Appendix.tex:97`). -/
noncomputable def alpha8ClosedForm : ℝ :=
  (13996800 +
      2239488 *
        (alpha8Beta2 + (7 * (13 - 9 * Real.sqrt 2)) ^ ((1 : ℝ) / 3) +
          (7 * (13 + 9 * Real.sqrt 2)) ^ ((1 : ℝ) / 3)) +
      alpha8Beta3 ^ 8) /
    (1679616 + 48 * alpha8Beta3 ^ 7 + 7 * alpha8Beta3 ^ 8)

theorem alpha8ClosedForm_def :
    alpha8ClosedForm =
      (13996800 +
          2239488 *
            (alpha8Beta2 + (7 * (13 - 9 * Real.sqrt 2)) ^ ((1 : ℝ) / 3) +
              (7 * (13 + 9 * Real.sqrt 2)) ^ ((1 : ℝ) / 3)) +
          alpha8Beta3 ^ 8) /
        (1679616 + 48 * alpha8Beta3 ^ 7 + 7 * alpha8Beta3 ^ 8) := by
  rfl

/-- Exact Appendix Example 2 closed form for `α(|·|^{10})` (`eq:alpha10`,
`sections/6_Appendix.tex:105`). -/
noncomputable def alpha10ClosedForm : ℝ :=
  (201 + 23 * (3 : ℝ) ^ ((2 : ℝ) / 3) + 126 * (3 : ℝ) ^ ((1 : ℝ) / 3) -
      (135 + 50 * (3 : ℝ) ^ ((2 : ℝ) / 3) + 45 * (3 : ℝ) ^ ((1 : ℝ) / 3)) *
        Real.sqrt ((3 : ℝ) ^ ((2 : ℝ) / 3) + 2 * (3 : ℝ) ^ ((1 : ℝ) / 3) - 3)) /
    (2 * ((3 : ℝ) ^ ((2 : ℝ) / 3) + 12 * (1 + (3 : ℝ) ^ ((1 : ℝ) / 3))))

theorem alpha10ClosedForm_def :
    alpha10ClosedForm =
      (201 + 23 * (3 : ℝ) ^ ((2 : ℝ) / 3) + 126 * (3 : ℝ) ^ ((1 : ℝ) / 3) -
          (135 + 50 * (3 : ℝ) ^ ((2 : ℝ) / 3) + 45 * (3 : ℝ) ^ ((1 : ℝ) / 3)) *
            Real.sqrt ((3 : ℝ) ^ ((2 : ℝ) / 3) + 2 * (3 : ℝ) ^ ((1 : ℝ) / 3) - 3)) /
        (2 * ((3 : ℝ) ^ ((2 : ℝ) / 3) + 12 * (1 + (3 : ℝ) ^ ((1 : ℝ) / 3)))) := by
  rfl

/-- Palindromic reduction of `h_{2,8}` (`sections/6_Appendix.tex:88-92`):
for `u ≠ 0`, `h2Poly 8 u = u^3 * ((u + u⁻¹)^3 - (u + u⁻¹)^2 - 2 * (u + u⁻¹) - 6)`. -/
theorem h2Poly_eight_palindromic {u : ℝ} (hu : u ≠ 0) :
    h2Poly 8 u = u ^ 3 * ((u + u⁻¹) ^ 3 - (u + u⁻¹) ^ 2 - 2 * (u + u⁻¹) - 6) := by
  rw [h2Poly_apply]
  simp only [show (8 : ℕ) / 2 - 1 = 3 from rfl, show (8 : ℕ) - 1 = 7 from rfl,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  field_simp
  ring

private lemma fp_neg_eq {p : ℕ} (hp : 2 ≤ p) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (fp (p : ℝ) (-u))⁻¹ =
      (((p : ℝ) - 1) * u ^ p + (p : ℝ) * u ^ (p - 1) + 1) /
        (u ^ p + (p : ℝ) * u + ((p : ℝ) - 1)) := by
  have hne : (-u : ℝ) ≠ 1 := by intro h; linarith
  rw [fp_of_ne_one hne, inv_div]
  have habs : |-u| = u := by rw [abs_neg, abs_of_pos hu0]
  have hsign : Real.sign (-u) = -1 := Real.sign_of_neg (by linarith)
  have hpow1 : u ^ ((p : ℝ) - 1) = u ^ (p - 1) := by
    have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
    rw [← hc, Real.rpow_natCast]
  rw [habs, hsign, Real.rpow_natCast, hpow1]
  ring

private lemma triangularNum_small :
    triangularNum 1 = 1 ∧ triangularNum 2 = 3 ∧ triangularNum 3 = 6 ∧ triangularNum 4 = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [triangularNum_of_pos (by omega)]
      decide

/-- Explicit root `u₀ ∈ [0, 1]` of `g₃` and exact evaluation `(f₃(-u₀))⁻¹` from Table 1
(`sections/1_Introduction.tex:59`, `sections/6_Appendix.tex:108-110`). -/
theorem exists_root_gp_three :
    ∃ u₀ ∈ Set.Icc (0 : ℝ) 1, gp 3 u₀ = 0 ∧
      (fp 3 (-u₀))⁻¹ = (1 - Real.sqrt 2 * (3 : ℝ) ^ ((1 : ℝ) / 4) + Real.sqrt 3) / 2 := by
  set r : ℝ := Real.sqrt 2
  set s : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hs4 : s ^ 4 = 3 := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hs2_eq : s ^ 2 = Real.sqrt 3 := by
    symm
    refine (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).mpr ?_
    calc
      (3 : ℝ) = s ^ 4 := hs4.symm
      _ = s ^ 2 * s ^ 2 := by ring
  have hrs_lt : r * s < 2 := by
    have hsq : (r * s) ^ 4 < 2 ^ 4 := by
      have hrs4 : (r * s) ^ 4 = 12 := by linear_combination (r ^ 2 + 2) * s ^ 4 * hr2 + 4 * hs4
      linarith
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hsq
  set u₀ : ℝ := (1 + s ^ 2) * (2 - r * s) / 2
  have hu0_pos : 0 < u₀ := by
    have h1 : 0 < 2 - r * s := by linarith
    positivity
  have hu0_lt_one : u₀ < 1 := by
    have hgt : 0 < (r * s * (1 + s ^ 2)) ^ 2 - (2 * s ^ 2) ^ 2 := by
      calc
        (r * s * (1 + s ^ 2)) ^ 2 - (2 * s ^ 2) ^ 2
            = (r ^ 2 - 2) * s ^ 2 * (1 + s ^ 2) ^ 2 + 2 * s ^ 2 * (1 + s ^ 4) := by ring
        _ = 0 * s ^ 2 * (1 + s ^ 2) ^ 2 + 2 * s ^ 2 * (1 + 3) := by rw [hr2, hs4]; ring
        _ = 8 * s ^ 2 := by ring
        _ > 0 := by positivity
    have hlt : 2 * s ^ 2 < r * s * (1 + s ^ 2) := by
      by_contra hle
      push Not at hle
      have hpow : (r * s * (1 + s ^ 2)) ^ 2 ≤ (2 * s ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle 2
      linarith
    dsimp [u₀]
    linarith
  have hu_sq : u₀ ^ 2 = (2 + 2 * s ^ 2) * u₀ - 1 := by
    have h4 : 4 * (u₀ ^ 2 - (2 + 2 * s ^ 2) * u₀ + 1) = 0 := by
      calc
        4 * (((1 + s ^ 2) * (2 - r * s) / 2) ^ 2 -
            (2 + 2 * s ^ 2) * ((1 + s ^ 2) * (2 - r * s) / 2) + 1)
            = (1 + s ^ 2) ^ 2 * (r ^ 2 * s ^ 2 - 4) + 4 := by ring
        _ = (1 + 2 * s ^ 2 + s ^ 4) * (2 * s ^ 2 - 4) + 4 := by rw [hr2]; ring
        _ = (4 + 2 * s ^ 2) * (2 * s ^ 2 - 4) + 4 := by rw [hs4]; ring
        _ = 4 * s ^ 4 - 12 := by ring
        _ = 0 := by rw [hs4]; norm_num
    dsimp [u₀] at h4 ⊢
    linarith
  refine ⟨u₀, ⟨le_of_lt hu0_pos, le_of_lt hu0_lt_one⟩, ?_, ?_⟩
  · have hnat : gp 3 u₀ = gpNat 3 u₀ := by simpa using (gpNat_eq_gp (p := 3) (by omega) u₀).symm
    rw [hnat, gpNat_apply]
    norm_num
    linear_combination (u₀ ^ 2 - (2 - 2 * s ^ 2) * u₀ + 1) *
      (by linear_combination hu_sq : u₀ ^ 2 - (2 + 2 * s ^ 2) * u₀ + 1 = 0) +
      4 * u₀ ^ 2 * hs4
  · have hfp := fp_neg_eq (p := 3) (by omega) hu0_pos hu0_lt_one
    norm_num at hfp
    rw [hfp, ← hs2_eq]
    have hden : 0 < u₀ ^ 3 + 3 * u₀ + 2 := by positivity
    field_simp
    have hu3 : u₀ ^ 3 = (15 + 8 * s ^ 2) * u₀ - (2 + 2 * s ^ 2) := by
      have hk2 : (2 + 2 * s ^ 2) ^ 2 = 16 + 8 * s ^ 2 := by linear_combination 4 * hs4
      linear_combination (u₀ + 2 + 2 * s ^ 2) * hu_sq + u₀ * hk2
    have h2u : 2 * u₀ = (1 + s ^ 2) * (2 - r * s) := by dsimp [u₀]; ring
    have hL : 2 * (2 * u₀ ^ 3 + 3 * u₀ ^ 2 + 1) =
        (192 + 108 * s ^ 2) - (102 + 58 * s ^ 2) * (r * s) := by
      calc
        2 * (2 * u₀ ^ 3 + 3 * u₀ ^ 2 + 1)
            = (36 + 22 * s ^ 2) * (2 * u₀) - (12 + 8 * s ^ 2) := by rw [hu3, hu_sq]; ring
        _ = (36 + 22 * s ^ 2) * ((1 + s ^ 2) * (2 - r * s)) - (12 + 8 * s ^ 2) := by rw [h2u]
        _ = (192 + 108 * s ^ 2) - (102 + 58 * s ^ 2) * (r * s) +
              22 * (2 - r * s) * (s ^ 4 - 3) := by ring
        _ = (192 + 108 * s ^ 2) - (102 + 58 * s ^ 2) * (r * s) := by rw [hs4]; ring
    have hden_eq : 2 * (u₀ ^ 3 + 3 * u₀ + 2) =
        (84 + 48 * s ^ 2) - (42 + 26 * s ^ 2) * (r * s) := by
      calc
        2 * (u₀ ^ 3 + 3 * u₀ + 2)
            = (18 + 8 * s ^ 2) * (2 * u₀) - 4 * s ^ 2 := by rw [hu3]; ring
        _ = (18 + 8 * s ^ 2) * ((1 + s ^ 2) * (2 - r * s)) - 4 * s ^ 2 := by rw [h2u]
        _ = (84 + 48 * s ^ 2) - (42 + 26 * s ^ 2) * (r * s) +
              8 * (2 - r * s) * (s ^ 4 - 3) := by ring
        _ = (84 + 48 * s ^ 2) - (42 + 26 * s ^ 2) * (r * s) := by rw [hs4]; ring
    have hR : (1 - r * s + s ^ 2) * (2 * (u₀ ^ 3 + 3 * u₀ + 2)) =
        2 * ((192 + 108 * s ^ 2) - (102 + 58 * s ^ 2) * (r * s)) := by
      rw [hden_eq]
      calc
        (1 - r * s + s ^ 2) * ((84 + 48 * s ^ 2) - (42 + 26 * s ^ 2) * (r * s))
            = (84 + 132 * s ^ 2 + 48 * s ^ 4) + (42 + 26 * s ^ 2) * s ^ 2 * r ^ 2 -
                (126 + 116 * s ^ 2 + 26 * s ^ 4) * (r * s) := by ring
        _ = (84 + 132 * s ^ 2 + 48 * 3) + (42 + 26 * s ^ 2) * s ^ 2 * 2 -
                (126 + 116 * s ^ 2 + 26 * 3) * (r * s) := by rw [hr2, hs4]
        _ = (228 + 216 * s ^ 2 + 52 * s ^ 4) - (204 + 116 * s ^ 2) * (r * s) := by ring
        _ = (228 + 216 * s ^ 2 + 52 * 3) - (204 + 116 * s ^ 2) * (r * s) := by rw [hs4]
        _ = 2 * ((192 + 108 * s ^ 2) - (102 + 58 * s ^ 2) * (r * s)) := by ring
    linarith

/-- Explicit root `u₀ ∈ [0, 1]` of `g₄` and exact evaluation `(f₄(-u₀))⁻¹ = 2 - √3` from Table 1
(`sections/1_Introduction.tex:59`). -/
theorem exists_root_gp_four :
    ∃ u₀ ∈ Set.Icc (0 : ℝ) 1, gp 4 u₀ = 0 ∧ (fp 4 (-u₀))⁻¹ = 2 - Real.sqrt 3 := by
  set s : ℝ := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_lt : s < 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith : s ^ 2 < 2 ^ 2)
  have hs_gt : 1 < s := by
    by_contra hle; push Not at hle
    have hsq : s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    linarith
  set u₀ : ℝ := 2 - s
  have hu0_pos : 0 < u₀ := by dsimp [u₀]; linarith
  have hu0_lt_one : u₀ < 1 := by dsimp [u₀]; linarith
  have hu_sq : u₀ ^ 2 - 4 * u₀ + 1 = 0 := by dsimp [u₀]; linear_combination hs2
  refine ⟨u₀, ⟨le_of_lt hu0_pos, le_of_lt hu0_lt_one⟩, ?_, ?_⟩
  · have hnat : gp 4 u₀ = gpNat 4 u₀ := by simpa using (gpNat_eq_gp (p := 4) (by omega) u₀).symm
    have hfac := gpNat_factorization (p := 4) (by omega) (by decide) u₀
    have hh2 : h2Poly 4 u₀ = u₀ ^ 2 - 4 * u₀ + 1 := by
      rw [h2Poly_apply]
      simp only [show (4 : ℕ) / 2 - 1 = 1 from rfl, show (4 : ℕ) - 1 = 3 from rfl,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num; ring
    rw [hnat, hfac, hh2, hu_sq]; ring
  · have hfp := fp_neg_eq (p := 4) (by omega) hu0_pos hu0_lt_one
    norm_num at hfp
    rw [hfp]
    have hden : 0 < u₀ ^ 4 + 4 * u₀ + 3 := by positivity
    field_simp
    linear_combination -(u₀ ^ 3 + u₀ ^ 2 - u₀ - 1) * hu_sq

/-- Explicit root `u₀ ∈ [0, 1]` of `g₆` and exact evaluation `(f₆(-u₀))⁻¹ = (7 - 3√5)/2` from
Table 1 (`sections/1_Introduction.tex:59`, `sections/6_Appendix.tex:106`). -/
theorem exists_root_gp_six :
    ∃ u₀ ∈ Set.Icc (0 : ℝ) 1, gp 6 u₀ = 0 ∧
      (fp 6 (-u₀))⁻¹ = (7 - 3 * Real.sqrt 5) / 2 := by
  set s : ℝ := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_lt : s < 3 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith : s ^ 2 < 3 ^ 2)
  have hs_gt : 2 < s := by
    by_contra hle; push Not at hle
    have hsq : s ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    linarith
  set u₀ : ℝ := (3 - s) / 2
  have hu0_pos : 0 < u₀ := by dsimp [u₀]; linarith
  have hu0_lt_one : u₀ < 1 := by dsimp [u₀]; linarith
  have hu_sq : u₀ ^ 2 - 3 * u₀ + 1 = 0 := by dsimp [u₀]; linear_combination (1 / 4 : ℝ) * hs2
  refine ⟨u₀, ⟨le_of_lt hu0_pos, le_of_lt hu0_lt_one⟩, ?_, ?_⟩
  · have hnat : gp 6 u₀ = gpNat 6 u₀ := by simpa using (gpNat_eq_gp (p := 6) (by omega) u₀).symm
    have hfac := gpNat_factorization (p := 6) (by omega) (by decide) u₀
    have hh1 : h1Poly 6 u₀ = 1 - 3 * u₀ + u₀ ^ 2 := by
      rw [h1Poly_apply]
      simp only [show (6 : ℕ) - 3 = 3 from rfl, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty]
      norm_num
      rw [triangularNum_small.1, triangularNum_small.2.1]
      norm_num; ring
    rw [hnat, hfac, hh1]
    linear_combination (u₀ + 1) ^ 4 * h2Poly 6 u₀ * hu_sq
  · have hfp := fp_neg_eq (p := 6) (by omega) hu0_pos hu0_lt_one
    norm_num at hfp
    rw [hfp]
    have hden : 0 < u₀ ^ 6 + 6 * u₀ + 5 := by positivity
    have hu2_cf : u₀ ^ 2 = (7 - 3 * s) / 2 := by
      dsimp [u₀]; linear_combination (1 / 4 : ℝ) * hs2
    have hu3 : u₀ ^ 3 = 8 * u₀ - 3 := by linear_combination (u₀ + 3) * hu_sq
    have hu4 : u₀ ^ 4 = 21 * u₀ - 8 := by linear_combination (u₀ ^ 2 + 3 * u₀ + 8) * hu_sq
    have hu5 : u₀ ^ 5 = 55 * u₀ - 21 := by
      linear_combination (u₀ ^ 3 + 3 * u₀ ^ 2 + 8 * u₀ + 21) * hu_sq
    have hu6 : u₀ ^ 6 = 144 * u₀ - 55 := by
      linear_combination (u₀ ^ 4 + 3 * u₀ ^ 3 + 8 * u₀ ^ 2 + 21 * u₀ + 55) * hu_sq
    have hnum : 5 * u₀ ^ 6 + 6 * u₀ ^ 5 + 1 = 50 * u₀ ^ 4 := by rw [hu6, hu5, hu4]; ring
    have hden_eq : u₀ ^ 6 + 6 * u₀ + 5 = 50 * u₀ ^ 2 := by
      rw [hu6]; linear_combination -50 * hu_sq
    rw [hnum, hden_eq, ← hu2_cf]
    have hu0_ne : u₀ ≠ 0 := ne_of_gt hu0_pos
    field_simp

/-- Explicit root `u₀ ∈ [0, 1]` of `g₈` and exact evaluation `(f₈(-u₀))⁻¹ = alpha8ClosedForm` from
Appendix Example 1 (`eq:alpha8`, `sections/6_Appendix.tex:86-102`). -/
theorem exists_root_gp_eight :
    ∃ u₀ ∈ Set.Icc (0 : ℝ) 1, gp 8 u₀ = 0 ∧ (fp 8 (-u₀))⁻¹ = alpha8ClosedForm := by
  set s : ℝ := Real.sqrt 2
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h13_gt : 9 * s < 13 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by linarith : (9 * s) ^ 2 < 13 ^ 2)
  have h13_pos : 0 < 13 - 9 * s := by linarith
  have h13p_pos : 0 < 13 + 9 * s := by positivity
  set a : ℝ := (7 * (13 - 9 * s)) ^ ((1 : ℝ) / 3)
  set b : ℝ := (7 * (13 + 9 * s)) ^ ((1 : ℝ) / 3)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have ha3 : a ^ 3 = 7 * (13 - 9 * s) := by
    dsimp [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hb3 : b ^ 3 = 7 * (13 + 9 * s) := by
    dsimp [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hab : a * b = 7 := by
    have hpow : (a * b) ^ 3 = 7 ^ 3 := by
      calc
        (a * b) ^ 3 = a ^ 3 * b ^ 3 := by ring
        _ = 49 * (169 - 81 * s ^ 2) := by rw [ha3, hb3]; ring
        _ = 7 ^ 3 := by rw [hs2]; norm_num
    have hfac : (a * b - 7) * ((a * b) ^ 2 + 7 * (a * b) + 49) = 0 := by
      linear_combination hpow
    have hpos : 0 < (a * b) ^ 2 + 7 * (a * b) + 49 := by positivity
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  have ht3 : (a + b) ^ 3 = 21 * (a + b) + 182 := by
    calc
      (a + b) ^ 3 = a ^ 3 + b ^ 3 + 3 * (a * b) * (a + b) := by ring
      _ = 21 * (a + b) + 182 := by rw [ha3, hb3, hab]; ring
  have hb1_eq : alpha8Beta1 = 1 + (a + b) := by
    rw [alpha8Beta1_def]
    have ha' : (7 : ℝ) ^ ((1 : ℝ) / 3) * (13 - 9 * s) ^ ((1 : ℝ) / 3) = a := by
      dsimp [a]; rw [← Real.mul_rpow (by norm_num) (le_of_lt h13_pos)]
    have hb' : (7 : ℝ) ^ ((1 : ℝ) / 3) * (13 + 9 * s) ^ ((1 : ℝ) / 3) = b := by
      dsimp [b]; rw [← Real.mul_rpow (by norm_num) (le_of_lt h13p_pos)]
    change 1 + (7 : ℝ) ^ ((1 : ℝ) / 3) *
        ((13 - 9 * s) ^ ((1 : ℝ) / 3) + (13 + 9 * s) ^ ((1 : ℝ) / 3)) = 1 + (a + b)
    rw [mul_add, ha', hb']
  have ht_gt6 : 6 < a + b := by
    by_contra hle; push Not at hle
    have ht_pos : 0 < a + b := add_pos ha_pos hb_pos
    rcases le_or_gt ((a + b) ^ 2) 21 with h21 | h21
    · have hprod : (a + b) * ((a + b) ^ 2 - 21) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (by linarith)
      linarith
    · have hsq36 : (a + b) ^ 2 ≤ 36 := by
        have := pow_le_pow_left₀ (le_of_lt ht_pos) hle 2; linarith
      have hprod : (a + b) * ((a + b) ^ 2 - 21) ≤ 6 * (36 - 21) :=
        mul_le_mul hle (by linarith) (by linarith) (by norm_num)
      linarith
  have hb1_gt6 : 6 < alpha8Beta1 := by linarith
  have hb2_sq : alpha8Beta2 ^ 2 = alpha8Beta1 ^ 2 - 36 := by
    rw [alpha8Beta2_def]; exact Real.sq_sqrt (by nlinarith)
  have hb2_pos : 0 < alpha8Beta2 := by
    rw [alpha8Beta2_def]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hb3_gt6 : 6 < alpha8Beta3 := by rw [alpha8Beta3_def]; linarith
  set u₀ : ℝ := 6 / alpha8Beta3
  have hu0_pos : 0 < u₀ := by positivity
  have hu0_lt_one : u₀ < 1 := (div_lt_one (by linarith)).mpr hb3_gt6
  refine ⟨u₀, ⟨le_of_lt hu0_pos, le_of_lt hu0_lt_one⟩, ?_, ?_⟩
  · have hu_inv : u₀ + u₀⁻¹ = alpha8Beta1 / 3 := by
      have hb3_ne : alpha8Beta3 ≠ 0 := by linarith
      have hdiff : alpha8Beta3 ^ 2 + 36 - 2 * alpha8Beta1 * alpha8Beta3 = 0 := by
        rw [alpha8Beta3_def]; linear_combination hb2_sq
      dsimp [u₀]; field_simp; linarith
    have hpal_zero : (u₀ + u₀⁻¹) ^ 3 - (u₀ + u₀⁻¹) ^ 2 - 2 * (u₀ + u₀⁻¹) - 6 = 0 := by
      rw [hu_inv, hb1_eq]; linear_combination (1 / 27 : ℝ) * ht3
    have hh2 : h2Poly 8 u₀ = 0 := by
      rw [h2Poly_eight_palindromic (ne_of_gt hu0_pos), hpal_zero, mul_zero]
    have hnat : gp 8 u₀ = gpNat 8 u₀ := by simpa using (gpNat_eq_gp (p := 8) (by omega) u₀).symm
    have hfac := gpNat_factorization (p := 8) (by omega) (by decide) u₀
    rw [hnat, hfac, hh2, mul_zero]
  · have hfp := fp_neg_eq (p := 8) (by omega) hu0_pos hu0_lt_one
    norm_num at hfp
    rw [hfp, alpha8ClosedForm_def]
    have hden1 : 0 < u₀ ^ 8 + 8 * u₀ + 7 := by positivity
    have hden2 : 0 < 1679616 + 48 * alpha8Beta3 ^ 7 + 7 * alpha8Beta3 ^ 8 := by positivity
    have hb3_eq : alpha8Beta3 = 1 + a + b + alpha8Beta2 := by rw [alpha8Beta3_def, hb1_eq]; ring
    have hab_sum : alpha8Beta2 + (7 * (13 - 9 * s)) ^ ((1 : ℝ) / 3) +
        (7 * (13 + 9 * s)) ^ ((1 : ℝ) / 3) = alpha8Beta3 - 1 := by
      change alpha8Beta2 + a + b = alpha8Beta3 - 1; linarith
    change (7 * u₀ ^ 8 + 8 * u₀ ^ 7 + 1) / (u₀ ^ 8 + 8 * u₀ + 7) =
      (13996800 +
          2239488 *
            (alpha8Beta2 + (7 * (13 - 9 * s)) ^ ((1 : ℝ) / 3) +
              (7 * (13 + 9 * s)) ^ ((1 : ℝ) / 3)) +
          alpha8Beta3 ^ 8) /
        (1679616 + 48 * alpha8Beta3 ^ 7 + 7 * alpha8Beta3 ^ 8)
    rw [hab_sum]; dsimp [u₀]; field_simp; ring

/-- Explicit root `u₀ ∈ [0, 1]` of `g₁₀` and exact evaluation `(f₁₀(-u₀))⁻¹ = alpha10ClosedForm`
from Appendix Example 2 (`eq:alpha10`, `sections/6_Appendix.tex:104-106`). -/
theorem exists_root_gp_ten :
    ∃ u₀ ∈ Set.Icc (0 : ℝ) 1, gp 10 u₀ = 0 ∧ (fp 10 (-u₀))⁻¹ = alpha10ClosedForm := by
  set c : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 3)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc3 : c ^ 3 = 3 := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc2 : c ^ 2 = (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hc_gt1 : 1 < c := by
    by_contra hle; push Not at hle
    have hpow : c ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (le_of_lt hc_pos) hle 3
    linarith
  have hD_pos : 0 < c ^ 2 + 2 * c - 3 := by nlinarith
  set s : ℝ := Real.sqrt (c ^ 2 + 2 * c - 3)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
  have hs2 : s ^ 2 = c ^ 2 + 2 * c - 3 := Real.sq_sqrt (le_of_lt hD_pos)
  have hs_lt : s < c + 1 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith : s ^ 2 < (c + 1) ^ 2)
  have hcm1_lt_s : c - 1 < s :=
    lt_of_pow_lt_pow_left₀ 2 (le_of_lt hs_pos) (by linarith : (c - 1) ^ 2 < s ^ 2)
  set u₀ : ℝ := (c + 1 - s) / 2
  have hu0_pos : 0 < u₀ := by dsimp [u₀]; linarith
  have hu0_lt_one : u₀ < 1 := by dsimp [u₀]; linarith
  have hu_sq : u₀ ^ 2 = (c + 1) * u₀ - 1 := by dsimp [u₀]; linear_combination (1 / 4 : ℝ) * hs2
  refine ⟨u₀, ⟨le_of_lt hu0_pos, le_of_lt hu0_lt_one⟩, ?_, ?_⟩
  · have hh1 : h1Poly 10 u₀ =
        1 - 3 * u₀ + 6 * u₀ ^ 2 - 10 * u₀ ^ 3 + 6 * u₀ ^ 4 - 3 * u₀ ^ 5 + u₀ ^ 6 := by
      rw [h1Poly_apply]
      simp only [show (10 : ℕ) - 3 = 7 from rfl, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty]
      norm_num
      rw [triangularNum_small.1, triangularNum_small.2.1, triangularNum_small.2.2.1,
        triangularNum_small.2.2.2]
      norm_num; ring
    have hh1_zero : h1Poly 10 u₀ = 0 := by
      rw [hh1]
      linear_combination
        (u₀ ^ 4 + (c - 2) * u₀ ^ 3 + (c ^ 2 - c + 3) * u₀ ^ 2 + (c - 2) * u₀ + 1) *
          (by linear_combination hu_sq : u₀ ^ 2 - (c + 1) * u₀ + 1 = 0) +
        u₀ ^ 3 * hc3
    have hnat : gp 10 u₀ = gpNat 10 u₀ := by
      simpa using (gpNat_eq_gp (p := 10) (by omega) u₀).symm
    have hfac := gpNat_factorization (p := 10) (by omega) (by decide) u₀
    rw [hnat, hfac, hh1_zero]; ring
  · have hfp := fp_neg_eq (p := 10) (by omega) hu0_pos hu0_lt_one
    norm_num at hfp
    rw [hfp, alpha10ClosedForm_def, ← hc2]
    change (9 * u₀ ^ 10 + 10 * u₀ ^ 9 + 1) / (u₀ ^ 10 + 10 * u₀ + 9) =
      (201 + 23 * c ^ 2 + 126 * c - (135 + 50 * c ^ 2 + 45 * c) * s) /
        (2 * (c ^ 2 + 12 * (1 + c)))
    have hu_rel : u₀ ^ 2 - (c + 1) * u₀ + 1 = 0 := by linarith
    have hp4 : u₀ ^ 4 = (3 * c ^ 2 + c + 2) * u₀ - (c ^ 2 + 2 * c) := by
      linear_combination (u₀ ^ 2 + (c + 1) * u₀ + c ^ 2 + 2 * c) * hu_rel + u₀ * hc3
    have hc4 : c ^ 4 = 3 * c := by linear_combination c * hc3
    have hc5 : c ^ 5 = 3 * c ^ 2 := by linear_combination c ^ 2 * hc3
    have hp8 : u₀ ^ 8 = (36 * c ^ 2 + 27 * c + 19) * u₀ - (9 * c ^ 2 + 28 * c + 10) := by
      calc
        u₀ ^ 8 = (u₀ ^ 4) ^ 2 := by ring
        _ = ((3 * c ^ 2 + c + 2) * u₀ - (c ^ 2 + 2 * c)) ^ 2 := by rw [hp4]
        _ = (3 * c ^ 2 + c + 2) ^ 2 * u₀ ^ 2 -
              2 * (3 * c ^ 2 + c + 2) * (c ^ 2 + 2 * c) * u₀ + (c ^ 2 + 2 * c) ^ 2 := by ring
        _ = (3 * c ^ 2 + c + 2) ^ 2 * ((c + 1) * u₀ - 1) -
              2 * (3 * c ^ 2 + c + 2) * (c ^ 2 + 2 * c) * u₀ + (c ^ 2 + 2 * c) ^ 2 := by
            rw [hu_sq]
        _ = ((9 * c ^ 4 + 6 * c ^ 3 + 13 * c ^ 2 + 4 * c + 4) * (c + 1) -
                (6 * c ^ 4 + 14 * c ^ 3 + 8 * c ^ 2 + 8 * c)) * u₀ -
              (8 * c ^ 4 + 2 * c ^ 3 + 9 * c ^ 2 + 4 * c + 4) := by ring
        _ = (13 * c ^ 3 + 36 * c ^ 2 + 27 * c - 20) * u₀ - (9 * c ^ 2 + 28 * c + 10) := by
              conv_lhs => rw [hc4, hc3]
              ring
        _ = (36 * c ^ 2 + 27 * c + 19) * u₀ - (9 * c ^ 2 + 28 * c + 10) := by rw [hc3]; ring
    have hp9 : u₀ ^ 9 = (54 * c ^ 2 + 18 * c + 117) * u₀ - (36 * c ^ 2 + 27 * c + 19) := by
      calc
        u₀ ^ 9 = u₀ ^ 8 * u₀ := by ring
        _ = (36 * c ^ 2 + 27 * c + 19) * u₀ ^ 2 - (9 * c ^ 2 + 28 * c + 10) * u₀ := by
              rw [hp8]; ring
        _ = (36 * c ^ 2 + 27 * c + 19) * ((c + 1) * u₀ - 1) -
              (9 * c ^ 2 + 28 * c + 10) * u₀ := by rw [hu_sq]
        _ = (36 * c ^ 3 + 54 * c ^ 2 + 18 * c + 9) * u₀ - (36 * c ^ 2 + 27 * c + 19) := by ring
        _ = (54 * c ^ 2 + 18 * c + 117) * u₀ - (36 * c ^ 2 + 27 * c + 19) := by rw [hc3]; ring
    have hp10 : u₀ ^ 10 = (36 * c ^ 2 + 108 * c + 260) * u₀ - (54 * c ^ 2 + 18 * c + 117) := by
      calc
        u₀ ^ 10 = u₀ ^ 9 * u₀ := by ring
        _ = (54 * c ^ 2 + 18 * c + 117) * u₀ ^ 2 - (36 * c ^ 2 + 27 * c + 19) * u₀ := by
              rw [hp9]; ring
        _ = (54 * c ^ 2 + 18 * c + 117) * ((c + 1) * u₀ - 1) -
              (36 * c ^ 2 + 27 * c + 19) * u₀ := by rw [hu_sq]
        _ = (54 * c ^ 3 + 36 * c ^ 2 + 108 * c + 98) * u₀ - (54 * c ^ 2 + 18 * c + 117) := by ring
        _ = (36 * c ^ 2 + 108 * c + 260) * u₀ - (54 * c ^ 2 + 18 * c + 117) := by rw [hc3]; ring
    have h2u : 2 * u₀ = c + 1 - s := by dsimp [u₀]; ring
    have hnum_red : 2 * (9 * u₀ ^ 10 + 10 * u₀ ^ 9 + 1) =
        18 * ((18 * c ^ 2 + 211 * c + 201) - (48 * c ^ 2 + 64 * c + 195) * s) := by
      calc
        2 * (9 * u₀ ^ 10 + 10 * u₀ ^ 9 + 1)
            = 18 * ((48 * c ^ 2 + 64 * c + 195) * (2 * u₀) -
                2 * (47 * c ^ 2 + 24 * c + 69)) := by rw [hp10, hp9]; ring
        _ = 18 * ((48 * c ^ 2 + 64 * c + 195) * (c + 1 - s) -
                2 * (47 * c ^ 2 + 24 * c + 69)) := by rw [h2u]
        _ = 18 * ((48 * c ^ 3 + 18 * c ^ 2 + 211 * c + 57) -
                (48 * c ^ 2 + 64 * c + 195) * s) := by ring
        _ = 18 * ((18 * c ^ 2 + 211 * c + 201) - (48 * c ^ 2 + 64 * c + 195) * s) := by
              rw [hc3]; ring
    have hden_red : 2 * (u₀ ^ 10 + 10 * u₀ + 9) =
        18 * ((2 * c ^ 2 + 19 * c + 9) - (2 * c ^ 2 + 6 * c + 15) * s) := by
      calc
        2 * (u₀ ^ 10 + 10 * u₀ + 9)
            = 18 * ((2 * c ^ 2 + 6 * c + 15) * (2 * u₀) -
                2 * (3 * c ^ 2 + c + 6)) := by rw [hp10]; ring
        _ = 18 * ((2 * c ^ 2 + 6 * c + 15) * (c + 1 - s) -
                2 * (3 * c ^ 2 + c + 6)) := by rw [h2u]
        _ = 18 * ((2 * c ^ 3 + 2 * c ^ 2 + 19 * c + 3) - (2 * c ^ 2 + 6 * c + 15) * s) := by ring
        _ = 18 * ((2 * c ^ 2 + 19 * c + 9) - (2 * c ^ 2 + 6 * c + 15) * s) := by rw [hc3]; ring
    have hden1 : 0 < u₀ ^ 10 + 10 * u₀ + 9 := by positivity
    have hden2 : 0 < 2 * (c ^ 2 + 12 * (1 + c)) := by positivity
    have hcross :
        ((18 * c ^ 2 + 211 * c + 201) - (48 * c ^ 2 + 64 * c + 195) * s) *
            (2 * (c ^ 2 + 12 * (1 + c))) =
          ((201 + 23 * c ^ 2 + 126 * c) - (135 + 50 * c ^ 2 + 45 * c) * s) *
            ((2 * c ^ 2 + 19 * c + 9) - (2 * c ^ 2 + 6 * c + 15) * s) := by
      have hL : ((18 * c ^ 2 + 211 * c + 201) - (48 * c ^ 2 + 64 * c + 195) * s) *
            (2 * (c ^ 2 + 12 * (1 + c))) =
          (5898 * c ^ 2 + 9996 * c + 7386) - (3078 * c ^ 2 + 6504 * c + 8520) * s := by
        linear_combination (36 * c + 854 - (96 * c + 1280) * s) * hc3
      have hR : ((201 + 23 * c ^ 2 + 126 * c) - (135 + 50 * c ^ 2 + 45 * c) * s) *
            ((2 * c ^ 2 + 19 * c + 9) - (2 * c ^ 2 + 6 * c + 15) * s) =
          (5898 * c ^ 2 + 9996 * c + 7386) - (3078 * c ^ 2 + 6504 * c + 8520) * s := by
        linear_combination
          (100 * c ^ 3 + 590 * c ^ 2 + 1816 * c + 3884 - (146 * c + 1430) * s) * hc3 +
          (135 + 50 * c ^ 2 + 45 * c) * (2 * c ^ 2 + 6 * c + 15) * hs2
      rw [hL, hR]
    have hgoal :
        (9 * u₀ ^ 10 + 10 * u₀ ^ 9 + 1) * (2 * (c ^ 2 + 12 * (1 + c))) =
          ((201 + 23 * c ^ 2 + 126 * c) - (135 + 50 * c ^ 2 + 45 * c) * s) *
            (u₀ ^ 10 + 10 * u₀ + 9) := by
      have h1 : 9 * u₀ ^ 10 + 10 * u₀ ^ 9 + 1 =
          9 * ((18 * c ^ 2 + 211 * c + 201) - (48 * c ^ 2 + 64 * c + 195) * s) := by
        linarith [hnum_red]
      have h2 : u₀ ^ 10 + 10 * u₀ + 9 =
          9 * ((2 * c ^ 2 + 19 * c + 9) - (2 * c ^ 2 + 6 * c + 15) * s) := by
        linarith [hden_red]
      rw [h1, h2]
      linear_combination 9 * hcross
    field_simp
    linarith [hgoal]

end Papers.arxiv_2504_18296
