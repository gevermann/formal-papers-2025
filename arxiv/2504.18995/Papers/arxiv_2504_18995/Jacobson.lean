/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Yan, "On the spectral identities and
   fundamental properties of one-sided Drazin inverses in Banach algebras", arXiv:2504.18995v1,
   https://arxiv.org/abs/2504.18995v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18995.IntertwiningCommon

/-!
# Jacobson's Lemma for One-Sided Regularity and One-Sided (Generalized) Drazin Invertibility

Section 3 of Kai Yan, *"On the spectral identities and fundamental properties of one-sided Drazin
inverses in Banach algebras"* (`arXiv:2504.18995`), under $a c d = d b d$ and $d b a = a c a$:
one-sided regularity, ($\pi$- and strong $\pi$-)regularity, Drazin/group inverses, generalized
Drazin inverses (with Erratum 3 $2 \times 2$ counterexample and repaired converse), $a = d$,
$b = c$ specialization, one-sided spectra, Question 3.10, and Proposition 3.11.
-/

public section

namespace Papers.arxiv_2504_18995

open GeneralizedInverse GeneralizedDrazin

section StandingIntertwining
variable {R : Type*} [Ring R]

private lemma jac_Pu {a b c d : R} (hdba : d * b * a = a * c * a) :
    (b * a * c) * (1 - a * c) = (1 - b * d) * (b * a * c) := by
  have h : (b * a * c) * (1 - a * c) = b * a * c - b * (a * c * a) * c := by noncomm_ring
  rw [h, ← hdba]; noncomm_ring
private lemma jac_Qu {a b c d : R} (hacd : a * c * d = d * b * d) :
    (1 - a * c) * d = d * (1 - b * d) := by rw [sub_mul, one_mul, hacd]; noncomm_ring
private lemma jac_PSu {a b c d : R} (hdba : d * b * a = a * c * a) :
    (b * a * c) * (1 + a * c) = (1 + b * d) * (b * a * c) := by
  have h : (b * a * c) * (1 + a * c) = b * a * c + b * (a * c * a) * c := by noncomm_ring
  rw [h, ← hdba]; noncomm_ring
private lemma jac_SuQ {a b c d : R} (hacd : a * c * d = d * b * d) :
    (1 + a * c) * d = d * (1 + b * d) := by rw [add_mul, one_mul, hacd]; noncomm_ring
private lemma jac_Su_l {a b c d : R} (hdba : d * b * a = a * c * a) :
    (1 + a * c) * (1 - a * c) = 1 - d * (b * a * c) := by
  have h : (1 + a * c) * (1 - a * c) = 1 - (a * c * a) * c := by noncomm_ring
  rw [h, ← hdba]; noncomm_ring
private lemma jac_Su_r {a b c d : R} (hdba : d * b * a = a * c * a) :
    (1 - a * c) * (1 + a * c) = 1 - d * (b * a * c) := by
  have h : (1 - a * c) * (1 + a * c) = 1 - (a * c * a) * c := by noncomm_ring
  rw [h, ← hdba]; noncomm_ring
private lemma jac_Sv_l {a b c d : R} (hacd : a * c * d = d * b * d) :
    (1 + b * d) * (1 - b * d) = 1 - (b * a * c) * d := by
  have h : (1 + b * d) * (1 - b * d) = 1 - b * (d * b * d) := by noncomm_ring
  rw [h, ← hacd]; noncomm_ring
private lemma jac_Sv_r {a b c d : R} (hacd : a * c * d = d * b * d) :
    (1 - b * d) * (1 + b * d) = 1 - (b * a * c) * d := by
  have h : (1 - b * d) * (1 + b * d) = 1 - b * (d * b * d) := by noncomm_ring
  rw [h, ← hacd]; noncomm_ring
private lemma jac_comm_add {x : R} (z : R) (hz : Commute (1 - x) z) : Commute (1 + x) z := by
  change (1 + x) * z = z * (1 + x)
  rw [show (1 + x) * z = 2 * z - (1 - x) * z by noncomm_ring, hz.eq]; noncomm_ring
private lemma jac_QP_eq {a b c d : R} (hdba : d * b * a = a * c * a) :
    d * (b * a * c) = (a * c) ^ 2 := by
  rw [← mul_assoc, ← mul_assoc d b a, hdba, sq, mul_assoc]
private lemma jac_PQ_eq {a b c d : R} (hacd : a * c * d = d * b * d) :
    (b * a * c) * d = (b * d) ^ 2 := by
  have h : (b * a * c) * d = b * (a * c * d) := by noncomm_ring
  rw [h, hacd]; noncomm_ring
end StandingIntertwining

/-! ### 1. Jacobson's lemma for one-sided regularity -/

section OneSidedRegularity
variable {R : Type*} [Ring R]

/-- Forward witness for Jacobson's lemma on left regularity. -/
theorem isLeftRegularElem_one_sub_mul_witness {a b c d x : R} (hacd : a * c * d = d * b * d)
    (hdba : d * b * a = a * c * a) (hx : x * (1 - a * c) ^ 2 = 1 - a * c) :
    (1 + b * d + b * a * c * x * d) * (1 - b * d) ^ 2 = 1 - b * d :=
  intertwining_leftRegular_witness (jac_Pu hdba) (jac_Qu hacd) (jac_Sv_l hacd) hx
/-- Converse witness for Jacobson's lemma on left regularity. -/
theorem isLeftRegularElem_one_sub_mul_witness_symm {a b c d y : R} (hacd : a * c * d = d * b * d)
    (hdba : d * b * a = a * c * a) (hy : y * (1 - b * d) ^ 2 = 1 - b * d) :
    (1 + a * c + d * y * b * a * c) * (1 - a * c) ^ 2 = 1 - a * c := by
  simpa only [mul_assoc] using
    intertwining_leftRegular_witness (jac_Qu hacd).symm (jac_Pu hdba).symm (jac_Su_l hdba) hy
/-- Jacobson's lemma for left regularity under $a c d = d b d$ and $d b a = a c a$. -/
theorem isLeftRegularElem_one_sub_mul_iff {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsLeftRegularElem (1 - a * c) ↔ IsLeftRegularElem (1 - b * d) := by
  simp only [isLeftRegularElem_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨_, isLeftRegularElem_one_sub_mul_witness hacd hdba hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, isLeftRegularElem_one_sub_mul_witness_symm hacd hdba hy⟩⟩
/-- Forward witness for Jacobson's lemma on right regularity. -/
theorem isRightRegularElem_one_sub_mul_witness {a b c d x : R} (hacd : a * c * d = d * b * d)
    (hdba : d * b * a = a * c * a) (hx : (1 - a * c) ^ 2 * x = 1 - a * c) :
    (1 - b * d) ^ 2 * (1 + b * d + b * a * c * x * d) = 1 - b * d :=
  intertwining_rightRegular_witness (jac_Pu hdba) (jac_Qu hacd) (jac_Sv_r hacd) hx
/-- Converse witness for Jacobson's lemma on right regularity. -/
theorem isRightRegularElem_one_sub_mul_witness_symm {a b c d y : R} (hacd : a * c * d = d * b * d)
    (hdba : d * b * a = a * c * a) (hy : (1 - b * d) ^ 2 * y = 1 - b * d) :
    (1 - a * c) ^ 2 * (1 + a * c + d * y * b * a * c) = 1 - a * c := by
  simpa only [mul_assoc] using
    intertwining_rightRegular_witness (jac_Qu hacd).symm (jac_Pu hdba).symm (jac_Su_r hdba) hy
/-- Jacobson's lemma for right regularity under $a c d = d b d$ and $d b a = a c a$. -/
theorem isRightRegularElem_one_sub_mul_iff {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsRightRegularElem (1 - a * c) ↔ IsRightRegularElem (1 - b * d) := by
  simp only [isRightRegularElem_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨_, isRightRegularElem_one_sub_mul_witness hacd hdba hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, isRightRegularElem_one_sub_mul_witness_symm hacd hdba hy⟩⟩
/-- Classical Jacobson's lemma for left regularity of $1 - a c$ and $1 - c a$. -/
theorem isLeftRegularElem_one_sub_mul_comm (a c : R) :
    IsLeftRegularElem (1 - a * c) ↔ IsLeftRegularElem (1 - c * a) :=
  isLeftRegularElem_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for right regularity of $1 - a c$ and $1 - c a$. -/
theorem isRightRegularElem_one_sub_mul_comm (a c : R) :
    IsRightRegularElem (1 - a * c) ↔ IsRightRegularElem (1 - c * a) :=
  isRightRegularElem_one_sub_mul_iff rfl rfl
end OneSidedRegularity

/-! ### 2. Jacobson's lemma for one-sided $\pi$-regularity and strong $\pi$-regularity -/

section OneSidedPiRegularity
variable {R : Type*} [Ring R]

private lemma mul_choose_neg_one_pow_comm (n i : ℕ) (x : R) :
    x * ((n.choose (i + 1) : R) * (-1 : R) ^ i) = (n.choose (i + 1) : R) * (-1 : R) ^ i * x :=
  ((Nat.cast_commute (n.choose (i + 1)) x).mul_left
    ((Commute.neg_one_left x).pow_left i)).symm.eq
private lemma one_sub_pow_eq_one_sub_sum (x : R) (n : ℕ) :
    (1 - x) ^ n =
      1 - ∑ i ∈ Finset.range n, (n.choose (i + 1) : R) * (-1 : R) ^ i * x ^ (i + 1) := by
  rw [sub_eq_add_neg, add_comm (1 : R) (-x), (Commute.one_right (-x)).add_pow n,
    Finset.sum_range_succ']
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one]
  rw [add_comm _ (1 : R), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hneg : (-x) ^ (i + 1) = -((-1 : R) ^ i * x ^ (i + 1)) := by
    rw [neg_pow, pow_succ', mul_assoc, neg_one_mul]
  rw [hneg, neg_mul, (Nat.cast_commute (n.choose (i + 1)) _).symm.eq, ← mul_assoc]
private lemma pow_mul_intertwine {a b c d : R} (hacd : a * c * d = d * b * d) :
    ∀ k : ℕ, (a * c) ^ k * d = d * (b * d) ^ k
  | 0 => by simp
  | k + 1 => by
    calc _ = ((a * c) ^ k * d) * (b * d) := by
          rw [pow_succ, mul_assoc, hacd]; simp only [mul_assoc]
      _ = _ := by rw [pow_mul_intertwine hacd k, mul_assoc, ← pow_succ]
private lemma mul_pow_intertwine_dba {a b c d : R} (hdba : d * b * a = a * c * a) :
    ∀ i : ℕ, d * (b * d) ^ i * b * a = a * c * (a * c) ^ i * a
  | 0 => by simpa using hdba
  | i + 1 => by
    calc _ = (d * b) * (d * (b * d) ^ i * b * a) := by rw [pow_succ']; simp only [mul_assoc]
      _ = (d * b * a) * c * (a * c) ^ i * a := by
          rw [mul_pow_intertwine_dba hdba i]; simp only [mul_assoc]
      _ = _ := by rw [hdba, pow_succ']; simp only [mul_assoc]
private lemma mul_pow_succ_of_mul_pow_succ {u x : R} {n : ℕ} (hx : x * u ^ (n + 1) = u ^ n) :
    ∀ m : ℕ, x ^ m * u ^ (n + m) = u ^ n
  | 0 => by simp
  | m + 1 => by
    calc _ = x * (x ^ m * u ^ (n + m)) * u := by
          rw [pow_succ', ← Nat.add_assoc, pow_succ]; simp only [mul_assoc]
      _ = _ := by rw [mul_pow_succ_of_mul_pow_succ hx m, mul_assoc, ← pow_succ, hx]
private lemma pow_succ_mul_of_pow_succ_mul {u y : R} {n : ℕ} (hy : u ^ (n + 1) * y = u ^ n) :
    ∀ m : ℕ, u ^ (n + m) * y ^ m = u ^ n
  | 0 => by simp
  | m + 1 => by
    calc _ = u * (u ^ (n + m) * y ^ m) * y := by
          rw [← Nat.add_assoc, pow_succ', pow_succ]; simp only [mul_assoc]
      _ = _ := by rw [pow_succ_mul_of_pow_succ_mul hy m, ← pow_succ', hy]
private lemma isLeftPiRegularElem_iff_exists_isLeftRegularElem_pow {u : R} :
    IsLeftPiRegularElem u ↔ ∃ n : ℕ, 1 ≤ n ∧ IsLeftRegularElem (u ^ n) := by
  simp only [isLeftPiRegularElem_iff, isLeftRegularElem_iff]
  refine ⟨fun ⟨x, n, hn, hx⟩ ↦ ⟨n, hn, x ^ n, ?_⟩,
    fun ⟨n, hn, y, hy⟩ ↦ ⟨y * u ^ (n - 1), n, hn, ?_⟩⟩
  · rw [sq, ← pow_add]; exact mul_pow_succ_of_mul_pow_succ hx n
  · rw [mul_assoc, ← pow_add, show (n - 1) + (n + 1) = n + n by omega, pow_add, ← sq]; exact hy
private lemma isRightPiRegularElem_iff_exists_isRightRegularElem_pow {u : R} :
    IsRightPiRegularElem u ↔ ∃ n : ℕ, 1 ≤ n ∧ IsRightRegularElem (u ^ n) := by
  simp only [isRightPiRegularElem_iff, isRightRegularElem_iff]
  refine ⟨fun ⟨y, n, hn, hy⟩ ↦ ⟨n, hn, y ^ n, ?_⟩,
    fun ⟨n, hn, y, hy⟩ ↦ ⟨u ^ (n - 1) * y, n, hn, ?_⟩⟩
  · rw [sq, ← pow_add]; exact pow_succ_mul_of_pow_succ_mul hy n
  · rw [← mul_assoc, ← pow_add, show (n + 1) + (n - 1) = n + n by omega, pow_add, ← sq]; exact hy
private lemma pi_term_ac {s a c : R} (hs : a * s = s * a) (i : ℕ) :
    a * (s * c * (a * c) ^ i) = s * (a * c) ^ (i + 1) := by
  rw [← mul_assoc, ← mul_assoc, hs, mul_assoc s a c, mul_assoc s (a * c), ← pow_succ']
private lemma piRegular_pow_reduction {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) (n : ℕ) :
    ∃ b_n c_n : R, (1 - a * c) ^ n = 1 - a * c_n ∧ (1 - b * d) ^ n = 1 - b_n * d ∧
      a * c_n * d = d * b_n * d ∧ d * b_n * a = a * c_n * a := by
  let b_n : R := ∑ i ∈ Finset.range n, (n.choose (i + 1) : R) * (-1 : R) ^ i * (b * d) ^ i * b
  let c_n : R := ∑ i ∈ Finset.range n, (n.choose (i + 1) : R) * (-1 : R) ^ i * c * (a * c) ^ i
  have hbd (i : ℕ) : (n.choose (i + 1) : R) * (-1 : R) ^ i * (b * d) ^ i * b * d =
      (n.choose (i + 1) : R) * (-1 : R) ^ i * (b * d) ^ (i + 1) := by
    simp only [mul_assoc, ← pow_succ]
  refine ⟨b_n, c_n, ?_, ?_, ?_, ?_⟩
  · rw [one_sub_pow_eq_one_sub_sum]; congr 1; simp only [c_n, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (pi_term_ac (mul_choose_neg_one_pow_comm n i a) i).symm
  · rw [one_sub_pow_eq_one_sub_sum]; congr 1; simp only [b_n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (hbd i).symm
  · simp only [c_n, b_n, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc _ = ((n.choose (i + 1) : R) * (-1 : R) ^ i) * ((a * c) ^ (i + 1) * d) := by
          rw [pi_term_ac (mul_choose_neg_one_pow_comm n i a) i, mul_assoc]
      _ = _ := by
          rw [pow_mul_intertwine hacd (i + 1), ← mul_assoc, ← mul_choose_neg_one_pow_comm n i d,
            mul_assoc, ← hbd i]; simp only [mul_assoc]
  · simp only [b_n, c_n, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc _ = (d * ((n.choose (i + 1) : R) * (-1 : R) ^ i)) * ((b * d) ^ i * b * a) := by
          simp only [mul_assoc]
      _ = ((n.choose (i + 1) : R) * (-1 : R) ^ i) * (a * c * (a * c) ^ i * a) := by
          rw [mul_choose_neg_one_pow_comm n i d, ← mul_pow_intertwine_dba hdba i]
          simp only [mul_assoc]
      _ = _ := by
          rw [pi_term_ac (mul_choose_neg_one_pow_comm n i a) i, pow_succ']; simp only [mul_assoc]

/-- Jacobson's lemma for left $\pi$-regularity under $a c d = d b d$ and $d b a = a c a$. -/
theorem isLeftPiRegularElem_one_sub_mul_iff {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsLeftPiRegularElem (1 - a * c) ↔ IsLeftPiRegularElem (1 - b * d) := by
  simp only [isLeftPiRegularElem_iff_exists_isLeftRegularElem_pow]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨_, _, ha_eq, hb_eq, hacd_n, hdba_n⟩ := piRegular_pow_reduction hacd hdba n
  rw [ha_eq, hb_eq]; exact isLeftRegularElem_one_sub_mul_iff hacd_n hdba_n
/-- Jacobson's lemma for right $\pi$-regularity under $a c d = d b d$ and $d b a = a c a$. -/
theorem isRightPiRegularElem_one_sub_mul_iff {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsRightPiRegularElem (1 - a * c) ↔ IsRightPiRegularElem (1 - b * d) := by
  simp only [isRightPiRegularElem_iff_exists_isRightRegularElem_pow]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  obtain ⟨_, _, ha_eq, hb_eq, hacd_n, hdba_n⟩ := piRegular_pow_reduction hacd hdba n
  rw [ha_eq, hb_eq]; exact isRightRegularElem_one_sub_mul_iff hacd_n hdba_n
/-- Forward witness for Jacobson's lemma on left strong $\pi$-regularity. -/
theorem isLeftStronglyPiRegularElem_one_sub_mul_witness {a b c d x : R} {p : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hx1 : (1 - a * c) * x * (1 - a * c) = x * (1 - a * c) ^ 2)
    (hx2 : x * (1 - a * c) ^ (p + 1) = (1 - a * c) ^ p) :
    (1 - b * d) * (1 + b * d + b * a * c * x * d) * (1 - b * d) =
      (1 + b * d + b * a * c * x * d) * (1 - b * d) ^ 2 ∧
    (1 + b * d + b * a * c * x * d) * (1 - b * d) ^ (p + 1) = (1 - b * d) ^ p :=
  intertwining_leftStronglyPiRegular_witness (jac_Pu hdba) (jac_Qu hacd)
    (jac_Sv_l hacd) (jac_Sv_r hacd) hx1 hx2
/-- Converse witness for Jacobson's lemma on left strong $\pi$-regularity. -/
theorem isLeftStronglyPiRegularElem_one_sub_mul_witness_symm {a b c d y : R} {p : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hy1 : (1 - b * d) * y * (1 - b * d) = y * (1 - b * d) ^ 2)
    (hy2 : y * (1 - b * d) ^ (p + 1) = (1 - b * d) ^ p) :
    (1 - a * c) * (1 + a * c + d * y * b * a * c) * (1 - a * c) =
      (1 + a * c + d * y * b * a * c) * (1 - a * c) ^ 2 ∧
    (1 + a * c + d * y * b * a * c) * (1 - a * c) ^ (p + 1) = (1 - a * c) ^ p := by
  simpa only [mul_assoc] using
    intertwining_leftStronglyPiRegular_witness (jac_Qu hacd).symm (jac_Pu hdba).symm
      (jac_Su_l hdba) (jac_Su_r hdba) hy1 hy2
/-- Jacobson's lemma for left strong $\pi$-regularity under $a c d = d b d$ and $d b a = a c a$. -/
theorem isLeftStronglyPiRegularElem_one_sub_mul_iff {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsLeftStronglyPiRegularElem (1 - a * c) ↔ IsLeftStronglyPiRegularElem (1 - b * d) := by
  simp only [isLeftStronglyPiRegularElem_iff]
  exact ⟨fun ⟨_, p, h1, h2⟩ ↦
      ⟨_, p, isLeftStronglyPiRegularElem_one_sub_mul_witness hacd hdba h1 h2⟩,
    fun ⟨_, p, h1, h2⟩ ↦
      ⟨_, p, isLeftStronglyPiRegularElem_one_sub_mul_witness_symm hacd hdba h1 h2⟩⟩
/-- Forward witness for Jacobson's lemma on right strong $\pi$-regularity. -/
theorem isRightStronglyPiRegularElem_one_sub_mul_witness {a b c d x : R} {q : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hx1 : (1 - a * c) * x * (1 - a * c) = (1 - a * c) ^ 2 * x)
    (hx2 : (1 - a * c) ^ (q + 1) * x = (1 - a * c) ^ q) :
    (1 - b * d) * (1 + b * d + b * a * c * x * d) * (1 - b * d) =
      (1 - b * d) ^ 2 * (1 + b * d + b * a * c * x * d) ∧
    (1 - b * d) ^ (q + 1) * (1 + b * d + b * a * c * x * d) = (1 - b * d) ^ q :=
  intertwining_rightStronglyPiRegular_witness (jac_Pu hdba) (jac_Qu hacd)
    (jac_Sv_l hacd) (jac_Sv_r hacd) hx1 hx2
/-- Converse witness for Jacobson's lemma on right strong $\pi$-regularity. -/
theorem isRightStronglyPiRegularElem_one_sub_mul_witness_symm {a b c d y : R} {q : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hy1 : (1 - b * d) * y * (1 - b * d) = (1 - b * d) ^ 2 * y)
    (hy2 : (1 - b * d) ^ (q + 1) * y = (1 - b * d) ^ q) :
    (1 - a * c) * (1 + a * c + d * y * b * a * c) * (1 - a * c) =
      (1 - a * c) ^ 2 * (1 + a * c + d * y * b * a * c) ∧
    (1 - a * c) ^ (q + 1) * (1 + a * c + d * y * b * a * c) = (1 - a * c) ^ q := by
  simpa only [mul_assoc] using
    intertwining_rightStronglyPiRegular_witness (jac_Qu hacd).symm (jac_Pu hdba).symm
      (jac_Su_l hdba) (jac_Su_r hdba) hy1 hy2
/-- Jacobson's lemma for right strong $\pi$-regularity under $a c d = d b d$ and $d b a = a c a$. -/
theorem isRightStronglyPiRegularElem_one_sub_mul_iff {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsRightStronglyPiRegularElem (1 - a * c) ↔ IsRightStronglyPiRegularElem (1 - b * d) := by
  simp only [isRightStronglyPiRegularElem_iff]
  exact ⟨fun ⟨_, q, h1, h2⟩ ↦
      ⟨_, q, isRightStronglyPiRegularElem_one_sub_mul_witness hacd hdba h1 h2⟩,
    fun ⟨_, q, h1, h2⟩ ↦
      ⟨_, q, isRightStronglyPiRegularElem_one_sub_mul_witness_symm hacd hdba h1 h2⟩⟩
/-- Classical Jacobson's lemma for left $\pi$-regularity of $1 - a c$ and $1 - c a$. -/
theorem isLeftPiRegularElem_one_sub_mul_comm (a c : R) :
    IsLeftPiRegularElem (1 - a * c) ↔ IsLeftPiRegularElem (1 - c * a) :=
  isLeftPiRegularElem_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for right $\pi$-regularity of $1 - a c$ and $1 - c a$. -/
theorem isRightPiRegularElem_one_sub_mul_comm (a c : R) :
    IsRightPiRegularElem (1 - a * c) ↔ IsRightPiRegularElem (1 - c * a) :=
  isRightPiRegularElem_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for left strong $\pi$-regularity of $1 - a c$ and $1 - c a$. -/
theorem isLeftStronglyPiRegularElem_one_sub_mul_comm (a c : R) :
    IsLeftStronglyPiRegularElem (1 - a * c) ↔ IsLeftStronglyPiRegularElem (1 - c * a) :=
  isLeftStronglyPiRegularElem_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for right strong $\pi$-regularity of $1 - a c$ and $1 - c a$. -/
theorem isRightStronglyPiRegularElem_one_sub_mul_comm (a c : R) :
    IsRightStronglyPiRegularElem (1 - a * c) ↔ IsRightStronglyPiRegularElem (1 - c * a) :=
  isRightStronglyPiRegularElem_one_sub_mul_iff rfl rfl
end OneSidedPiRegularity

/-! ### 3. Jacobson's lemma for one-sided Drazin and group inverses -/

section OneSidedDrazinAndGroup
variable {R : Type*} [Ring R]

/-- Forward witness for Jacobson's lemma on left Drazin inverses of index $k$. -/
theorem isLeftDrazinInverseOf_one_sub_mul_witness {a b c d x : R} {k : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hx : IsLeftDrazinInverseOf (1 - a * c) x k) :
    let p := 1 - x * (1 - a * c)
    let r := ∑ j ∈ Finset.range k, (1 - (a * c) ^ 2) ^ j
    IsLeftDrazinInverseOf (1 - b * d)
      ((1 - b * a * c * p * r * d) * (1 + b * d) + b * a * c * x * d) k := by
  intro p r
  rw [show r = ∑ j ∈ Finset.range k, (1 - d * (b * a * c)) ^ j by simp [r, jac_QP_eq hdba]]
  exact intertwining_leftDrazin_witness (jac_Pu hdba) (jac_Qu hacd) (jac_PSu hdba) (jac_SuQ hacd)
    (jac_Su_l hdba) (jac_Sv_l hacd) (jac_Sv_r hacd) jac_comm_add hx
/-- Converse witness for Jacobson's lemma on left Drazin inverses of index $k$. -/
theorem isLeftDrazinInverseOf_one_sub_mul_witness_symm {a b c d y : R} {k : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hy : IsLeftDrazinInverseOf (1 - b * d) y k) :
    let p' := 1 - y * (1 - b * d)
    let r' := ∑ j ∈ Finset.range k, (1 - (b * d) ^ 2) ^ j
    IsLeftDrazinInverseOf (1 - a * c)
      ((1 - d * p' * r' * b * a * c) * (1 + a * c) + d * y * b * a * c) k := by
  intro p' r'
  rw [show r' = ∑ j ∈ Finset.range k, (1 - (b * a * c) * d) ^ j by simp [r', jac_PQ_eq hacd]]
  simpa only [mul_assoc] using
    intertwining_leftDrazin_witness (jac_Qu hacd).symm (jac_Pu hdba).symm (jac_SuQ hacd).symm
      (jac_PSu hdba).symm (jac_Sv_l hacd) (jac_Su_l hdba) (jac_Su_r hdba) jac_comm_add hy
/-- Forward witness for Jacobson's lemma on right Drazin inverses of index $k$. -/
theorem isRightDrazinInverseOf_one_sub_mul_witness {a b c d x : R} {k : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hx : IsRightDrazinInverseOf (1 - a * c) x k) :
    let p := 1 - (1 - a * c) * x
    let r := ∑ j ∈ Finset.range k, (1 - (a * c) ^ 2) ^ j
    IsRightDrazinInverseOf (1 - b * d)
      ((1 - b * a * c * p * r * d) * (1 + b * d) + b * a * c * x * d) k := by
  intro p r
  rw [show r = ∑ j ∈ Finset.range k, (1 - d * (b * a * c)) ^ j by simp [r, jac_QP_eq hdba]]
  exact intertwining_rightDrazin_witness (jac_Pu hdba) (jac_Qu hacd) (jac_PSu hdba) (jac_SuQ hacd)
    (jac_Su_r hdba) (jac_Sv_l hacd) (jac_Sv_r hacd) jac_comm_add hx
/-- Converse witness for Jacobson's lemma on right Drazin inverses of index $k$. -/
theorem isRightDrazinInverseOf_one_sub_mul_witness_symm {a b c d y : R} {k : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hy : IsRightDrazinInverseOf (1 - b * d) y k) :
    let p' := 1 - (1 - b * d) * y
    let r' := ∑ j ∈ Finset.range k, (1 - (b * d) ^ 2) ^ j
    IsRightDrazinInverseOf (1 - a * c)
      ((1 - d * p' * r' * b * a * c) * (1 + a * c) + d * y * b * a * c) k := by
  intro p' r'
  rw [show r' = ∑ j ∈ Finset.range k, (1 - (b * a * c) * d) ^ j by simp [r', jac_PQ_eq hacd]]
  simpa only [mul_assoc] using
    intertwining_rightDrazin_witness (jac_Qu hacd).symm (jac_Pu hdba).symm (jac_SuQ hacd).symm
      (jac_PSu hdba).symm (jac_Sv_r hacd) (jac_Su_l hdba) (jac_Su_r hdba) jac_comm_add hy
/-- Fixed-index equivalence for left Drazin invertibility. -/
theorem exists_isLeftDrazinInverseOf_one_sub_mul_iff {a b c d : R} {k : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    (∃ x : R, IsLeftDrazinInverseOf (1 - a * c) x k) ↔
      (∃ y : R, IsLeftDrazinInverseOf (1 - b * d) y k) :=
  ⟨fun ⟨_, hx⟩ ↦ ⟨_, isLeftDrazinInverseOf_one_sub_mul_witness hacd hdba hx⟩,
   fun ⟨_, hy⟩ ↦ ⟨_, isLeftDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy⟩⟩
/-- Fixed-index equivalence for right Drazin invertibility. -/
theorem exists_isRightDrazinInverseOf_one_sub_mul_iff {a b c d : R} {k : ℕ}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    (∃ x : R, IsRightDrazinInverseOf (1 - a * c) x k) ↔
      (∃ y : R, IsRightDrazinInverseOf (1 - b * d) y k) :=
  ⟨fun ⟨_, hx⟩ ↦ ⟨_, isRightDrazinInverseOf_one_sub_mul_witness hacd hdba hx⟩,
   fun ⟨_, hy⟩ ↦ ⟨_, isRightDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy⟩⟩
/-- Jacobson's lemma for left Drazin invertibility under $a c d = d b d$ and $d b a = a c a$. -/
theorem isLeftDrazinInvertible_one_sub_mul_iff {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsLeftDrazinInvertible (1 - a * c) ↔ IsLeftDrazinInvertible (1 - b * d) := by
  simp only [isLeftDrazinInvertible_iff]
  exact ⟨fun ⟨_, k, hx⟩ ↦ ⟨_, k, isLeftDrazinInverseOf_one_sub_mul_witness hacd hdba hx⟩,
    fun ⟨_, k, hy⟩ ↦ ⟨_, k, isLeftDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy⟩⟩
/-- Jacobson's lemma for right Drazin invertibility under $a c d = d b d$ and $d b a = a c a$. -/
theorem isRightDrazinInvertible_one_sub_mul_iff {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsRightDrazinInvertible (1 - a * c) ↔ IsRightDrazinInvertible (1 - b * d) := by
  simp only [isRightDrazinInvertible_iff]
  exact ⟨fun ⟨_, k, hx⟩ ↦ ⟨_, k, isRightDrazinInverseOf_one_sub_mul_witness hacd hdba hx⟩,
    fun ⟨_, k, hy⟩ ↦ ⟨_, k, isRightDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy⟩⟩
/-- Equality of left Drazin indices under $a c d = d b d$ and $d b a = a c a$. -/
theorem leftDrazinIndex_one_sub_mul_eq {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    leftDrazinIndex (1 - a * c) = leftDrazinIndex (1 - b * d) := by
  by_cases ha : IsLeftDrazinInvertible (1 - a * c)
  · have hb := (isLeftDrazinInvertible_one_sub_mul_iff hacd hdba).mp ha
    obtain ⟨_, hx⟩ := ha.exists_isLeftDrazinInverseOf_leftDrazinIndex
    obtain ⟨_, hy⟩ := hb.exists_isLeftDrazinInverseOf_leftDrazinIndex
    exact le_antisymm
      (isLeftDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy).leftDrazinIndex_le
      (isLeftDrazinInverseOf_one_sub_mul_witness hacd hdba hx).leftDrazinIndex_le
  · rw [leftDrazinIndex_eq_zero_of_not_isLeftDrazinInvertible ha,
      leftDrazinIndex_eq_zero_of_not_isLeftDrazinInvertible
        (mt (isLeftDrazinInvertible_one_sub_mul_iff hacd hdba).mpr ha)]
/-- Equality of right Drazin indices under $a c d = d b d$ and $d b a = a c a$. -/
theorem rightDrazinIndex_one_sub_mul_eq {a b c d : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    rightDrazinIndex (1 - a * c) = rightDrazinIndex (1 - b * d) := by
  by_cases ha : IsRightDrazinInvertible (1 - a * c)
  · have hb := (isRightDrazinInvertible_one_sub_mul_iff hacd hdba).mp ha
    obtain ⟨_, hx⟩ := ha.exists_isRightDrazinInverseOf_rightDrazinIndex
    obtain ⟨_, hy⟩ := hb.exists_isRightDrazinInverseOf_rightDrazinIndex
    exact le_antisymm
      (isRightDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy).rightDrazinIndex_le
      (isRightDrazinInverseOf_one_sub_mul_witness hacd hdba hx).rightDrazinIndex_le
  · rw [rightDrazinIndex_eq_zero_of_not_isRightDrazinInvertible ha,
      rightDrazinIndex_eq_zero_of_not_isRightDrazinInvertible
        (mt (isRightDrazinInvertible_one_sub_mul_iff hacd hdba).mpr ha)]
/-- Forward witness for Jacobson's lemma on left group inverses. -/
theorem isLeftGroupInverse_one_sub_mul_witness {a b c d x : R} (hacd : a * c * d = d * b * d)
    (hdba : d * b * a = a * c * a) (hx : IsLeftDrazinInverseOf (1 - a * c) x 1) :
    let p := 1 - x * (1 - a * c)
    IsLeftDrazinInverseOf (1 - b * d)
      ((1 - b * a * c * p * d) * (1 + b * d) + b * a * c * x * d) 1 := by
  simpa using isLeftDrazinInverseOf_one_sub_mul_witness hacd hdba hx
/-- Converse witness for Jacobson's lemma on left group inverses. -/
theorem isLeftGroupInverse_one_sub_mul_witness_symm {a b c d y : R} (hacd : a * c * d = d * b * d)
    (hdba : d * b * a = a * c * a) (hy : IsLeftDrazinInverseOf (1 - b * d) y 1) :
    let p' := 1 - y * (1 - b * d)
    IsLeftDrazinInverseOf (1 - a * c)
      ((1 - d * p' * b * a * c) * (1 + a * c) + d * y * b * a * c) 1 := by
  simpa using isLeftDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy
/-- Forward witness for Jacobson's lemma on right group inverses. -/
theorem isRightGroupInverse_one_sub_mul_witness {a b c d x : R} (hacd : a * c * d = d * b * d)
    (hdba : d * b * a = a * c * a) (hx : IsRightDrazinInverseOf (1 - a * c) x 1) :
    let p := 1 - (1 - a * c) * x
    IsRightDrazinInverseOf (1 - b * d)
      ((1 - b * a * c * p * d) * (1 + b * d) + b * a * c * x * d) 1 := by
  simpa using isRightDrazinInverseOf_one_sub_mul_witness hacd hdba hx
/-- Converse witness for Jacobson's lemma on right group inverses. -/
theorem isRightGroupInverse_one_sub_mul_witness_symm {a b c d y : R}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hy : IsRightDrazinInverseOf (1 - b * d) y 1) :
    let p' := 1 - (1 - b * d) * y
    IsRightDrazinInverseOf (1 - a * c)
      ((1 - d * p' * b * a * c) * (1 + a * c) + d * y * b * a * c) 1 := by
  simpa using isRightDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy
/-- Jacobson's lemma for left group invertibility under $a c d = d b d$ and $d b a = a c a$. -/
theorem isLeftGroupInvertible_one_sub_mul_iff {a b c d : R} (hacd : a * c * d = d * b * d)
    (hdba : d * b * a = a * c * a) :
    IsLeftGroupInvertible (1 - a * c) ↔ IsLeftGroupInvertible (1 - b * d) := by
  simp only [isLeftGroupInvertible_iff]
  exact exists_isLeftDrazinInverseOf_one_sub_mul_iff hacd hdba
/-- Jacobson's lemma for right group invertibility under $a c d = d b d$ and $d b a = a c a$. -/
theorem isRightGroupInvertible_one_sub_mul_iff {a b c d : R} (hacd : a * c * d = d * b * d)
    (hdba : d * b * a = a * c * a) :
    IsRightGroupInvertible (1 - a * c) ↔ IsRightGroupInvertible (1 - b * d) := by
  simp only [isRightGroupInvertible_iff]
  exact exists_isRightDrazinInverseOf_one_sub_mul_iff hacd hdba
end OneSidedDrazinAndGroup

/-! ### 4. Jacobson's lemma for one-sided generalized Drazin inverses and Erratum 3 -/

section OneSidedGeneralizedDrazin
variable {A : Type*} [NormedRing A] [CompleteSpace A]

/-- Invertibility of $1 - (1 - x (1 - a c)) (1 - a c) (1 + a c)$ for $x$ left g-Drazin inverse. -/
theorem isUnit_one_sub_defect_one_sub_mul_left {a c x : A}
    (hx : IsLeftGeneralizedDrazinInverseOf (1 - a * c) x) :
    IsUnit (1 - (1 - x * (1 - a * c)) * (1 - a * c) * (1 + a * c)) :=
  isUnit_one_sub_defect_mul_left jac_comm_add hx
/-- Invertibility of $1 - (1 - (1 - a c) x) (1 - a c) (1 + a c)$ for $x$ right g-Drazin inverse. -/
theorem isUnit_one_sub_defect_one_sub_mul_right {a c x : A}
    (hx : IsRightGeneralizedDrazinInverseOf (1 - a * c) x) :
    IsUnit (1 - (1 - (1 - a * c) * x) * (1 - a * c) * (1 + a * c)) :=
  isUnit_one_sub_defect_mul_right jac_comm_add hx
/-- Forward witness for Jacobson's lemma on left generalized Drazin inverses. -/
theorem isLeftGeneralizedDrazinInverseOf_one_sub_mul_witness {a b c d x : A}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hx : IsLeftGeneralizedDrazinInverseOf (1 - a * c) x) :
    let p := 1 - x * (1 - a * c)
    let wInv := Ring.inverse (1 - p * (1 - a * c) * (1 + a * c))
    IsLeftGeneralizedDrazinInverseOf (1 - b * d)
      ((1 - b * a * c * p * wInv * d) * (1 + b * d) + b * a * c * x * d) :=
  intertwining_leftGeneralizedDrazin_witness (jac_Pu hdba) (jac_Qu hacd) (jac_PSu hdba)
    (jac_SuQ hacd) (jac_Su_l hdba) (jac_Sv_l hacd) jac_comm_add hx
/-- Forward witness for Jacobson's lemma on right generalized Drazin inverses. -/
theorem isRightGeneralizedDrazinInverseOf_one_sub_mul_witness {a b c d x : A}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hx : IsRightGeneralizedDrazinInverseOf (1 - a * c) x) :
    let p := 1 - (1 - a * c) * x
    let wInv := Ring.inverse (1 - p * (1 - a * c) * (1 + a * c))
    IsRightGeneralizedDrazinInverseOf (1 - b * d)
      ((1 - b * a * c * p * wInv * d) * (1 + b * d) + b * a * c * x * d) :=
  intertwining_rightGeneralizedDrazin_witness (jac_Pu hdba) (jac_Qu hacd) (jac_PSu hdba)
    (jac_SuQ hacd) (jac_Su_r hdba) (jac_Sv_r hacd) jac_comm_add hx
/-- Repaired converse witness for left generalized Drazin inverses using `(1 + b * d)`. -/
theorem isLeftGeneralizedDrazinInverseOf_one_sub_mul_witness_symm {a b c d y : A}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hy : IsLeftGeneralizedDrazinInverseOf (1 - b * d) y) :
    let p' := 1 - y * (1 - b * d)
    let wInv' := Ring.inverse (1 - p' * (1 - b * d) * (1 + b * d))
    IsLeftGeneralizedDrazinInverseOf (1 - a * c)
      ((1 - d * p' * wInv' * b * a * c) * (1 + a * c) + d * y * b * a * c) := by
  simpa only [mul_assoc] using
    intertwining_leftGeneralizedDrazin_witness (jac_Qu hacd).symm (jac_Pu hdba).symm
      (jac_SuQ hacd).symm (jac_PSu hdba).symm (jac_Sv_l hacd) (jac_Su_l hdba) jac_comm_add hy
/-- Repaired converse witness for right generalized Drazin inverses using `(1 + b * d)`. -/
theorem isRightGeneralizedDrazinInverseOf_one_sub_mul_witness_symm {a b c d y : A}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a)
    (hy : IsRightGeneralizedDrazinInverseOf (1 - b * d) y) :
    let p' := 1 - (1 - b * d) * y
    let wInv' := Ring.inverse (1 - p' * (1 - b * d) * (1 + b * d))
    IsRightGeneralizedDrazinInverseOf (1 - a * c)
      ((1 - d * p' * wInv' * b * a * c) * (1 + a * c) + d * y * b * a * c) := by
  simpa only [mul_assoc] using
    intertwining_rightGeneralizedDrazin_witness (jac_Qu hacd).symm (jac_Pu hdba).symm
      (jac_SuQ hacd).symm (jac_PSu hdba).symm (jac_Sv_r hacd) (jac_Su_r hdba) jac_comm_add hy
/-- Jacobson's lemma for left generalized Drazin invertibility in a complete normed ring. -/
theorem isLeftGeneralizedDrazinInvertible_one_sub_mul_iff {a b c d : A}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsLeftGeneralizedDrazinInvertible (1 - a * c) ↔
      IsLeftGeneralizedDrazinInvertible (1 - b * d) := by
  simp only [isLeftGeneralizedDrazinInvertible_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨_, isLeftGeneralizedDrazinInverseOf_one_sub_mul_witness hacd hdba hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, isLeftGeneralizedDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy⟩⟩
/-- Jacobson's lemma for right generalized Drazin invertibility in a complete normed ring. -/
theorem isRightGeneralizedDrazinInvertible_one_sub_mul_iff {a b c d : A}
    (hacd : a * c * d = d * b * d) (hdba : d * b * a = a * c * a) :
    IsRightGeneralizedDrazinInvertible (1 - a * c) ↔
      IsRightGeneralizedDrazinInvertible (1 - b * d) := by
  simp only [isRightGeneralizedDrazinInvertible_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨_, isRightGeneralizedDrazinInverseOf_one_sub_mul_witness hacd hdba hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, isRightGeneralizedDrazinInverseOf_one_sub_mul_witness_symm hacd hdba hy⟩⟩
end OneSidedGeneralizedDrazin

section Erratum3Counterexample
private noncomputable def clm2 (p q r s : ℂ) : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearMap.pi
    ![p • ContinuousLinearMap.proj 0 + q • ContinuousLinearMap.proj 1,
      r • ContinuousLinearMap.proj 0 + s • ContinuousLinearMap.proj 1]
private lemma clm2_apply (p q r s : ℂ) (v : Fin 2 → ℂ) :
    clm2 p q r s v = ![p * v 0 + q * v 1, r * v 0 + s * v 1] := by
  ext i; fin_cases i <;> simp [clm2]
private lemma clm2_zero : clm2 0 0 0 0 = 0 := by ext v i; fin_cases i <;> simp [clm2_apply]
private lemma clm2_one : clm2 1 0 0 1 = 1 := by ext v i; fin_cases i <;> simp [clm2_apply]
private lemma clm2_sub (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℂ) :
    clm2 p₁ q₁ r₁ s₁ - clm2 p₂ q₂ r₂ s₂ = clm2 (p₁ - p₂) (q₁ - q₂) (r₁ - r₂) (s₁ - s₂) := by
  ext v i; fin_cases i <;> simp [clm2_apply] <;> ring
private lemma clm2_add (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℂ) :
    clm2 p₁ q₁ r₁ s₁ + clm2 p₂ q₂ r₂ s₂ = clm2 (p₁ + p₂) (q₁ + q₂) (r₁ + r₂) (s₁ + s₂) := by
  ext v i; fin_cases i <;> simp [clm2_apply] <;> ring
private lemma clm2_mul (p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℂ) :
    clm2 p₁ q₁ r₁ s₁ * clm2 p₂ q₂ r₂ s₂ =
      clm2 (p₁ * p₂ + q₁ * r₂) (p₁ * q₂ + q₁ * s₂)
        (r₁ * p₂ + s₁ * r₂) (r₁ * q₂ + s₁ * s₂) := by
  ext v i; fin_cases i <;> simp [clm2_apply] <;> ring

/-- Counterexample in `(Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)` showing the literal converse formula with
`(1 + a * c)` inside `Ring.inverse` yields neither a left nor a right g-Drazin inverse. -/
theorem generalizedDrazin_literal_converse_counterexample :
    ∃ a b c d y : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ),
      a * c * d = d * b * d ∧ d * b * a = a * c * a ∧
      IsLeftGeneralizedDrazinInverseOf (1 - b * d) y ∧
      IsRightGeneralizedDrazinInverseOf (1 - b * d) y ∧
      let p' := 1 - y * (1 - b * d)
      let x := (1 - d * p' * Ring.inverse (1 - p' * (1 - b * d) * (1 + a * c)) * b * a * c) *
        (1 + a * c) + d * y * b * a * c
      IsUnit (1 - p' * (1 - b * d) * (1 + a * c)) ∧
      ¬ IsLeftGeneralizedDrazinInverseOf (1 - a * c) x ∧
        ¬ IsRightGeneralizedDrazinInverseOf (1 - a * c) x := by
  let a := clm2 0 1 1 1; let c := clm2 0 1 1 0; let y : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := 0
  have hac : a * c = clm2 1 0 1 1 := by simp only [a, c, clm2_mul]; norm_num
  have hca : c * a = clm2 1 1 0 1 := by simp only [a, c, clm2_mul]; norm_num
  have hα2 : (1 - a * c) ^ 2 = 0 := by
    rw [sq, ← clm2_one, hac, clm2_sub, clm2_mul]; norm_num; exact clm2_zero
  have hβ : 1 - c * a = clm2 0 (-1) 0 0 := by rw [← clm2_one, hca, clm2_sub]; norm_num
  have hβ2 : (1 - c * a) ^ 2 = 0 := by rw [sq, hβ, clm2_mul]; norm_num; exact clm2_zero
  have hy_gd := IsNilpotent.isGeneralizedDrazinInverseOf_zero (a := 1 - c * a) ⟨2, hβ2⟩
  let w := 1 - (1 - y * (1 - c * a)) * (1 - c * a) * (1 + a * c)
  let wInv := clm2 (1 / 2) (-1) 0 1
  have hw_eq : w = clm2 2 2 0 1 := by
    dsimp only [w]; rw [hβ, hac]; simp only [y, zero_mul, sub_zero, one_mul]
    rw [← clm2_one, clm2_add, clm2_mul, clm2_sub]; norm_num
  have hww : w * wInv = 1 := by rw [hw_eq]; simp only [wInv, clm2_mul]; norm_num; exact clm2_one
  have hw1 : wInv * w = 1 := by rw [hw_eq]; simp only [wInv, clm2_mul]; norm_num; exact clm2_one
  have hw_unit : IsUnit w := ⟨⟨w, wInv, hww, hw1⟩, rfl⟩
  have hring_inv : Ring.inverse w = wInv := by
    rw [← mul_one wInv, ← Ring.mul_inverse_cancel w hw_unit,
      ← mul_assoc, hw1, one_mul]
  let x :=
    (1 - a * (1 - y * (1 - c * a)) * Ring.inverse w * c * a * c) * (1 + a * c) + a * y * c * a * c
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have hx_eq : x = clm2 0 0 (-(1 / 2)) 1 := by
      dsimp only [x]; simp only [y, zero_mul, sub_zero, mul_zero, add_zero, mul_one, hring_inv]
      rw [← clm2_one]; simp only [a, c, wInv, clm2_add, clm2_mul, clm2_sub]; norm_num
    have he := congrArg (fun T : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) ↦ T ![0, 1] 1) h0
    rw [hx_eq, clm2_apply] at he; simp at he
  refine ⟨a, c, c, a, y, rfl, rfl,
    hy_gd.isLeftGeneralizedDrazinInverseOf, hy_gd.isRightGeneralizedDrazinInverseOf,
    hw_unit, ?_⟩
  change ¬ IsLeftGeneralizedDrazinInverseOf (1 - a * c) x ∧
    ¬ IsRightGeneralizedDrazinInverseOf (1 - a * c) x
  exact ⟨fun hxL ↦ hx_ne <| by
      rw [← pow_succ_mul_pow_eq_of_mul_self_left hxL.sq_mul 2, hα2, mul_zero],
    fun hxR ↦ hx_ne <| by
      rw [← pow_mul_pow_succ_eq_of_mul_self_right hxR.mul_sq 2, hα2, zero_mul]⟩
/-- Universal refutation of the literal converse formula for left generalized Drazin inverses. -/
theorem not_generalizedDrazin_literal_converse_left :
    ¬ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a b c d y : A),
      a * c * d = d * b * d → d * b * a = a * c * a →
      IsLeftGeneralizedDrazinInverseOf (1 - b * d) y →
      let p' := 1 - y * (1 - b * d)
      IsUnit (1 - p' * (1 - b * d) * (1 + a * c)) →
      let x := (1 - d * p' * Ring.inverse (1 - p' * (1 - b * d) * (1 + a * c)) * b * a * c) *
        (1 + a * c) + d * y * b * a * c
      IsLeftGeneralizedDrazinInverseOf (1 - a * c) x := fun H ↦ by
  obtain ⟨a, b, c, d, y, h1, h2, hyL, _, hw, hxL, _⟩ :=
    generalizedDrazin_literal_converse_counterexample
  exact hxL (H _ a b c d y h1 h2 hyL hw)
/-- Universal refutation of the literal converse formula for right generalized Drazin inverses. -/
theorem not_generalizedDrazin_literal_converse_right :
    ¬ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a b c d y : A),
      a * c * d = d * b * d → d * b * a = a * c * a →
      IsRightGeneralizedDrazinInverseOf (1 - b * d) y →
      let p' := 1 - (1 - b * d) * y
      IsUnit (1 - p' * (1 - b * d) * (1 + a * c)) →
      let x := (1 - d * p' * Ring.inverse (1 - p' * (1 - b * d) * (1 + a * c)) * b * a * c) *
        (1 + a * c) + d * y * b * a * c
      IsRightGeneralizedDrazinInverseOf (1 - a * c) x := fun H ↦ by
  obtain ⟨a, b, c, d, y, h1, h2, hyL, hyR, hw, _, hxR⟩ :=
    generalizedDrazin_literal_converse_counterexample
  have hy_comm : y * (1 - b * d) = (1 - b * d) * y :=
    (hyL.isGeneralizedDrazinInverseOf_of_right
      (isRightGeneralizedDrazinInvertible_iff.mpr ⟨y, hyR⟩)).commute.eq.symm
  have hw' : IsUnit (1 - (1 - (1 - b * d) * y) * (1 - b * d) * (1 + a * c)) := by
    change IsUnit (1 - (1 - y * (1 - b * d)) * (1 - b * d) * (1 + a * c)) at hw
    rw [hy_comm] at hw
    exact hw
  have hR := H _ a b c d y h1 h2 hyR hw'
  change ¬ IsRightGeneralizedDrazinInverseOf (1 - a * c)
    ((1 - d * (1 - y * (1 - b * d)) *
      Ring.inverse (1 - (1 - y * (1 - b * d)) * (1 - b * d) * (1 + a * c)) * b * a * c) *
      (1 + a * c) + d * y * b * a * c) at hxR
  change IsRightGeneralizedDrazinInverseOf (1 - a * c)
    ((1 - d * (1 - (1 - b * d) * y) *
      Ring.inverse (1 - (1 - (1 - b * d) * y) * (1 - b * d) * (1 + a * c)) * b * a * c) *
      (1 + a * c) + d * y * b * a * c) at hR
  rw [← hy_comm] at hR
  exact hxR hR
end Erratum3Counterexample

/-! ### 5. Classical specialization $a = d$, $b = c$ for (generalized) Drazin and group inverses -/

section ClassicalJacobson
variable {R : Type*} [Ring R] {A : Type*} [NormedRing A] [CompleteSpace A]

/-- Classical Jacobson's lemma for fixed-index left Drazin invertibility. -/
theorem exists_isLeftDrazinInverseOf_one_sub_mul_comm (a c : R) (k : ℕ) :
    (∃ x : R, IsLeftDrazinInverseOf (1 - a * c) x k) ↔
      (∃ y : R, IsLeftDrazinInverseOf (1 - c * a) y k) :=
  exists_isLeftDrazinInverseOf_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for fixed-index right Drazin invertibility. -/
theorem exists_isRightDrazinInverseOf_one_sub_mul_comm (a c : R) (k : ℕ) :
    (∃ x : R, IsRightDrazinInverseOf (1 - a * c) x k) ↔
      (∃ y : R, IsRightDrazinInverseOf (1 - c * a) y k) :=
  exists_isRightDrazinInverseOf_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for left Drazin invertibility of $1 - a c$ and $1 - c a$. -/
theorem isLeftDrazinInvertible_one_sub_mul_comm (a c : R) :
    IsLeftDrazinInvertible (1 - a * c) ↔ IsLeftDrazinInvertible (1 - c * a) :=
  isLeftDrazinInvertible_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for right Drazin invertibility of $1 - a c$ and $1 - c a$. -/
theorem isRightDrazinInvertible_one_sub_mul_comm (a c : R) :
    IsRightDrazinInvertible (1 - a * c) ↔ IsRightDrazinInvertible (1 - c * a) :=
  isRightDrazinInvertible_one_sub_mul_iff rfl rfl
/-- Classical equality of left Drazin indices for $1 - a c$ and $1 - c a$. -/
theorem leftDrazinIndex_one_sub_mul_comm (a c : R) :
    leftDrazinIndex (1 - a * c) = leftDrazinIndex (1 - c * a) :=
  leftDrazinIndex_one_sub_mul_eq rfl rfl
/-- Classical equality of right Drazin indices for $1 - a c$ and $1 - c a$. -/
theorem rightDrazinIndex_one_sub_mul_comm (a c : R) :
    rightDrazinIndex (1 - a * c) = rightDrazinIndex (1 - c * a) :=
  rightDrazinIndex_one_sub_mul_eq rfl rfl
/-- Classical Jacobson's lemma for left group invertibility of $1 - a c$ and $1 - c a$. -/
theorem isLeftGroupInvertible_one_sub_mul_comm (a c : R) :
    IsLeftGroupInvertible (1 - a * c) ↔ IsLeftGroupInvertible (1 - c * a) :=
  isLeftGroupInvertible_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for right group invertibility of $1 - a c$ and $1 - c a$. -/
theorem isRightGroupInvertible_one_sub_mul_comm (a c : R) :
    IsRightGroupInvertible (1 - a * c) ↔ IsRightGroupInvertible (1 - c * a) :=
  isRightGroupInvertible_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for left generalized Drazin invertibility of $1 - a c, 1 - c a$. -/
theorem isLeftGeneralizedDrazinInvertible_one_sub_mul_comm (a c : A) :
    IsLeftGeneralizedDrazinInvertible (1 - a * c) ↔
      IsLeftGeneralizedDrazinInvertible (1 - c * a) :=
  isLeftGeneralizedDrazinInvertible_one_sub_mul_iff rfl rfl
/-- Classical Jacobson's lemma for right generalized Drazin invertibility of $1 - a c, 1 - c a$. -/
theorem isRightGeneralizedDrazinInvertible_one_sub_mul_comm (a c : A) :
    IsRightGeneralizedDrazinInvertible (1 - a * c) ↔
      IsRightGeneralizedDrazinInvertible (1 - c * a) :=
  isRightGeneralizedDrazinInvertible_one_sub_mul_iff rfl rfl
end ClassicalJacobson

/-! ### 6. One-sided spectra and nonzero product spectral identities -/

section OneSidedSpectra

section SpectrumDefs
variable {R : Type*} [Ring R] {A : Type*} [SeminormedRing A]

/-- The *left group spectrum* of $a \in R$ over $\mathbb{k}$. -/
@[expose] def leftGroupSpectrum (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 R] (a : R) : Set 𝕜 :=
  {μ | ¬ IsLeftGroupInvertible (algebraMap 𝕜 R μ - a)}
/-- Definitional unfolding of `leftGroupSpectrum`. -/
theorem leftGroupSpectrum_def (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 R] (a : R) :
    leftGroupSpectrum 𝕜 a = {μ | ¬ IsLeftGroupInvertible (algebraMap 𝕜 R μ - a)} := rfl
/-- Membership characterization for `leftGroupSpectrum`. -/
@[simp, grind =] theorem mem_leftGroupSpectrum_iff {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]
    {a : R} {μ : 𝕜} :
    μ ∈ leftGroupSpectrum 𝕜 a ↔ ¬ IsLeftGroupInvertible (algebraMap 𝕜 R μ - a) := Iff.rfl
/-- The *right group spectrum* of $a \in R$ over $\mathbb{k}$. -/
@[expose] def rightGroupSpectrum (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 R] (a : R) : Set 𝕜 :=
  {μ | ¬ IsRightGroupInvertible (algebraMap 𝕜 R μ - a)}
/-- Definitional unfolding of `rightGroupSpectrum`. -/
theorem rightGroupSpectrum_def (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 R] (a : R) :
    rightGroupSpectrum 𝕜 a = {μ | ¬ IsRightGroupInvertible (algebraMap 𝕜 R μ - a)} := rfl
/-- Membership characterization for `rightGroupSpectrum`. -/
@[simp, grind =] theorem mem_rightGroupSpectrum_iff {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]
    {a : R} {μ : 𝕜} :
    μ ∈ rightGroupSpectrum 𝕜 a ↔ ¬ IsRightGroupInvertible (algebraMap 𝕜 R μ - a) := Iff.rfl
/-- The *left generalized Drazin spectrum* of $a \in A$ over $\mathbb{k}$. -/
@[expose] def leftGeneralizedDrazinSpectrum (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    (a : A) : Set 𝕜 :=
  {μ | ¬ IsLeftGeneralizedDrazinInvertible (algebraMap 𝕜 A μ - a)}
/-- Definitional unfolding of `leftGeneralizedDrazinSpectrum`. -/
theorem leftGeneralizedDrazinSpectrum_def (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] (a : A) :
    leftGeneralizedDrazinSpectrum 𝕜 a =
      {μ | ¬ IsLeftGeneralizedDrazinInvertible (algebraMap 𝕜 A μ - a)} := rfl
/-- Membership characterization for `leftGeneralizedDrazinSpectrum`. -/
@[simp, grind =] theorem mem_leftGeneralizedDrazinSpectrum_iff {𝕜 : Type*} [CommSemiring 𝕜]
    [Algebra 𝕜 A] {a : A} {μ : 𝕜} : μ ∈ leftGeneralizedDrazinSpectrum 𝕜 a ↔
      ¬ IsLeftGeneralizedDrazinInvertible (algebraMap 𝕜 A μ - a) := Iff.rfl
/-- The *right generalized Drazin spectrum* of $a \in A$ over $\mathbb{k}$. -/
@[expose] def rightGeneralizedDrazinSpectrum (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A]
    (a : A) : Set 𝕜 :=
  {μ | ¬ IsRightGeneralizedDrazinInvertible (algebraMap 𝕜 A μ - a)}
/-- Definitional unfolding of `rightGeneralizedDrazinSpectrum`. -/
theorem rightGeneralizedDrazinSpectrum_def (𝕜 : Type*) [CommSemiring 𝕜] [Algebra 𝕜 A] (a : A) :
    rightGeneralizedDrazinSpectrum 𝕜 a =
      {μ | ¬ IsRightGeneralizedDrazinInvertible (algebraMap 𝕜 A μ - a)} := rfl
/-- Membership characterization for `rightGeneralizedDrazinSpectrum`. -/
@[simp, grind =] theorem mem_rightGeneralizedDrazinSpectrum_iff {𝕜 : Type*} [CommSemiring 𝕜]
    [Algebra 𝕜 A] {a : A} {μ : 𝕜} : μ ∈ rightGeneralizedDrazinSpectrum 𝕜 a ↔
      ¬ IsRightGeneralizedDrazinInvertible (algebraMap 𝕜 A μ - a) := Iff.rfl
end SpectrumDefs

section SpectralIdentities
private lemma spectrum_mul_diff_zero_of_smul {R 𝕜 : Type*} [Ring R] [Field 𝕜] [Algebra 𝕜 R]
    (P : R → Prop) (hSmul : ∀ {μ : 𝕜}, μ ≠ 0 → ∀ v : R, P v → P (μ • v))
    (hComm : ∀ x y : R, P (1 - x * y) ↔ P (1 - y * x)) (a c : R) :
    {μ : 𝕜 | ¬ P (algebraMap 𝕜 R μ - a * c)} \ {0} =
      {μ : 𝕜 | ¬ P (algebraMap 𝕜 R μ - c * a)} \ {0} := by
  refine Set.ext fun μ ↦ ⟨fun ⟨h1, h0⟩ ↦ ⟨?_, h0⟩, fun ⟨h1, h0⟩ ↦ ⟨?_, h0⟩⟩ <;>
  · have hμ : μ ≠ 0 := h0
    have hinv (v : R) : P (μ • v) ↔ P v :=
      ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hμ] using hSmul (inv_ne_zero hμ) _ h,
        hSmul hμ v⟩
    have ha1 : algebraMap 𝕜 R μ - a * c = μ • (1 - (μ⁻¹ • a) * c) := by
      rw [smul_sub, ← Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_smul,
        mul_inv_cancel₀ hμ, one_smul]
    have ha2 : algebraMap 𝕜 R μ - c * a = μ • (1 - c * (μ⁻¹ • a)) := by
      rw [smul_sub, ← Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_smul,
        mul_inv_cancel₀ hμ, one_smul]
    simpa only [Set.mem_ofPred_eq, ha1, ha2, hinv, hComm (μ⁻¹ • a) c] using h1
private lemma isLeftDrazinInverseOf_smul {R 𝕜 : Type*} [Ring R] [Field 𝕜] [Algebra 𝕜 R]
    {μ : 𝕜} (hμ : μ ≠ 0) {v x : R} {k : ℕ} (hx : IsLeftDrazinInverseOf v x k) :
    IsLeftDrazinInverseOf (μ • v) (μ⁻¹ • x) k := by
  rw [isLeftDrazinInverseOf_iff] at hx ⊢
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, hx.1, hx.2.1, hx.2.2]
      congr 1; first | (field_simp; done) | (field_simp; ring)
private lemma isRightDrazinInverseOf_smul {R 𝕜 : Type*} [Ring R] [Field 𝕜] [Algebra 𝕜 R]
    {μ : 𝕜} (hμ : μ ≠ 0) {v y : R} {k : ℕ} (hy : IsRightDrazinInverseOf v y k) :
    IsRightDrazinInverseOf (μ • v) (μ⁻¹ • y) k := by
  rw [isRightDrazinInverseOf_iff] at hy ⊢
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, hy.1, hy.2.1, hy.2.2]
      congr 1; first | (field_simp; done) | (field_simp; ring)
private lemma isLeftGeneralizedDrazinInverseOf_smul {A 𝕜 : Type*} [NormedRing A] [Field 𝕜]
    [Algebra 𝕜 A] {μ : 𝕜} (hμ : μ ≠ 0) {v x : A}
    (hx : IsLeftGeneralizedDrazinInverseOf v x) :
    IsLeftGeneralizedDrazinInverseOf (μ • v) (μ⁻¹ • x) := by
  rw [isLeftGeneralizedDrazinInverseOf_iff] at hx ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [smul_mul_assoc, mul_smul_comm, smul_pow, smul_smul, hx.1]; congr 1; field_simp
  · simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, hx.2.1]; congr 1; field_simp
  · have hsub : (μ • v) * (μ⁻¹ • x) * (μ • v) - μ • v = algebraMap 𝕜 A μ * (v * x * v - v) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hμ, mul_one, ← smul_sub]
      rw [Algebra.smul_def]
    rw [hsub]; exact Commute.isQuasinilpotent_mul_right (Algebra.commutes μ _) hx.2.2
private lemma isRightGeneralizedDrazinInverseOf_smul {A 𝕜 : Type*} [NormedRing A] [Field 𝕜]
    [Algebra 𝕜 A] {μ : 𝕜} (hμ : μ ≠ 0) {v y : A}
    (hy : IsRightGeneralizedDrazinInverseOf v y) :
    IsRightGeneralizedDrazinInverseOf (μ • v) (μ⁻¹ • y) := by
  rw [isRightGeneralizedDrazinInverseOf_iff] at hy ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [smul_mul_assoc, mul_smul_comm, smul_pow, smul_smul, hy.1]; congr 1; field_simp
  · simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, hy.2.1]; congr 1; field_simp
  · have hsub : (μ • v) * (μ⁻¹ • y) * (μ • v) - μ • v = algebraMap 𝕜 A μ * (v * y * v - v) := by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hμ, mul_one, ← smul_sub]
      rw [Algebra.smul_def]
    rw [hsub]; exact Commute.isQuasinilpotent_mul_right (Algebra.commutes μ _) hy.2.2

variable {R : Type*} [Ring R] {A : Type*} [NormedRing A] [CompleteSpace A]

/-- Nonzero left Drazin spectral identity for $a c$ and $c a$. -/
theorem leftDrazinSpectrum_mul_diff_zero (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] (a c : R) :
    leftDrazinSpectrum 𝕜 (a * c) \ {0} = leftDrazinSpectrum 𝕜 (c * a) \ {0} := by
  rw [leftDrazinSpectrum_def, leftDrazinSpectrum_def]
  exact spectrum_mul_diff_zero_of_smul IsLeftDrazinInvertible
    (fun hμ _ hv ↦ have ⟨_, k, hx⟩ := isLeftDrazinInvertible_iff.mp hv
      isLeftDrazinInvertible_iff.mpr ⟨_, k, isLeftDrazinInverseOf_smul hμ hx⟩)
    isLeftDrazinInvertible_one_sub_mul_comm a c
/-- Nonzero right Drazin spectral identity for $a c$ and $c a$. -/
theorem rightDrazinSpectrum_mul_diff_zero (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] (a c : R) :
    rightDrazinSpectrum 𝕜 (a * c) \ {0} = rightDrazinSpectrum 𝕜 (c * a) \ {0} := by
  rw [rightDrazinSpectrum_def, rightDrazinSpectrum_def]
  exact spectrum_mul_diff_zero_of_smul IsRightDrazinInvertible
    (fun hμ _ hv ↦ have ⟨_, k, hy⟩ := isRightDrazinInvertible_iff.mp hv
      isRightDrazinInvertible_iff.mpr ⟨_, k, isRightDrazinInverseOf_smul hμ hy⟩)
    isRightDrazinInvertible_one_sub_mul_comm a c
/-- Nonzero left group spectral identity for $a c$ and $c a$. -/
theorem leftGroupSpectrum_mul_diff_zero (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] (a c : R) :
    leftGroupSpectrum 𝕜 (a * c) \ {0} = leftGroupSpectrum 𝕜 (c * a) \ {0} := by
  rw [leftGroupSpectrum_def, leftGroupSpectrum_def]
  exact spectrum_mul_diff_zero_of_smul IsLeftGroupInvertible
    (fun hμ _ hv ↦ have ⟨_, hx⟩ := isLeftGroupInvertible_iff.mp hv
      isLeftGroupInvertible_iff.mpr ⟨_, isLeftDrazinInverseOf_smul hμ hx⟩)
    isLeftGroupInvertible_one_sub_mul_comm a c
/-- Nonzero right group spectral identity for $a c$ and $c a$. -/
theorem rightGroupSpectrum_mul_diff_zero (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R] (a c : R) :
    rightGroupSpectrum 𝕜 (a * c) \ {0} = rightGroupSpectrum 𝕜 (c * a) \ {0} := by
  rw [rightGroupSpectrum_def, rightGroupSpectrum_def]
  exact spectrum_mul_diff_zero_of_smul IsRightGroupInvertible
    (fun hμ _ hv ↦ have ⟨_, hy⟩ := isRightGroupInvertible_iff.mp hv
      isRightGroupInvertible_iff.mpr ⟨_, isRightDrazinInverseOf_smul hμ hy⟩)
    isRightGroupInvertible_one_sub_mul_comm a c
/-- Nonzero left generalized Drazin spectral identity for $a c$ and $c a$. -/
theorem leftGeneralizedDrazinSpectrum_mul_diff_zero (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 A]
    (a c : A) :
    leftGeneralizedDrazinSpectrum 𝕜 (a * c) \ {0} =
      leftGeneralizedDrazinSpectrum 𝕜 (c * a) \ {0} := by
  rw [leftGeneralizedDrazinSpectrum_def, leftGeneralizedDrazinSpectrum_def]
  exact spectrum_mul_diff_zero_of_smul IsLeftGeneralizedDrazinInvertible
    (fun hμ _ hv ↦ have ⟨_, hx⟩ := isLeftGeneralizedDrazinInvertible_iff.mp hv
      isLeftGeneralizedDrazinInvertible_iff.mpr ⟨_, isLeftGeneralizedDrazinInverseOf_smul hμ hx⟩)
    isLeftGeneralizedDrazinInvertible_one_sub_mul_comm a c
/-- Nonzero right generalized Drazin spectral identity for $a c$ and $c a$. -/
theorem rightGeneralizedDrazinSpectrum_mul_diff_zero (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 A]
    (a c : A) :
    rightGeneralizedDrazinSpectrum 𝕜 (a * c) \ {0} =
      rightGeneralizedDrazinSpectrum 𝕜 (c * a) \ {0} := by
  rw [rightGeneralizedDrazinSpectrum_def, rightGeneralizedDrazinSpectrum_def]
  exact spectrum_mul_diff_zero_of_smul IsRightGeneralizedDrazinInvertible
    (fun hμ _ hv ↦ have ⟨_, hy⟩ := isRightGeneralizedDrazinInvertible_iff.mp hv
      isRightGeneralizedDrazinInvertible_iff.mpr ⟨_, isRightGeneralizedDrazinInverseOf_smul hμ hy⟩)
    isRightGeneralizedDrazinInvertible_one_sub_mul_comm a c
end SpectralIdentities
end OneSidedSpectra

/-! ### 7. Question 3.10 and conditional Cline formula (Proposition 3.11) -/

section ConditionalCline
variable {R : Type*} [Semiring R]

private lemma mul_pow_assoc_swap (a c : R) : ∀ k : ℕ, a * (c * a) ^ k = (a * c) ^ k * a
  | 0 => by simp
  | k + 1 => by
    calc a * (c * a) ^ (k + 1) = (a * (c * a) ^ k) * (c * a) := by rw [pow_succ, mul_assoc]
      _ = (a * c) ^ (k + 1) * a := by
          rw [mul_pow_assoc_swap a c k, pow_succ]; simp only [mul_assoc]

/-- Conditional Cline formula for left Drazin inverses: if $x$ is a left Drazin inverse
of $a c$ of index $k$ and $c * r = 1$, then $c x^2 a$ is a left Drazin inverse of $c a$
of index $k + 1$. -/
theorem isLeftDrazinInverseOf_mul_swap_of_exists_mul_eq_one {a c x : R} {k : ℕ}
    (hx : IsLeftDrazinInverseOf (a * c) x k) (hc : ∃ r : R, c * r = 1) :
    IsLeftDrazinInverseOf (c * a) (c * x ^ 2 * a) (k + 1) := by
  rcases isLeftDrazinInverseOf_iff.mp hx with ⟨hx1, hx2, hx3⟩; rcases hc with ⟨r, hr⟩
  rw [isLeftDrazinInverseOf_iff]; refine ⟨?_, ?_, ?_⟩
  · have hl : (c * a) * (c * x ^ 2 * a) * (c * a) * c = c * (x * (a * c) ^ 2) := by
      calc _ = c * ((a * c) * (x ^ 2 * (a * c)) * (a * c)) := by simp only [mul_assoc]
        _ = _ := by rw [hx2, hx1]
    have hrr : (c * x ^ 2 * a) * (c * a) ^ 2 * c = c * (x * (a * c) ^ 2) := by
      calc _ = c * ((x ^ 2 * (a * c)) * (a * c) ^ 2) := by
            rw [sq (c * a), sq (a * c)]; simp only [mul_assoc]
        _ = _ := by rw [hx2]
    calc (c * a) * (c * x ^ 2 * a) * (c * a)
        = ((c * a) * (c * x ^ 2 * a) * (c * a) * c) * r := by rw [mul_assoc _ c r, hr, mul_one]
      _ = (c * x ^ 2 * a) * (c * a) ^ 2 := by rw [hl, ← hrr, mul_assoc _ c r, hr, mul_one]
  · calc _ = c * (x ^ 2 * (a * c)) * (x ^ 2 * (a * c)) * a := by
            rw [sq (c * x ^ 2 * a)]; simp only [mul_assoc]
      _ = _ := by rw [hx2, sq x]; simp only [mul_assoc]
  · calc _ = c * (x ^ 2 * (a * c)) * (a * c) ^ (k + 1) * a := by
            rw [mul_assoc (c * x ^ 2) a _, mul_pow_assoc_swap a c (k + 2),
              pow_succ' (a * c) (k + 1)]; simp only [mul_assoc]
      _ = _ := by
        rw [hx2, mul_assoc c x, hx3, mul_pow_assoc_swap c a k, mul_assoc _ c a, ← pow_succ]
/-- Conditional Cline formula for left Drazin invertibility when $c$ is right invertible. -/
theorem isLeftDrazinInvertible_mul_swap_of_exists_mul_eq_one {a c : R}
    (hac : IsLeftDrazinInvertible (a * c)) (hc : ∃ r : R, c * r = 1) :
    IsLeftDrazinInvertible (c * a) :=
  have ⟨_, k, hx⟩ := isLeftDrazinInvertible_iff.mp hac
  isLeftDrazinInvertible_iff.mpr
    ⟨_, k + 1, isLeftDrazinInverseOf_mul_swap_of_exists_mul_eq_one hx hc⟩
/-- Index bound in the conditional Cline formula for left Drazin invertibility. -/
theorem leftDrazinIndex_mul_swap_le_of_exists_mul_eq_one {a c : R}
    (hac : IsLeftDrazinInvertible (a * c)) (hc : ∃ r : R, c * r = 1) :
    leftDrazinIndex (c * a) ≤ leftDrazinIndex (a * c) + 1 := by
  obtain ⟨_, hx⟩ := hac.exists_isLeftDrazinInverseOf_leftDrazinIndex
  exact (isLeftDrazinInverseOf_mul_swap_of_exists_mul_eq_one hx hc).leftDrazinIndex_le
/-- Conditional Cline formula for right Drazin inverses: if $x$ is a right Drazin inverse of
$a c$ of index $k$ and $l * a = 1$, then $c x^2 a$ is a right Drazin inverse of $c a$
of index $k + 1$. -/
theorem isRightDrazinInverseOf_mul_swap_of_exists_mul_eq_one {a c x : R} {k : ℕ}
    (hx : IsRightDrazinInverseOf (a * c) x k) (ha : ∃ l : R, l * a = 1) :
    IsRightDrazinInverseOf (c * a) (c * x ^ 2 * a) (k + 1) := by
  rcases ha with ⟨l, hl⟩
  have hop := isLeftDrazinInverseOf_mul_swap_of_exists_mul_eq_one
    (a := MulOpposite.op c) (c := MulOpposite.op a) (x := MulOpposite.op x) (k := k)
    (by rw [← MulOpposite.op_mul]; exact isLeftDrazinInverseOf_mulOpposite_iff.mpr hx)
    ⟨MulOpposite.op l, by rw [← MulOpposite.op_mul, hl, MulOpposite.op_one]⟩
  rw [← MulOpposite.op_mul, show MulOpposite.op a * (MulOpposite.op x) ^ 2 * MulOpposite.op c =
    MulOpposite.op (c * x ^ 2 * a) from by
      rw [← MulOpposite.op_pow, ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_assoc]] at hop
  exact isLeftDrazinInverseOf_mulOpposite_iff.mp hop
/-- Conditional Cline formula for right Drazin invertibility when $a$ is left invertible. -/
theorem isRightDrazinInvertible_mul_swap_of_exists_mul_eq_one {a c : R}
    (hac : IsRightDrazinInvertible (a * c)) (ha : ∃ l : R, l * a = 1) :
    IsRightDrazinInvertible (c * a) :=
  have ⟨_, k, hx⟩ := isRightDrazinInvertible_iff.mp hac
  isRightDrazinInvertible_iff.mpr
    ⟨_, k + 1, isRightDrazinInverseOf_mul_swap_of_exists_mul_eq_one hx ha⟩
/-- Index bound in the conditional Cline formula for right Drazin invertibility. -/
theorem rightDrazinIndex_mul_swap_le_of_exists_mul_eq_one {a c : R}
    (hac : IsRightDrazinInvertible (a * c)) (ha : ∃ l : R, l * a = 1) :
    rightDrazinIndex (c * a) ≤ rightDrazinIndex (a * c) + 1 := by
  obtain ⟨_, hx⟩ := hac.exists_isRightDrazinInverseOf_rightDrazinIndex
  exact (isRightDrazinInverseOf_mul_swap_of_exists_mul_eq_one hx ha).rightDrazinIndex_le
end ConditionalCline

end Papers.arxiv_2504_18995

end
