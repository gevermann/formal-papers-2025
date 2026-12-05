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
public import Papers.arxiv_2504_18995.Jacobson

/-!
# Common One-Sided (Generalized) Drazin Invertibility Under Power Intertwining

Section 4 of Kai Yan, *"On the spectral identities and fundamental properties of one-sided Drazin
inverses in Banach algebras"* (`arXiv:2504.18995`), under $a b^n = b^{n+1}$ and $b a^n = a^{n+1}$:
one-sided regularity and strong $\pi$-regularity, explicit one-sided Drazin and group inverses
(with Erratum 4 counterexamples and repairs), one-sided generalized Drazin inverses, four-element
equivalences, and nonzero one-sided spectral identities. All declarations live in
`namespace Papers.«arxiv-2504.18995»`.
-/

public section

namespace Papers.arxiv_2504_18995

open GeneralizedInverse GeneralizedDrazin

/-! ### Standing intertwining identities under $a b^n = b^{n+1}$ and $b a^n = a^{n+1}$ -/

section IntertwiningIdentities

variable {R : Type*} [Ring R]

private lemma pow_mul_pow_eq_pow_add {a b : R} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) :
    ∀ i : ℕ, a ^ i * b ^ n = b ^ (n + i)
  | 0 => by simp
  | i + 1 => by
    rw [pow_succ', mul_assoc, pow_mul_pow_eq_pow_add hab i, pow_add, ← mul_assoc, hab, ← pow_add]
    congr 1; omega
private lemma pow_mul_pow_eq_two_mul {a b : R} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) :
    a ^ n * b ^ n = b ^ (2 * n) := by rw [pow_mul_pow_eq_pow_add hab n, two_mul]
private lemma one_sub_intertwine_left {a b : R} {n : ℕ} (hba : b * a ^ n = a ^ (n + 1)) :
    a ^ n * (1 - a) = (1 - b) * a ^ n := by
  rw [mul_sub, mul_one, sub_mul, one_mul, ← pow_succ, hba]
private lemma one_sub_intertwine_right {a b : R} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) :
    (1 - a) * b ^ n = b ^ n * (1 - b) := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hab, ← pow_succ]
private lemma one_add_sum_Icc_eq_sum_range (a : R) {n : ℕ} (hn : 1 ≤ n) :
    (1 : R) + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i = ∑ i ∈ Finset.range (2 * n), a ^ i := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), pow_zero]; congr 1
private lemma sum_range_mul_one_sub (a : R) :
    ∀ m : ℕ, (∑ i ∈ Finset.range m, a ^ i) * (1 - a) = 1 - a ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, add_mul, sum_range_mul_one_sub a m, mul_sub, mul_one, ← pow_succ]
    abel
private lemma one_sub_mul_sum_range (a : R) :
    ∀ m : ℕ, (1 - a) * (∑ i ∈ Finset.range m, a ^ i) = 1 - a ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, one_sub_mul_sum_range a m, sub_mul, one_mul, ← pow_succ']
    abel
private lemma sum_Icc_mul_one_sub {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hba : b * a ^ n = a ^ (n + 1)) :
    (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) * (1 - a) = 1 - b ^ n * a ^ n := by
  rw [one_add_sum_Icc_eq_sum_range a hn, sum_range_mul_one_sub, pow_mul_pow_eq_two_mul hba]
private lemma one_sub_mul_sum_Icc {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hba : b * a ^ n = a ^ (n + 1)) :
    (1 - a) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) = 1 - b ^ n * a ^ n := by
  rw [one_add_sum_Icc_eq_sum_range a hn, one_sub_mul_sum_range, pow_mul_pow_eq_two_mul hba]
private lemma pow_mul_sum_Icc_eq {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hba : b * a ^ n = a ^ (n + 1)) :
    a ^ n * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) =
      (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) * a ^ n := by
  rw [one_add_sum_Icc_eq_sum_range a hn, one_add_sum_Icc_eq_sum_range b hn,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, pow_mul_pow_eq_pow_add hba i]
private lemma sum_Icc_mul_pow_eq {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) :
    (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) * b ^ n =
      b ^ n * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) := (pow_mul_sum_Icc_eq hn hab).symm
private lemma commute_sum_Icc_of_commute_one_sub {a : R} {n : ℕ} (hn : 1 ≤ n)
    (z : R) (hz : Commute (1 - a) z) :
    Commute (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) z := by
  have ha : Commute a z := by simpa using (Commute.one_left z).sub_left hz
  rw [one_add_sum_Icc_eq_sum_range a hn]
  exact Finset.sum_induction _ (fun y ↦ Commute y z) (fun _ _ h1 h2 ↦ h1.add_left h2)
    (Commute.zero_left z) fun i _ ↦ ha.pow_left i
private lemma one_sub_mul_sum_Icc_self (a : R) {n : ℕ} (hn : 1 ≤ n) :
    (1 - a) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) = 1 - a ^ (2 * n) := by
  rw [one_add_sum_Icc_eq_sum_range a hn, one_sub_mul_sum_range]
private lemma commute_one_sub_pow_of_commute_one_sub {a p : R} (n : ℕ)
    (hp : Commute (1 - a) p) : Commute p (1 - a ^ (2 * n)) := by
  have ha : Commute a p := by simpa using (Commute.one_left p).sub_left hp
  exact (Commute.one_right p).sub_right (ha.pow_left (2 * n)).symm
private lemma commute_inverse_one_sub_defect {p z : R} (hz : Commute p z)
    (hUnit : IsUnit (1 - p * z)) :
    Ring.inverse (1 - p * z) * p = p * Ring.inverse (1 - p * z) := by
  let w : R := 1 - p * z; let wInv : R := Ring.inverse w
  have hw1 : w * wInv = 1 := Ring.mul_inverse_cancel w hUnit
  have hw2 : wInv * w = 1 := Ring.inverse_mul_cancel w hUnit
  have hcw : Commute p w := (Commute.one_right p).sub_right ((Commute.refl p).mul_right hz)
  calc wInv * p = wInv * p * (w * wInv) := by rw [hw1, mul_one]
    _ = wInv * (w * p) * wInv := by rw [← mul_assoc (wInv * p), mul_assoc wInv p w, hcw.eq]
    _ = p * wInv := by rw [← mul_assoc wInv w p, hw2, one_mul]

end IntertwiningIdentities

/-! ### Theorems 4.1 and 4.2: One-sided regularity and strong $\pi$-regularity -/

section RegularityAndStrongPi

variable {R : Type*} [Ring R]

/-- Forward witness transferring left regularity of $1 - a$ to $1 - b$. -/
theorem isLeftRegularElem_one_sub_witness_of_intertwine {a b x : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx : x * (1 - a) ^ 2 = 1 - a) :
    (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i + a ^ n * x * b ^ n) * (1 - b) ^ 2 = 1 - b :=
  intertwining_leftRegular_witness (one_sub_intertwine_left hba) (one_sub_intertwine_right hab)
    (sum_Icc_mul_one_sub hn hab) hx
/-- Converse witness transferring left regularity of $1 - b$ to $1 - a$. -/
theorem isLeftRegularElem_one_sub_witness_symm_of_intertwine {a b y : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy : y * (1 - b) ^ 2 = 1 - b) :
    (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i + b ^ n * y * a ^ n) * (1 - a) ^ 2 = 1 - a :=
  isLeftRegularElem_one_sub_witness_of_intertwine hn hba hab hy
/-- Equivalence of left regularity of $1 - a$ and $1 - b$ under power intertwining. -/
theorem isLeftRegularElem_one_sub_iff_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsLeftRegularElem (1 - a) ↔ IsLeftRegularElem (1 - b) := by
  rw [isLeftRegularElem_iff, isLeftRegularElem_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨_, isLeftRegularElem_one_sub_witness_of_intertwine hn hab hba hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, isLeftRegularElem_one_sub_witness_symm_of_intertwine hn hab hba hy⟩⟩
/-- Forward witness transferring right regularity of $1 - a$ to $1 - b$. -/
theorem isRightRegularElem_one_sub_witness_of_intertwine {a b x : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx : (1 - a) ^ 2 * x = 1 - a) :
    (1 - b) ^ 2 * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i + a ^ n * x * b ^ n) = 1 - b :=
  intertwining_rightRegular_witness (one_sub_intertwine_left hba) (one_sub_intertwine_right hab)
    (one_sub_mul_sum_Icc hn hab) hx
/-- Converse witness transferring right regularity of $1 - b$ to $1 - a$. -/
theorem isRightRegularElem_one_sub_witness_symm_of_intertwine {a b y : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy : (1 - b) ^ 2 * y = 1 - b) :
    (1 - a) ^ 2 * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i + b ^ n * y * a ^ n) = 1 - a :=
  isRightRegularElem_one_sub_witness_of_intertwine hn hba hab hy
/-- Equivalence of right regularity of $1 - a$ and $1 - b$ under power intertwining. -/
theorem isRightRegularElem_one_sub_iff_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsRightRegularElem (1 - a) ↔ IsRightRegularElem (1 - b) := by
  rw [isRightRegularElem_iff, isRightRegularElem_iff]
  exact ⟨fun ⟨_, hx⟩ ↦ ⟨_, isRightRegularElem_one_sub_witness_of_intertwine hn hab hba hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, isRightRegularElem_one_sub_witness_symm_of_intertwine hn hab hba hy⟩⟩
/-- Forward witness transferring left strong $\pi$-regularity of $1 - a$ to $1 - b$. -/
theorem isLeftStronglyPiRegularElem_one_sub_witness_of_intertwine {a b x : R} {n p : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx1 : (1 - a) * x * (1 - a) = x * (1 - a) ^ 2)
    (hx2 : x * (1 - a) ^ (p + 1) = (1 - a) ^ p) :
    let y := 1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i + a ^ n * x * b ^ n
    (1 - b) * y * (1 - b) = y * (1 - b) ^ 2 ∧ y * (1 - b) ^ (p + 1) = (1 - b) ^ p :=
  intertwining_leftStronglyPiRegular_witness (one_sub_intertwine_left hba)
    (one_sub_intertwine_right hab) (sum_Icc_mul_one_sub hn hab) (one_sub_mul_sum_Icc hn hab)
    hx1 hx2
/-- Converse witness transferring left strong $\pi$-regularity of $1 - b$ to $1 - a$. -/
theorem isLeftStronglyPiRegularElem_one_sub_witness_symm_of_intertwine {a b y : R} {n p : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy1 : (1 - b) * y * (1 - b) = y * (1 - b) ^ 2)
    (hy2 : y * (1 - b) ^ (p + 1) = (1 - b) ^ p) :
    let x := 1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i + b ^ n * y * a ^ n
    (1 - a) * x * (1 - a) = x * (1 - a) ^ 2 ∧ x * (1 - a) ^ (p + 1) = (1 - a) ^ p :=
  isLeftStronglyPiRegularElem_one_sub_witness_of_intertwine hn hba hab hy1 hy2
/-- Equivalence of left strong $\pi$-regularity of $1 - a$ and $1 - b$. -/
theorem isLeftStronglyPiRegularElem_one_sub_iff_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsLeftStronglyPiRegularElem (1 - a) ↔ IsLeftStronglyPiRegularElem (1 - b) := by
  rw [isLeftStronglyPiRegularElem_iff, isLeftStronglyPiRegularElem_iff]
  exact ⟨fun ⟨_, p, h1, h2⟩ ↦
      ⟨_, p, isLeftStronglyPiRegularElem_one_sub_witness_of_intertwine hn hab hba h1 h2⟩,
    fun ⟨_, p, h1, h2⟩ ↦
      ⟨_, p, isLeftStronglyPiRegularElem_one_sub_witness_symm_of_intertwine hn hab hba h1 h2⟩⟩
/-- Forward witness transferring right strong $\pi$-regularity of $1 - a$ to $1 - b$. -/
theorem isRightStronglyPiRegularElem_one_sub_witness_of_intertwine {a b x : R} {n q : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx1 : (1 - a) * x * (1 - a) = (1 - a) ^ 2 * x)
    (hx2 : (1 - a) ^ (q + 1) * x = (1 - a) ^ q) :
    let y := 1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i + a ^ n * x * b ^ n
    (1 - b) * y * (1 - b) = (1 - b) ^ 2 * y ∧ (1 - b) ^ (q + 1) * y = (1 - b) ^ q :=
  intertwining_rightStronglyPiRegular_witness (one_sub_intertwine_left hba)
    (one_sub_intertwine_right hab) (sum_Icc_mul_one_sub hn hab) (one_sub_mul_sum_Icc hn hab)
    hx1 hx2
/-- Converse witness transferring right strong $\pi$-regularity of $1 - b$ to $1 - a$. -/
theorem isRightStronglyPiRegularElem_one_sub_witness_symm_of_intertwine {a b y : R} {n q : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy1 : (1 - b) * y * (1 - b) = (1 - b) ^ 2 * y)
    (hy2 : (1 - b) ^ (q + 1) * y = (1 - b) ^ q) :
    let x := 1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i + b ^ n * y * a ^ n
    (1 - a) * x * (1 - a) = (1 - a) ^ 2 * x ∧ (1 - a) ^ (q + 1) * x = (1 - a) ^ q :=
  isRightStronglyPiRegularElem_one_sub_witness_of_intertwine hn hba hab hy1 hy2
/-- Equivalence of right strong $\pi$-regularity of $1 - a$ and $1 - b$. -/
theorem isRightStronglyPiRegularElem_one_sub_iff_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsRightStronglyPiRegularElem (1 - a) ↔ IsRightStronglyPiRegularElem (1 - b) := by
  rw [isRightStronglyPiRegularElem_iff, isRightStronglyPiRegularElem_iff]
  exact ⟨fun ⟨_, q, h1, h2⟩ ↦
      ⟨_, q, isRightStronglyPiRegularElem_one_sub_witness_of_intertwine hn hab hba h1 h2⟩,
    fun ⟨_, q, h1, h2⟩ ↦
      ⟨_, q, isRightStronglyPiRegularElem_one_sub_witness_symm_of_intertwine hn hab hba h1 h2⟩⟩

end RegularityAndStrongPi

/-! ### Theorems 4.3 and 4.4: One-sided Drazin and group inverses, plus Erratum 4 -/

section DrazinAndGroup

variable {R : Type*} [Ring R]

/-- Forward explicit left Drazin inverse of $1 - b$ from a left Drazin inverse $x$ of $1 - a$. -/
theorem isLeftDrazinInverseOf_one_sub_witness_of_intertwine {a b x : R} {n k : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx : IsLeftDrazinInverseOf (1 - a) x k) :
    let p := 1 - x * (1 - a)
    let r := ∑ i ∈ Finset.range k, (1 - a ^ (2 * n)) ^ i
    IsLeftDrazinInverseOf (1 - b)
      ((1 - a ^ n * r * p * b ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) +
        a ^ n * x * b ^ n) k := by
  intro p r
  rw [show r = ∑ i ∈ Finset.range k, (1 - b ^ n * a ^ n) ^ i by
    simp [r, pow_mul_pow_eq_two_mul hba]]
  exact intertwining_leftDrazin_witness' (one_sub_intertwine_left hba)
    (one_sub_intertwine_right hab) (pow_mul_sum_Icc_eq hn hba) (sum_Icc_mul_pow_eq hn hab)
    (sum_Icc_mul_one_sub hn hba) (sum_Icc_mul_one_sub hn hab) (one_sub_mul_sum_Icc hn hab)
    (commute_sum_Icc_of_commute_one_sub hn) hx
/-- Repaired converse left Drazin inverse of $1 - a$ from $y$ using $+ b^n y a^n$. -/
theorem isLeftDrazinInverseOf_one_sub_witness_symm_of_intertwine {a b y : R} {n k : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy : IsLeftDrazinInverseOf (1 - b) y k) :
    let p' := 1 - y * (1 - b)
    let r' := ∑ i ∈ Finset.range k, (1 - b ^ (2 * n)) ^ i
    IsLeftDrazinInverseOf (1 - a)
      ((1 - b ^ n * p' * r' * a ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) +
        b ^ n * y * a ^ n) k := by
  intro p' r'
  rw [show r' = ∑ i ∈ Finset.range k, (1 - a ^ n * b ^ n) ^ i by
    simp [r', pow_mul_pow_eq_two_mul hab]]
  exact intertwining_leftDrazin_witness (one_sub_intertwine_left hab)
    (one_sub_intertwine_right hba) (pow_mul_sum_Icc_eq hn hab) (sum_Icc_mul_pow_eq hn hba)
    (sum_Icc_mul_one_sub hn hab) (sum_Icc_mul_one_sub hn hba) (one_sub_mul_sum_Icc hn hba)
    (commute_sum_Icc_of_commute_one_sub hn) hy
/-- Forward explicit right Drazin inverse of $1 - b$ from $x$ for $1 - a$. -/
theorem isRightDrazinInverseOf_one_sub_witness_of_intertwine {a b x : R} {n k : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx : IsRightDrazinInverseOf (1 - a) x k) :
    let p := 1 - (1 - a) * x
    let r := ∑ i ∈ Finset.range k, (1 - a ^ (2 * n)) ^ i
    IsRightDrazinInverseOf (1 - b)
      ((1 - a ^ n * r * p * b ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) +
        a ^ n * x * b ^ n) k := by
  intro p r
  rw [show r = ∑ i ∈ Finset.range k, (1 - b ^ n * a ^ n) ^ i by
    simp [r, pow_mul_pow_eq_two_mul hba]]
  exact intertwining_rightDrazin_witness' (one_sub_intertwine_left hba)
    (one_sub_intertwine_right hab) (pow_mul_sum_Icc_eq hn hba) (sum_Icc_mul_pow_eq hn hab)
    (one_sub_mul_sum_Icc hn hba) (sum_Icc_mul_one_sub hn hab) (one_sub_mul_sum_Icc hn hab)
    (commute_sum_Icc_of_commute_one_sub hn) hx
/-- Repaired converse right Drazin inverse of $1 - a$ from $y$ using $+ b^n y a^n$. -/
theorem isRightDrazinInverseOf_one_sub_witness_symm_of_intertwine {a b y : R} {n k : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy : IsRightDrazinInverseOf (1 - b) y k) :
    let p' := 1 - (1 - b) * y
    let r' := ∑ i ∈ Finset.range k, (1 - b ^ (2 * n)) ^ i
    IsRightDrazinInverseOf (1 - a)
      ((1 - b ^ n * p' * r' * a ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) +
        b ^ n * y * a ^ n) k := by
  intro p' r'
  rw [show r' = ∑ i ∈ Finset.range k, (1 - a ^ n * b ^ n) ^ i by
    simp [r', pow_mul_pow_eq_two_mul hab]]
  exact intertwining_rightDrazin_witness (one_sub_intertwine_left hab)
    (one_sub_intertwine_right hba) (pow_mul_sum_Icc_eq hn hab) (sum_Icc_mul_pow_eq hn hba)
    (one_sub_mul_sum_Icc hn hab) (sum_Icc_mul_one_sub hn hba) (one_sub_mul_sum_Icc hn hba)
    (commute_sum_Icc_of_commute_one_sub hn) hy
/-- Fixed-index equivalence for left Drazin invertibility of $1 - a$ and $1 - b$. -/
theorem exists_isLeftDrazinInverseOf_one_sub_iff_of_intertwine {a b : R} {n k : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    (∃ x : R, IsLeftDrazinInverseOf (1 - a) x k) ↔
      (∃ y : R, IsLeftDrazinInverseOf (1 - b) y k) :=
  ⟨fun ⟨_, hx⟩ ↦ ⟨_, isLeftDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, isLeftDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy⟩⟩
/-- Fixed-index equivalence for right Drazin invertibility of $1 - a$ and $1 - b$. -/
theorem exists_isRightDrazinInverseOf_one_sub_iff_of_intertwine {a b : R} {n k : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    (∃ x : R, IsRightDrazinInverseOf (1 - a) x k) ↔
      (∃ y : R, IsRightDrazinInverseOf (1 - b) y k) :=
  ⟨fun ⟨_, hx⟩ ↦ ⟨_, isRightDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, isRightDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy⟩⟩
/-- Equivalence of left Drazin invertibility of $1 - a$ and $1 - b$. -/
theorem isLeftDrazinInvertible_one_sub_iff_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsLeftDrazinInvertible (1 - a) ↔ IsLeftDrazinInvertible (1 - b) := by
  rw [isLeftDrazinInvertible_iff, isLeftDrazinInvertible_iff]
  exact ⟨fun ⟨_, k, hx⟩ ↦ ⟨_, k, isLeftDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx⟩,
    fun ⟨_, k, hy⟩ ↦
      ⟨_, k, isLeftDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy⟩⟩
/-- Equivalence of right Drazin invertibility of $1 - a$ and $1 - b$. -/
theorem isRightDrazinInvertible_one_sub_iff_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsRightDrazinInvertible (1 - a) ↔ IsRightDrazinInvertible (1 - b) := by
  rw [isRightDrazinInvertible_iff, isRightDrazinInvertible_iff]
  exact ⟨fun ⟨_, k, hx⟩ ↦
      ⟨_, k, isRightDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx⟩,
    fun ⟨_, k, hy⟩ ↦
      ⟨_, k, isRightDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy⟩⟩
/-- Equality of left Drazin indices of $1 - a$ and $1 - b$ under power intertwining. -/
theorem leftDrazinIndex_one_sub_eq_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    leftDrazinIndex (1 - a) = leftDrazinIndex (1 - b) := by
  by_cases ha : IsLeftDrazinInvertible (1 - a)
  · have hb := (isLeftDrazinInvertible_one_sub_iff_of_intertwine hn hab hba).mp ha
    have ⟨_, hx⟩ := ha.exists_isLeftDrazinInverseOf_leftDrazinIndex
    have ⟨_, hy⟩ := hb.exists_isLeftDrazinInverseOf_leftDrazinIndex
    exact le_antisymm
      (isLeftDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy).leftDrazinIndex_le
      (isLeftDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx).leftDrazinIndex_le
  · rw [leftDrazinIndex_eq_zero_of_not_isLeftDrazinInvertible ha,
      leftDrazinIndex_eq_zero_of_not_isLeftDrazinInvertible
        (mt (isLeftDrazinInvertible_one_sub_iff_of_intertwine hn hab hba).mpr ha)]
/-- Equality of right Drazin indices of $1 - a$ and $1 - b$ under power intertwining. -/
theorem rightDrazinIndex_one_sub_eq_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    rightDrazinIndex (1 - a) = rightDrazinIndex (1 - b) := by
  by_cases ha : IsRightDrazinInvertible (1 - a)
  · have hb := (isRightDrazinInvertible_one_sub_iff_of_intertwine hn hab hba).mp ha
    have ⟨_, hx⟩ := ha.exists_isRightDrazinInverseOf_rightDrazinIndex
    have ⟨_, hy⟩ := hb.exists_isRightDrazinInverseOf_rightDrazinIndex
    exact le_antisymm
      (isRightDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy).rightDrazinIndex_le
      (isRightDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx).rightDrazinIndex_le
  · rw [rightDrazinIndex_eq_zero_of_not_isRightDrazinInvertible ha,
      rightDrazinIndex_eq_zero_of_not_isRightDrazinInvertible
        (mt (isRightDrazinInvertible_one_sub_iff_of_intertwine hn hab hba).mpr ha)]
/-- Sharp repaired forward witness for left group inverses using $p = 1 - x (1 - a)$. -/
theorem isLeftGroupInverse_one_sub_witness_of_intertwine {a b x : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx : IsLeftDrazinInverseOf (1 - a) x 1) :
    let p := 1 - x * (1 - a)
    IsLeftDrazinInverseOf (1 - b)
      ((1 - a ^ n * p * b ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) +
        a ^ n * x * b ^ n) 1 := by
  simpa using isLeftDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx
/-- Sharp repaired converse witness for left group inverses using $+ b^n y a^n$. -/
theorem isLeftGroupInverse_one_sub_witness_symm_of_intertwine {a b y : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy : IsLeftDrazinInverseOf (1 - b) y 1) :
    let p' := 1 - y * (1 - b)
    IsLeftDrazinInverseOf (1 - a)
      ((1 - b ^ n * p' * a ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) +
        b ^ n * y * a ^ n) 1 := by
  simpa using isLeftDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy
/-- Sharp repaired forward witness for right group inverses using $p = 1 - (1 - a) x$. -/
theorem isRightGroupInverse_one_sub_witness_of_intertwine {a b x : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx : IsRightDrazinInverseOf (1 - a) x 1) :
    let p := 1 - (1 - a) * x
    IsRightDrazinInverseOf (1 - b)
      ((1 - a ^ n * p * b ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) +
        a ^ n * x * b ^ n) 1 := by
  simpa using isRightDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx
/-- Sharp repaired converse witness for right group inverses using $+ b^n y a^n$. -/
theorem isRightGroupInverse_one_sub_witness_symm_of_intertwine {a b y : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy : IsRightDrazinInverseOf (1 - b) y 1) :
    let p' := 1 - (1 - b) * y
    IsRightDrazinInverseOf (1 - a)
      ((1 - b ^ n * p' * a ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) +
        b ^ n * y * a ^ n) 1 := by
  simpa using isRightDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy
/-- Equivalence of left group invertibility of $1 - a$ and $1 - b$. -/
theorem isLeftGroupInvertible_one_sub_iff_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsLeftGroupInvertible (1 - a) ↔ IsLeftGroupInvertible (1 - b) := by
  rw [isLeftGroupInvertible_iff, isLeftGroupInvertible_iff]
  exact exists_isLeftDrazinInverseOf_one_sub_iff_of_intertwine hn hab hba
/-- Equivalence of right group invertibility of $1 - a$ and $1 - b$. -/
theorem isRightGroupInvertible_one_sub_iff_of_intertwine {a b : R} {n : ℕ} (hn : 1 ≤ n)
    (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsRightGroupInvertible (1 - a) ↔ IsRightGroupInvertible (1 - b) := by
  rw [isRightGroupInvertible_iff, isRightGroupInvertible_iff]
  exact exists_isRightDrazinInverseOf_one_sub_iff_of_intertwine hn hab hba

end DrazinAndGroup

section Erratum4Disproofs

/-- Complex counterexample at $a = b = 1, n = 1, x = 0$ showing $p = x (1 - a)$ yields
$y = 2$, failing both left and right group inverse axioms for $1 - b$. -/
theorem thm_4_4_p_erratum_counterexample :
    ∃ a b x : ℂ, ∃ n : ℕ, 1 ≤ n ∧
      a * b ^ n = b ^ (n + 1) ∧ b * a ^ n = a ^ (n + 1) ∧
      IsLeftDrazinInverseOf (1 - a) x 1 ∧
      IsRightDrazinInverseOf (1 - a) x 1 ∧
      let p := x * (1 - a)
      let y := (1 - a ^ n * p * b ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) +
        a ^ n * x * b ^ n
      y = 2 ∧ ¬ IsLeftDrazinInverseOf (1 - b) y 1 ∧ ¬ IsRightDrazinInverseOf (1 - b) y 1 := by
  refine ⟨1, 1, 0, 1, le_rfl, by norm_num, by norm_num, by simp [isLeftDrazinInverseOf_iff],
    by simp [isRightDrazinInverseOf_iff], ?_⟩
  dsimp only
  refine ⟨by norm_num, fun hL ↦ ?_, fun hR ↦ ?_⟩
  · have h0 := (isLeftDrazinInverseOf_iff.mp hL).2.1; norm_num at h0
  · have h0 := (isRightDrazinInverseOf_iff.mp hR).2.1; norm_num at h0
/-- Universal refutation over complex Banach algebras of the formula with $p = x (1 - a)$. -/
theorem not_thm_4_4_p_erratum :
    ¬ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
      (a b x : A) (n : ℕ), 1 ≤ n →
      a * b ^ n = b ^ (n + 1) → b * a ^ n = a ^ (n + 1) →
      IsLeftDrazinInverseOf (1 - a) x 1 →
      let p := x * (1 - a)
      let y := (1 - a ^ n * p * b ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) +
        a ^ n * x * b ^ n
      IsLeftDrazinInverseOf (1 - b) y 1 := fun H ↦ by
  obtain ⟨a, b, x, n, hn, hab, hba, hxL, _, _, hyL, _⟩ := thm_4_4_p_erratum_counterexample
  exact hyL (H ℂ a b x n hn hab hba hxL)
/-- Complex counterexample at $a = b = 1, n = 1, y = 0, x = 1$ refuting $+ b^n x a^n$ across
Drazin, group, and generalized Drazin inverses. -/
theorem converse_plus_b_pow_x_erratum_counterexample :
    ∃ a b y x : ℂ, ∃ n : ℕ, 1 ≤ n ∧
      a * b ^ n = b ^ (n + 1) ∧ b * a ^ n = a ^ (n + 1) ∧
      IsLeftDrazinInverseOf (1 - b) y 1 ∧
      IsRightDrazinInverseOf (1 - b) y 1 ∧
      IsLeftGeneralizedDrazinInverseOf (1 - b) y ∧
      IsRightGeneralizedDrazinInverseOf (1 - b) y ∧
      let p' := 1 - y * (1 - b)
      let r' := ∑ i ∈ Finset.range 1, (1 - b ^ (2 * n)) ^ i
      let wInv' := Ring.inverse (1 - p' * (1 - b ^ (2 * n)))
      let xD := (1 - b ^ n * p' * r' * a ^ n) *
        (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) + b ^ n * x * a ^ n
      let xG := (1 - b ^ n * p' * a ^ n) *
        (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) + b ^ n * x * a ^ n
      let xGD := (1 - b ^ n * p' * wInv' * a ^ n) *
        (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) + b ^ n * x * a ^ n
      xD = 1 ∧ xG = 1 ∧ xGD = 1 ∧
      (∀ k : ℕ, ¬ IsLeftDrazinInverseOf (1 - a) xD k ∧
        ¬ IsRightDrazinInverseOf (1 - a) xD k) ∧
      ¬ IsLeftDrazinInverseOf (1 - a) xG 1 ∧ ¬ IsRightDrazinInverseOf (1 - a) xG 1 ∧
      ¬ IsLeftGeneralizedDrazinInverseOf (1 - a) xGD ∧
      ¬ IsRightGeneralizedDrazinInverseOf (1 - a) xGD := by
  refine ⟨1, 1, 0, 1, 1, le_rfl, by norm_num, by norm_num, by simp [isLeftDrazinInverseOf_iff],
    by simp [isRightDrazinInverseOf_iff], by simp [isLeftGeneralizedDrazinInverseOf_iff],
    by simp [isRightGeneralizedDrazinInverseOf_iff], ?_⟩
  dsimp only
  have hxD : ((1 : ℂ) - 1 ^ 1 * (1 - 0 * (1 - 1)) *
      (∑ i ∈ Finset.range 1, (1 - (1 : ℂ) ^ (2 * 1)) ^ i) * 1 ^ 1) *
      (1 + ∑ i ∈ Finset.Icc 1 (2 * 1 - 1), (1 : ℂ) ^ i) + 1 ^ 1 * 1 * 1 ^ 1 = 1 := by norm_num
  have hxG : ((1 : ℂ) - 1 ^ 1 * (1 - 0 * (1 - 1)) * 1 ^ 1) *
      (1 + ∑ i ∈ Finset.Icc 1 (2 * 1 - 1), (1 : ℂ) ^ i) + 1 ^ 1 * 1 * 1 ^ 1 = 1 := by norm_num
  have hxGD : ((1 : ℂ) - 1 ^ 1 * (1 - 0 * (1 - 1)) *
      Ring.inverse (1 - (1 - 0 * (1 - 1)) * (1 - (1 : ℂ) ^ (2 * 1))) * 1 ^ 1) *
      (1 + ∑ i ∈ Finset.Icc 1 (2 * 1 - 1), (1 : ℂ) ^ i) + 1 ^ 1 * 1 * 1 ^ 1 = 1 := by
    rw [show Ring.inverse (1 - (1 - 0 * (1 - 1)) * (1 - (1 : ℂ) ^ (2 * 1))) = 1 by norm_num]
    norm_num
  exact ⟨hxD, hxG, hxGD,
    fun _ ↦ ⟨fun hL ↦ by simpa [hxD] using (isLeftDrazinInverseOf_iff.mp hL).2.1,
      fun hR ↦ by simpa [hxD] using (isRightDrazinInverseOf_iff.mp hR).2.1⟩,
    fun hL ↦ by simpa [hxG] using (isLeftDrazinInverseOf_iff.mp hL).2.1,
    fun hR ↦ by simpa [hxG] using (isRightDrazinInverseOf_iff.mp hR).2.1,
    fun hL ↦ by simpa [hxGD] using hL.sq_mul, fun hR ↦ by simpa [hxGD] using hR.mul_sq⟩
/-- Universal refutation over complex Banach algebras of the $+ b^n x a^n$ converse. -/
theorem not_converse_plus_b_pow_x_erratum :
    ¬ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
      (a b y x : A) (n k : ℕ), 1 ≤ n →
      a * b ^ n = b ^ (n + 1) → b * a ^ n = a ^ (n + 1) →
      IsLeftDrazinInverseOf (1 - b) y k →
      let p' := 1 - y * (1 - b)
      let r' := ∑ i ∈ Finset.range k, (1 - b ^ (2 * n)) ^ i
      IsLeftDrazinInverseOf (1 - a)
        ((1 - b ^ n * p' * r' * a ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) +
          b ^ n * x * a ^ n) k := fun H ↦ by
  obtain ⟨a, b, y, x, n, hn, hab, hba, hyL, _, _, _, _, _, _, hbadD, _⟩ :=
    converse_plus_b_pow_x_erratum_counterexample
  exact (hbadD 1).1 (H ℂ a b y x n 1 hn hab hba hyL)

end Erratum4Disproofs

/-! ### Theorem 4.5: One-sided generalized Drazin inverses under intertwining -/

section GeneralizedDrazin

variable {A : Type*} [NormedRing A] [CompleteSpace A]

/-- Invertibility of $1 - (1 - x (1 - a)) (1 - a^{2n})$ when $x$ is a left generalized Drazin
inverse of $1 - a$ and $1 \le n$. -/
theorem isUnit_one_sub_defect_one_sub_left {a x : A} {n : ℕ} (hn : 1 ≤ n)
    (hx : IsLeftGeneralizedDrazinInverseOf (1 - a) x) :
    IsUnit (1 - (1 - x * (1 - a)) * (1 - a ^ (2 * n))) := by
  rw [← one_sub_mul_sum_Icc_self a hn, ← mul_assoc]
  exact isUnit_one_sub_defect_mul_left (commute_sum_Icc_of_commute_one_sub hn) hx
/-- Invertibility of $1 - (1 - (1 - a) x) (1 - a^{2n})$ when $x$ is a right generalized Drazin
inverse of $1 - a$ and $1 \le n$. -/
theorem isUnit_one_sub_defect_one_sub_right {a x : A} {n : ℕ} (hn : 1 ≤ n)
    (hx : IsRightGeneralizedDrazinInverseOf (1 - a) x) :
    IsUnit (1 - (1 - (1 - a) * x) * (1 - a ^ (2 * n))) := by
  rw [← one_sub_mul_sum_Icc_self a hn, ← mul_assoc]
  exact isUnit_one_sub_defect_mul_right (commute_sum_Icc_of_commute_one_sub hn) hx
/-- Forward witness transferring a left generalized Drazin inverse of $1 - a$ to $1 - b$. -/
theorem isLeftGeneralizedDrazinInverseOf_one_sub_witness_of_intertwine {a b x : A} {n : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx : IsLeftGeneralizedDrazinInverseOf (1 - a) x) :
    let p := 1 - x * (1 - a)
    let wInv := Ring.inverse (1 - p * (1 - a ^ (2 * n)))
    IsLeftGeneralizedDrazinInverseOf (1 - b)
      ((1 - a ^ n * wInv * p * b ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) +
        a ^ n * x * b ^ n) := by
  intro p wInv
  have hbase := intertwining_leftGeneralizedDrazin_witness (one_sub_intertwine_left hba)
    (one_sub_intertwine_right hab) (pow_mul_sum_Icc_eq hn hba) (sum_Icc_mul_pow_eq hn hab)
    (sum_Icc_mul_one_sub hn hba) (sum_Icc_mul_one_sub hn hab)
    (commute_sum_Icc_of_commute_one_sub hn) hx
  have hswap : wInv * p = p * wInv := commute_inverse_one_sub_defect
    (commute_one_sub_pow_of_commute_one_sub n hx.commute_one_sub_mul)
    (isUnit_one_sub_defect_one_sub_left hn hx)
  dsimp only at hbase; rw [mul_assoc p (1 - a) _, one_sub_mul_sum_Icc_self a hn] at hbase
  rwa [show a ^ n * wInv * p = a ^ n * p * wInv by rw [mul_assoc (a ^ n), hswap, ← mul_assoc]]
/-- Forward witness transferring a right generalized Drazin inverse of $1 - a$ to $1 - b$. -/
theorem isRightGeneralizedDrazinInverseOf_one_sub_witness_of_intertwine {a b x : A} {n : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hx : IsRightGeneralizedDrazinInverseOf (1 - a) x) :
    let p := 1 - (1 - a) * x
    let wInv := Ring.inverse (1 - p * (1 - a ^ (2 * n)))
    IsRightGeneralizedDrazinInverseOf (1 - b)
      ((1 - a ^ n * wInv * p * b ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), b ^ i) +
        a ^ n * x * b ^ n) := by
  intro p wInv
  have hbase := intertwining_rightGeneralizedDrazin_witness (one_sub_intertwine_left hba)
    (one_sub_intertwine_right hab) (pow_mul_sum_Icc_eq hn hba) (sum_Icc_mul_pow_eq hn hab)
    (one_sub_mul_sum_Icc hn hba) (one_sub_mul_sum_Icc hn hab)
    (commute_sum_Icc_of_commute_one_sub hn) hx
  have hswap : wInv * p = p * wInv := commute_inverse_one_sub_defect
    (commute_one_sub_pow_of_commute_one_sub n hx.commute_one_sub_mul)
    (isUnit_one_sub_defect_one_sub_right hn hx)
  dsimp only at hbase; rw [mul_assoc p (1 - a) _, one_sub_mul_sum_Icc_self a hn] at hbase
  rwa [show a ^ n * wInv * p = a ^ n * p * wInv by rw [mul_assoc (a ^ n), hswap, ← mul_assoc]]
/-- Repaired converse left generalized Drazin witness using $+ b^n y a^n$. -/
theorem isLeftGeneralizedDrazinInverseOf_one_sub_witness_symm_of_intertwine {a b y : A} {n : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy : IsLeftGeneralizedDrazinInverseOf (1 - b) y) :
    let p' := 1 - y * (1 - b)
    let wInv' := Ring.inverse (1 - p' * (1 - b ^ (2 * n)))
    IsLeftGeneralizedDrazinInverseOf (1 - a)
      ((1 - b ^ n * p' * wInv' * a ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) +
        b ^ n * y * a ^ n) := by
  intro p' wInv'
  have hbase := intertwining_leftGeneralizedDrazin_witness (one_sub_intertwine_left hab)
    (one_sub_intertwine_right hba) (pow_mul_sum_Icc_eq hn hab) (sum_Icc_mul_pow_eq hn hba)
    (sum_Icc_mul_one_sub hn hab) (sum_Icc_mul_one_sub hn hba)
    (commute_sum_Icc_of_commute_one_sub hn) hy
  dsimp only at hbase; rwa [mul_assoc p' (1 - b) _, one_sub_mul_sum_Icc_self b hn] at hbase
/-- Repaired converse right generalized Drazin witness using $+ b^n y a^n$. -/
theorem isRightGeneralizedDrazinInverseOf_one_sub_witness_symm_of_intertwine {a b y : A} {n : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1))
    (hy : IsRightGeneralizedDrazinInverseOf (1 - b) y) :
    let p' := 1 - (1 - b) * y
    let wInv' := Ring.inverse (1 - p' * (1 - b ^ (2 * n)))
    IsRightGeneralizedDrazinInverseOf (1 - a)
      ((1 - b ^ n * p' * wInv' * a ^ n) * (1 + ∑ i ∈ Finset.Icc 1 (2 * n - 1), a ^ i) +
        b ^ n * y * a ^ n) := by
  intro p' wInv'
  have hbase := intertwining_rightGeneralizedDrazin_witness (one_sub_intertwine_left hab)
    (one_sub_intertwine_right hba) (pow_mul_sum_Icc_eq hn hab) (sum_Icc_mul_pow_eq hn hba)
    (one_sub_mul_sum_Icc hn hab) (one_sub_mul_sum_Icc hn hba)
    (commute_sum_Icc_of_commute_one_sub hn) hy
  dsimp only at hbase; rwa [mul_assoc p' (1 - b) _, one_sub_mul_sum_Icc_self b hn] at hbase
/-- Equivalence of left generalized Drazin invertibility of $1 - a$ and $1 - b$. -/
theorem isLeftGeneralizedDrazinInvertible_one_sub_iff_of_intertwine {a b : A} {n : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsLeftGeneralizedDrazinInvertible (1 - a) ↔ IsLeftGeneralizedDrazinInvertible (1 - b) := by
  rw [isLeftGeneralizedDrazinInvertible_iff, isLeftGeneralizedDrazinInvertible_iff]
  exact ⟨fun ⟨_, hx⟩ ↦
      ⟨_, isLeftGeneralizedDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx⟩,
    fun ⟨_, hy⟩ ↦
      ⟨_, isLeftGeneralizedDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy⟩⟩
/-- Equivalence of right generalized Drazin invertibility of $1 - a$ and $1 - b$. -/
theorem isRightGeneralizedDrazinInvertible_one_sub_iff_of_intertwine {a b : A} {n : ℕ}
    (hn : 1 ≤ n) (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    IsRightGeneralizedDrazinInvertible (1 - a) ↔ IsRightGeneralizedDrazinInvertible (1 - b) := by
  rw [isRightGeneralizedDrazinInvertible_iff, isRightGeneralizedDrazinInvertible_iff]
  exact ⟨fun ⟨_, hx⟩ ↦
      ⟨_, isRightGeneralizedDrazinInverseOf_one_sub_witness_of_intertwine hn hab hba hx⟩,
    fun ⟨_, hy⟩ ↦
      ⟨_, isRightGeneralizedDrazinInverseOf_one_sub_witness_symm_of_intertwine hn hab hba hy⟩⟩

end GeneralizedDrazin

/-! ### Remark 4.6: Four-element equivalence under $a c (d b)^n = (d b)^{n+1}$ -/

section FourElementIntertwining

variable {R : Type*} [Ring R] {A : Type*} [NormedRing A] [CompleteSpace A]

/-- Equivalence of left Drazin invertibility of $1 - a c$ and $1 - b d$. -/
theorem isLeftDrazinInvertible_one_sub_mul_iff_of_intertwine {a b c d : R} {n : ℕ}
    (hn : 1 ≤ n) (h1 : a * c * (d * b) ^ n = (d * b) ^ (n + 1))
    (h2 : d * b * (a * c) ^ n = (a * c) ^ (n + 1)) :
    IsLeftDrazinInvertible (1 - a * c) ↔ IsLeftDrazinInvertible (1 - b * d) :=
  (isLeftDrazinInvertible_one_sub_iff_of_intertwine hn h1 h2).trans
    (isLeftDrazinInvertible_one_sub_mul_comm d b)
/-- Equivalence of right Drazin invertibility of $1 - a c$ and $1 - b d$. -/
theorem isRightDrazinInvertible_one_sub_mul_iff_of_intertwine {a b c d : R} {n : ℕ}
    (hn : 1 ≤ n) (h1 : a * c * (d * b) ^ n = (d * b) ^ (n + 1))
    (h2 : d * b * (a * c) ^ n = (a * c) ^ (n + 1)) :
    IsRightDrazinInvertible (1 - a * c) ↔ IsRightDrazinInvertible (1 - b * d) :=
  (isRightDrazinInvertible_one_sub_iff_of_intertwine hn h1 h2).trans
    (isRightDrazinInvertible_one_sub_mul_comm d b)
/-- Equality of left Drazin indices of $1 - a c$ and $1 - b d$ under power intertwining. -/
theorem leftDrazinIndex_one_sub_mul_eq_of_intertwine {a b c d : R} {n : ℕ}
    (hn : 1 ≤ n) (h1 : a * c * (d * b) ^ n = (d * b) ^ (n + 1))
    (h2 : d * b * (a * c) ^ n = (a * c) ^ (n + 1)) :
    leftDrazinIndex (1 - a * c) = leftDrazinIndex (1 - b * d) :=
  (leftDrazinIndex_one_sub_eq_of_intertwine hn h1 h2).trans (leftDrazinIndex_one_sub_mul_comm d b)
/-- Equality of right Drazin indices of $1 - a c$ and $1 - b d$ under power intertwining. -/
theorem rightDrazinIndex_one_sub_mul_eq_of_intertwine {a b c d : R} {n : ℕ}
    (hn : 1 ≤ n) (h1 : a * c * (d * b) ^ n = (d * b) ^ (n + 1))
    (h2 : d * b * (a * c) ^ n = (a * c) ^ (n + 1)) :
    rightDrazinIndex (1 - a * c) = rightDrazinIndex (1 - b * d) :=
  (rightDrazinIndex_one_sub_eq_of_intertwine hn h1 h2).trans (rightDrazinIndex_one_sub_mul_comm d b)
/-- Equivalence of left group invertibility of $1 - a c$ and $1 - b d$. -/
theorem isLeftGroupInvertible_one_sub_mul_iff_of_intertwine {a b c d : R} {n : ℕ}
    (hn : 1 ≤ n) (h1 : a * c * (d * b) ^ n = (d * b) ^ (n + 1))
    (h2 : d * b * (a * c) ^ n = (a * c) ^ (n + 1)) :
    IsLeftGroupInvertible (1 - a * c) ↔ IsLeftGroupInvertible (1 - b * d) :=
  (isLeftGroupInvertible_one_sub_iff_of_intertwine hn h1 h2).trans
    (isLeftGroupInvertible_one_sub_mul_comm d b)
/-- Equivalence of right group invertibility of $1 - a c$ and $1 - b d$. -/
theorem isRightGroupInvertible_one_sub_mul_iff_of_intertwine {a b c d : R} {n : ℕ}
    (hn : 1 ≤ n) (h1 : a * c * (d * b) ^ n = (d * b) ^ (n + 1))
    (h2 : d * b * (a * c) ^ n = (a * c) ^ (n + 1)) :
    IsRightGroupInvertible (1 - a * c) ↔ IsRightGroupInvertible (1 - b * d) :=
  (isRightGroupInvertible_one_sub_iff_of_intertwine hn h1 h2).trans
    (isRightGroupInvertible_one_sub_mul_comm d b)
/-- Equivalence of left generalized Drazin invertibility of $1 - a c$ and $1 - b d$. -/
theorem isLeftGeneralizedDrazinInvertible_one_sub_mul_iff_of_intertwine {a b c d : A} {n : ℕ}
    (hn : 1 ≤ n) (h1 : a * c * (d * b) ^ n = (d * b) ^ (n + 1))
    (h2 : d * b * (a * c) ^ n = (a * c) ^ (n + 1)) :
    IsLeftGeneralizedDrazinInvertible (1 - a * c) ↔
      IsLeftGeneralizedDrazinInvertible (1 - b * d) :=
  (isLeftGeneralizedDrazinInvertible_one_sub_iff_of_intertwine hn h1 h2).trans
    (isLeftGeneralizedDrazinInvertible_one_sub_mul_comm d b)
/-- Equivalence of right generalized Drazin invertibility of $1 - a c$ and $1 - b d$. -/
theorem isRightGeneralizedDrazinInvertible_one_sub_mul_iff_of_intertwine {a b c d : A} {n : ℕ}
    (hn : 1 ≤ n) (h1 : a * c * (d * b) ^ n = (d * b) ^ (n + 1))
    (h2 : d * b * (a * c) ^ n = (a * c) ^ (n + 1)) :
    IsRightGeneralizedDrazinInvertible (1 - a * c) ↔
      IsRightGeneralizedDrazinInvertible (1 - b * d) :=
  (isRightGeneralizedDrazinInvertible_one_sub_iff_of_intertwine hn h1 h2).trans
    (isRightGeneralizedDrazinInvertible_one_sub_mul_comm d b)

end FourElementIntertwining

/-! ### Corollary 4.7: Nonzero one-sided spectral identities under power intertwining -/

section SpectralIdentities

private lemma spectrum_diff_zero_of_intertwine_aux {R 𝕜 : Type*} [Ring R] [Field 𝕜]
    [Algebra 𝕜 R] (P : R → Prop) (hSmul : ∀ {μ : 𝕜}, μ ≠ 0 → ∀ v : R, P v → P (μ • v))
    (hIntertwine : ∀ m : ℕ, 1 ≤ m → ∀ x y : R,
      x * y ^ m = y ^ (m + 1) → y * x ^ m = x ^ (m + 1) → (P (1 - x) ↔ P (1 - y)))
    {a b : R} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    {μ : 𝕜 | ¬ P (algebraMap 𝕜 R μ - a)} \ {0} =
      {μ : 𝕜 | ¬ P (algebraMap 𝕜 R μ - b)} \ {0} := by
  rcases n with _ | m
  · rw [show a = b by simpa using hab]
  · refine Set.ext fun μ ↦ ⟨fun ⟨h1, h0⟩ ↦ ⟨?_, h0⟩, fun ⟨h1, h0⟩ ↦ ⟨?_, h0⟩⟩ <;>
    · have hinv (v : R) : P (μ • v) ↔ P v :=
        ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ h0] using hSmul (inv_ne_zero h0) _ h,
          hSmul h0 v⟩
      have hs (x : R) : algebraMap 𝕜 R μ - x = μ • (1 - μ⁻¹ • x) := by
        rw [smul_sub, ← Algebra.algebraMap_eq_smul_one, smul_smul, mul_inv_cancel₀ h0, one_smul]
      have hmul {x y : R} (h : x * y ^ (m + 1) = y ^ (m + 2)) :
          (μ⁻¹ • x) * (μ⁻¹ • y) ^ (m + 1) = (μ⁻¹ • y) ^ (m + 2) := by
        rw [smul_pow, smul_mul_smul_comm, ← pow_succ', h, ← smul_pow]
      simpa only [Set.mem_ofPred_eq, hs, hinv, hIntertwine (m + 1) (Nat.succ_pos m)
        (μ⁻¹ • a) (μ⁻¹ • b) (hmul hab) (hmul hba)] using h1
private lemma isLeftDrazinInverseOf_smul_aux {R 𝕜 : Type*} [Ring R] [Field 𝕜] [Algebra 𝕜 R]
    {μ : 𝕜} (hμ : μ ≠ 0) {v x : R} {k : ℕ} (hx : IsLeftDrazinInverseOf v x k) :
    IsLeftDrazinInverseOf (μ • v) (μ⁻¹ • x) k := by
  rw [isLeftDrazinInverseOf_iff] at hx ⊢
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, hx.1, hx.2.1, hx.2.2]
      congr 1; first | (field_simp; done) | (field_simp; ring)
private lemma isRightDrazinInverseOf_smul_aux {R 𝕜 : Type*} [Ring R] [Field 𝕜] [Algebra 𝕜 R]
    {μ : 𝕜} (hμ : μ ≠ 0) {v y : R} {k : ℕ} (hy : IsRightDrazinInverseOf v y k) :
    IsRightDrazinInverseOf (μ • v) (μ⁻¹ • y) k := by
  rw [isRightDrazinInverseOf_iff] at hy ⊢
  refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, hy.1, hy.2.1, hy.2.2]
      congr 1; first | (field_simp; done) | (field_simp; ring)
private lemma isLeftGeneralizedDrazinInverseOf_smul_aux {A 𝕜 : Type*} [NormedRing A] [Field 𝕜]
    [Algebra 𝕜 A] {μ : 𝕜} (hμ : μ ≠ 0) {v x : A}
    (hx : IsLeftGeneralizedDrazinInverseOf v x) :
    IsLeftGeneralizedDrazinInverseOf (μ • v) (μ⁻¹ • x) := by
  rw [isLeftGeneralizedDrazinInverseOf_iff] at hx ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [smul_mul_assoc, mul_smul_comm, smul_pow, smul_smul, hx.1]; congr 1; field_simp
  · simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, hx.2.1]; congr 1; field_simp
  · rw [show (μ • v) * (μ⁻¹ • x) * (μ • v) - μ • v = algebraMap 𝕜 A μ * (v * x * v - v) by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hμ, mul_one, ← smul_sub]
      rw [Algebra.smul_def]]
    exact Commute.isQuasinilpotent_mul_right (Algebra.commutes μ _) hx.2.2
private lemma isRightGeneralizedDrazinInverseOf_smul_aux {A 𝕜 : Type*} [NormedRing A] [Field 𝕜]
    [Algebra 𝕜 A] {μ : 𝕜} (hμ : μ ≠ 0) {v y : A}
    (hy : IsRightGeneralizedDrazinInverseOf v y) :
    IsRightGeneralizedDrazinInverseOf (μ • v) (μ⁻¹ • y) := by
  rw [isRightGeneralizedDrazinInverseOf_iff] at hy ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp only [smul_mul_assoc, mul_smul_comm, smul_pow, smul_smul, hy.1]; congr 1; field_simp
  · simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, hy.2.1]; congr 1; field_simp
  · rw [show (μ • v) * (μ⁻¹ • y) * (μ • v) - μ • v = algebraMap 𝕜 A μ * (v * y * v - v) by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hμ, mul_one, ← smul_sub]
      rw [Algebra.smul_def]]
    exact Commute.isQuasinilpotent_mul_right (Algebra.commutes μ _) hy.2.2

variable {R : Type*} [Ring R] {A : Type*} [NormedRing A] [CompleteSpace A]

/-- Nonzero left Drazin spectral identity under power intertwining. -/
theorem leftDrazinSpectrum_diff_zero_of_intertwine (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]
    {a b : R} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    leftDrazinSpectrum 𝕜 a \ {0} = leftDrazinSpectrum 𝕜 b \ {0} := by
  rw [leftDrazinSpectrum_def, leftDrazinSpectrum_def]
  exact spectrum_diff_zero_of_intertwine_aux IsLeftDrazinInvertible
    (fun hμ _ hv ↦ have ⟨_, k, hx⟩ := isLeftDrazinInvertible_iff.mp hv
      isLeftDrazinInvertible_iff.mpr ⟨_, k, isLeftDrazinInverseOf_smul_aux hμ hx⟩)
    (fun _ hm _ _ h1 h2 ↦ isLeftDrazinInvertible_one_sub_iff_of_intertwine hm h1 h2) hab hba
/-- Nonzero right Drazin spectral identity under power intertwining. -/
theorem rightDrazinSpectrum_diff_zero_of_intertwine (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]
    {a b : R} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    rightDrazinSpectrum 𝕜 a \ {0} = rightDrazinSpectrum 𝕜 b \ {0} := by
  rw [rightDrazinSpectrum_def, rightDrazinSpectrum_def]
  exact spectrum_diff_zero_of_intertwine_aux IsRightDrazinInvertible
    (fun hμ _ hv ↦ have ⟨_, k, hy⟩ := isRightDrazinInvertible_iff.mp hv
      isRightDrazinInvertible_iff.mpr ⟨_, k, isRightDrazinInverseOf_smul_aux hμ hy⟩)
    (fun _ hm _ _ h1 h2 ↦ isRightDrazinInvertible_one_sub_iff_of_intertwine hm h1 h2) hab hba
/-- Nonzero left group spectral identity under power intertwining. -/
theorem leftGroupSpectrum_diff_zero_of_intertwine (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]
    {a b : R} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    leftGroupSpectrum 𝕜 a \ {0} = leftGroupSpectrum 𝕜 b \ {0} := by
  rw [leftGroupSpectrum_def, leftGroupSpectrum_def]
  exact spectrum_diff_zero_of_intertwine_aux IsLeftGroupInvertible
    (fun hμ _ hv ↦ have ⟨_, hx⟩ := isLeftGroupInvertible_iff.mp hv
      isLeftGroupInvertible_iff.mpr ⟨_, isLeftDrazinInverseOf_smul_aux hμ hx⟩)
    (fun _ hm _ _ h1 h2 ↦ isLeftGroupInvertible_one_sub_iff_of_intertwine hm h1 h2) hab hba
/-- Nonzero right group spectral identity under power intertwining. -/
theorem rightGroupSpectrum_diff_zero_of_intertwine (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 R]
    {a b : R} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    rightGroupSpectrum 𝕜 a \ {0} = rightGroupSpectrum 𝕜 b \ {0} := by
  rw [rightGroupSpectrum_def, rightGroupSpectrum_def]
  exact spectrum_diff_zero_of_intertwine_aux IsRightGroupInvertible
    (fun hμ _ hv ↦ have ⟨_, hy⟩ := isRightGroupInvertible_iff.mp hv
      isRightGroupInvertible_iff.mpr ⟨_, isRightDrazinInverseOf_smul_aux hμ hy⟩)
    (fun _ hm _ _ h1 h2 ↦ isRightGroupInvertible_one_sub_iff_of_intertwine hm h1 h2) hab hba
/-- Nonzero left generalized Drazin spectral identity under power intertwining. -/
theorem leftGeneralizedDrazinSpectrum_diff_zero_of_intertwine (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 A]
    {a b : A} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    leftGeneralizedDrazinSpectrum 𝕜 a \ {0} = leftGeneralizedDrazinSpectrum 𝕜 b \ {0} := by
  rw [leftGeneralizedDrazinSpectrum_def, leftGeneralizedDrazinSpectrum_def]
  exact spectrum_diff_zero_of_intertwine_aux IsLeftGeneralizedDrazinInvertible
    (fun hμ _ hv ↦ have ⟨_, hx⟩ := isLeftGeneralizedDrazinInvertible_iff.mp hv
      isLeftGeneralizedDrazinInvertible_iff.mpr
        ⟨_, isLeftGeneralizedDrazinInverseOf_smul_aux hμ hx⟩)
    (fun _ hm _ _ ↦ isLeftGeneralizedDrazinInvertible_one_sub_iff_of_intertwine hm) hab hba
/-- Nonzero right generalized Drazin spectral identity under power intertwining. -/
theorem rightGeneralizedDrazinSpectrum_diff_zero_of_intertwine (𝕜 : Type*) [Field 𝕜] [Algebra 𝕜 A]
    {a b : A} {n : ℕ} (hab : a * b ^ n = b ^ (n + 1)) (hba : b * a ^ n = a ^ (n + 1)) :
    rightGeneralizedDrazinSpectrum 𝕜 a \ {0} = rightGeneralizedDrazinSpectrum 𝕜 b \ {0} := by
  rw [rightGeneralizedDrazinSpectrum_def, rightGeneralizedDrazinSpectrum_def]
  exact spectrum_diff_zero_of_intertwine_aux IsRightGeneralizedDrazinInvertible
    (fun hμ _ hv ↦ have ⟨_, hy⟩ := isRightGeneralizedDrazinInvertible_iff.mp hv
      isRightGeneralizedDrazinInvertible_iff.mpr
        ⟨_, isRightGeneralizedDrazinInverseOf_smul_aux hμ hy⟩)
    (fun _ hm _ _ ↦ isRightGeneralizedDrazinInvertible_one_sub_iff_of_intertwine hm) hab hba

end SpectralIdentities

end Papers.arxiv_2504_18995

end
