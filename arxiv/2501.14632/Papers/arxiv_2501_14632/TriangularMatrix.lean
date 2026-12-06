/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Javan, Ahmad Moussavi, Peter Danchev,
   "Generalizing Semi-$n$-Potent Rings", arXiv:2501.14632v1, https://arxiv.org/abs/2501.14632.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LocalRing.Bleached
public import Papers.arxiv_2501_14632.Basic
public import Papers.arxiv_2501_14632.Structure

import PaperLib.RingTheory.Jacobson.Quotient
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Strongly Δ-Tripotent Triangular Matrix Rings (`arXiv:2501.14632v1`)

This module formalizes the triangular matrix ring results of Section 4 (*Triangular Matrix Rings*,
`main.tex:594–920`) of Arash Javan, Ahmad Moussavi, and Peter Danchev,
*Generalizing Semi-$n$-Potent Rings* (`arXiv:2501.14632v1`):

1. **Triviality of tripotents in local rings with `2 ∈ U(R)` (Lemma 4.1, `main.tex:602–608`)**:
   in any local ring `R` with `IsUnit (2 : R)`, every tripotent element `e` (`e ^ 3 = e`) equals
   `0`, `1`, or `-1` (`IsLocalRing.eq_zero_or_one_or_neg_one_of_isTripotentElem`).
2. **Generalized Workhorse Lemma (Lemma 4.2, `main.tex:612–745`)**:
   for a ring `R` with `2` invertible (in particular, any local ring with `IsUnit (2 : R)`),
   `n ≥ 2`, and upper-triangular matrices `A, E : Matrix (Fin n) (Fin n) R` satisfying
   `(E ^ 3 - E) p q = 0` and `(A * E - E * A) p q = 0` for all `(p, q) ≠ (0, ⊤)` with corner
   entries `E 0 0, E ⊤ ⊤ ∈ {1, -1, 0}`, we characterize `E ^ 3 = E` and `A * E = E * A` across
   all nine diagonal corner pairs `(i)`–`(w)` (`Matrix.upperTriangularSubring.tripotent_workhorse`).
3. **Diagonal tripotent lifting (Lemma 4.3, `main.tex:753–759`)**:
   over a local ring `R` with `IsUnit (2 : R)`, any diagonal family `eDiag : Fin n → R` of
   tripotents that is constant on pairs `i < j` where `Ring.leftMulSubRightMul (A.1 i i) (A.1 j j)`
   is not surjective lifts to a commuting tripotent `E : Matrix.upperTriangularSubring (Fin n) R`
   (`Matrix.upperTriangularSubring.exists_tripotent_commute_of_diag`).
4. **Main characterization of SDT triangular matrix rings (Theorem 4.4, `main.tex:763–858`,
   `n > 2`)**:
   for a local ring `R` and `n > 2`, `Matrix.upperTriangularSubring (Fin n) R` is an SDT ring if
   and only if either:
   - `(2.1)` `R` is bleached and `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2)`, or
   - `(2.2)` `R` is bleached, `Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3)`, and for all
     `a, b : R` with `a - 1 ∈ Ring.deltaSubring R` and `b + 1 ∈ Ring.deltaSubring R`,
     `Ring.leftMulSubRightMul a b` is surjective
   (`IsLocalRing.isSDTRing_upperTriangularSubring_iff`).
5. **`2 × 2` triangular matrices over SDT domains (Example 4.5, `main.tex:862–920`)**:
   for any integral domain `R` that is an SDT ring, `Matrix.upperTriangularSubring (Fin 2) R` is
   an SDT ring (`CommRing.isSDTRing_upperTriangularSubring_two_of_isDomain`).

## Main declarations

* `IsLocalRing.eq_zero_or_one_or_neg_one_of_isTripotentElem`: triviality of tripotents in local
  rings with `IsUnit (2 : R)`.
* `Matrix.upperTriangularSubring.tripotent_workhorse`: all nine cases `(i)`–`(w)` of the
  generalized tripotent workhorse lemma.
* `Matrix.upperTriangularSubring.exists_tripotent_commute_of_diag`: offset-by-offset lifting of
  commuting tripotents in `Matrix.upperTriangularSubring (Fin n) R`.
* `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_two`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_three`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_iff`: complete characterization of SDT upper
  triangular matrix rings `T_n(R)` over a local ring `R` for `n > 2`.
* `CommRing.isSDTRing_upperTriangularSubring_two_of_isDomain`: SDT property of `T_2(R)` over any
  SDT integral domain `R`.
* `IsLocalRing.isSDTRing_upperTriangularSubring_fin_three_zmod_four`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_fin_three_zmod_nine`: concrete intended-domain
  witnesses for branches `(2.1)` and `(2.2)`.

## Source correspondence

In `main.tex` (Section 4, `main.tex:594–920`):

* Lemma 4.1 (`main.tex:602–608`):
  `IsLocalRing.eq_zero_or_one_or_neg_one_of_isTripotentElem`.
* Lemma 4.2 (`main.tex:612–745`): `Matrix.upperTriangularSubring.tripotent_workhorse`.
* Lemma 4.3 (`main.tex:753–759`):
  `Matrix.upperTriangularSubring.exists_tripotent_commute_of_diag`.
* Theorem 4.4 (`main.tex:763–858`):
  `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_two`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_of_quotient_equiv_zmod_three`,
  `IsLocalRing.isSDTRing_upperTriangularSubring_iff`.
* Example 4.5 (`main.tex:862–920`): `CommRing.isSDTRing_upperTriangularSubring_two_of_isDomain`.
-/

public section

namespace Papers.arxiv_2501_14632

open _root_.Ring _root_.Matrix _root_.ZMod

/-! ### 1. Trivial Tripotents in Local Rings with `2 ∈ U(R)` -/

namespace IsLocalRing

/-- In a local ring `R` with `IsUnit (2 : R)`, the only tripotent elements are `0`, `1`, and
`-1`. -/
theorem eq_zero_or_one_or_neg_one_of_isTripotentElem {R : Type*} [Ring R] [IsLocalRing R]
    (h2 : IsUnit (2 : R)) {e : R} (he : IsTripotentElem e) :
    e = 0 ∨ e = 1 ∨ e = -1 := by
  by_cases hu : IsUnit e
  · have he2 : e ^ 2 = 1 := by
      have hmul : e * e ^ 2 = e * 1 := by rw [he.mul_sq, mul_one]
      exact hu.mul_left_cancel hmul
    have hprod : (1 - e) * (1 + e) = 0 := by
      calc (1 - e) * (1 + e) = 1 - e ^ 2 := by rw [sq]; noncomm_ring
        _ = 0 := sub_eq_zero.mpr he2.symm
    have hsum : (1 - e) + (1 + e) = (2 : R) := by rw [sub_add_add_cancel, one_add_one_eq_two]
    obtain ⟨u2, hu2⟩ := h2
    have hsum1 : ↑u2⁻¹ * (1 - e) + ↑u2⁻¹ * (1 + e) = 1 := by
      rw [← mul_add, hsum, ← hu2, u2.inv_mul]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum1 with h1 | h2'
    · have h1u : IsUnit (1 - e) := by
        have heq : (u2 : R) * (↑u2⁻¹ * (1 - e)) = 1 - e := by
          rw [← mul_assoc, u2.mul_inv, one_mul]
        exact heq ▸ u2.isUnit.mul h1
      have h0 : 1 + e = 0 := h1u.mul_left_cancel (hprod.trans (mul_zero (1 - e)).symm)
      exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_right h0))
    · have h2u : IsUnit (1 + e) := by
        have heq : (u2 : R) * (↑u2⁻¹ * (1 + e)) = 1 + e := by
          rw [← mul_assoc, u2.mul_inv, one_mul]
        exact heq ▸ u2.isUnit.mul h2'
      have h0 : 1 - e = 0 := h2u.mul_right_cancel (hprod.trans (zero_mul (1 + e)).symm)
      exact Or.inr (Or.inl (sub_eq_zero.mp h0).symm)
  · have hjac : e ∈ Ring.jacobson R :=
      TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hu
    have he2_jac : e ^ 2 ∈ Ring.jacobson R :=
      sq e ▸ (Ring.jacobson R).mul_mem_left e hjac
    have hu1 : IsUnit (1 - e ^ 2) :=
      Ring.isUnit_one_sub_of_mem_deltaSubring (Ring.mem_deltaSubring_of_mem_jacobson he2_jac)
    have hmul : e * (1 - e ^ 2) = 0 := by
      rw [mul_sub, mul_one, he.mul_sq, sub_self]
    exact Or.inl (hu1.mul_right_cancel (hmul.trans (zero_mul (1 - e ^ 2)).symm))

end IsLocalRing

/-! ### 2. Generalized Workhorse Lemma (Lemma 4.2, `main.tex:612–745`) and Lifting -/

namespace Matrix.upperTriangularSubring

section GeneralizedWorkhorse

variable {R : Type*} [Ring R]

private lemma upper_mul_corner_decomp {n : ℕ}
    {X Y : Matrix (Fin n) (Fin n) R} (hX : X.IsUpperTriangular) (hY : Y.IsUpperTriangular)
    (i j : Fin n) :
    (X * Y) i j = ∑ k ∈ Finset.Icc i j, X i k * Y k j := by
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc i j))]
  intro k _ hk
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  rcases hk with hki | hjk
  · rw [hX hki, zero_mul]
  · rw [hY hjk, mul_zero]

private lemma sum_Icc_zero_top_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (f : Fin n → R) :
    ∑ k ∈ Finset.Icc (0 : Fin n) ⊤, f k =
      f 0 + (∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, f k) + f ⊤ := by
  have h0top : (0 : Fin n) < ⊤ := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_top]
    omega
  have hIcc : Finset.Icc (0 : Fin n) ⊤ =
      insert 0 (insert ⊤ (Finset.Ioo (0 : Fin n) ⊤)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · intro _
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Or.inl rfl
      · rcases eq_or_ne k ⊤ with rfl | hktop
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨lt_of_le_of_ne (Fin.zero_le k) hk0.symm,
            lt_of_le_of_ne (le_top : k ≤ ⊤) hktop⟩)
    · rintro (rfl | rfl | _) <;> exact ⟨Fin.zero_le _, le_top⟩
  have h0not : (0 : Fin n) ∉ insert ⊤ (Finset.Ioo (0 : Fin n) ⊤) := by
    simp only [Finset.mem_insert, Finset.mem_Ioo]
    rintro (h | ⟨h0, _⟩)
    · exact h0top.ne h
    · exact lt_irrefl _ h0
  have htopnot : (⊤ : Fin n) ∉ Finset.Ioo (0 : Fin n) ⊤ := by
    simp only [Finset.mem_Ioo]
    exact fun ⟨_, h⟩ ↦ lt_irrefl _ h
  rw [hIcc, Finset.sum_insert h0not, Finset.sum_insert htopnot]
  abel

private lemma sum_Ioo_zero_lt_eq {n : ℕ} [NeZero n] {j : Fin n} (hj0 : 0 < j)
    (hjtop : j < ⊤) {X Y : Matrix (Fin n) (Fin n) R} (hY : Y.IsUpperTriangular) :
    (X * Y) 0 j =
      X 0 0 * Y 0 j + (∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, X 0 k * Y k j) := by
  have hn2 : 2 ≤ n := by
    have h1 : 0 < j.1 := hj0
    have h2 : j.1 < (⊤ : Fin n).1 := hjtop
    rw [Fin.val_top] at h2
    omega
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc (0 : Fin n) ⊤))]
  · rw [sum_Icc_zero_top_eq hn2, hY hjtop, mul_zero, add_zero]
  · intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hk0 | hktop
    · exact absurd hk0 (not_lt.mpr (Fin.zero_le k))
    · exact absurd hktop (not_lt.mpr (le_top : k ≤ ⊤))

private lemma sum_Ioo_lt_top_eq {n : ℕ} [NeZero n] {i : Fin n} (hi0 : 0 < i)
    (hitop : i < ⊤) {X Y : Matrix (Fin n) (Fin n) R} (hX : X.IsUpperTriangular) :
    (X * Y) i ⊤ =
      (∑ k ∈ Finset.Ioo (0 : Fin n) ⊤, X i k * Y k ⊤) + X i ⊤ * Y ⊤ ⊤ := by
  have hn2 : 2 ≤ n := by
    have h1 : 0 < i.1 := hi0
    have h2 : i.1 < (⊤ : Fin n).1 := hitop
    rw [Fin.val_top] at h2
    omega
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc (0 : Fin n) ⊤))]
  · rw [sum_Icc_zero_top_eq hn2, hX hi0, zero_mul, zero_add]
  · intro k _ hk
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    rcases hk with hk0 | hktop
    · exact absurd hk0 (not_lt.mpr (Fin.zero_le k))
    · exact absurd hktop (not_lt.mpr (le_top : k ≤ ⊤))

private lemma cancel_two_of_isUnit {u2 : Rˣ} (hu2 : (u2 : R) = 2) {x : R}
    (hx : 2 * x = 0) : x = 0 := by
  have heq : (↑u2⁻¹ * 2) * x = 0 := by rw [mul_assoc, hx, mul_zero]
  rw [← hu2, u2.inv_mul, one_mul] at heq
  exact heq

private lemma sub_eq_of_two_mul_sub {u2 : Rˣ} (hu2 : (u2 : R) = 2) {x y : R}
    (h : 2 * x = 2 * y) : x = y := by
  have h0 : 2 * (x - y) = 0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp (cancel_two_of_isUnit hu2 h0)

/-- **Generalized Workhorse Lemma** (Lemma 4.2, `main.tex:612–745`): let `R` be a ring with
`2 = (u2 : R)` invertible (in particular, any local ring with `2 ∈ U(R)`), `n ≥ 2`, and
`A, E : Matrix (Fin n) (Fin n) R` upper-triangular matrices satisfying `(E ^ 3 - E) p q = 0` and
`(A * E - E * A) p q = 0` for all `(p, q) ≠ (0, ⊤)`. Writing `S = ∑ k ∈ Ioo 0 ⊤, E 0 k * E k ⊤`,
`SF = ∑ i ∈ Ioo 0 ⊤, ∑ k ∈ Ioo 0 ⊤, E 0 i * E i k * E k ⊤`, and
`T = ∑ k ∈ Ioo 0 ⊤, (E 0 k * A k ⊤ - A 0 k * E k ⊤)`, all nine corner cases `(i)`–`(w)` for
`(E 0 0, E ⊤ ⊤) ∈ {1, -1, 0}²` hold. -/
theorem tripotent_workhorse {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u2 : Rˣ) (hu2 : (u2 : R) = 2)
    {A E : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) (hE : E.IsUpperTriangular)
    (hE3 : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → (E ^ 3 - E) a b = 0)
    (hAE : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → (A * E - E * A) a b = 0) :
    let M : Finset (Fin n) := Finset.Ioo 0 ⊤
    let S : R := ∑ k ∈ M, E 0 k * E k ⊤
    let SF : R := ∑ i ∈ M, ∑ k ∈ M, E 0 i * E i k * E k ⊤
    let T : R := ∑ k ∈ M, (E 0 k * A k ⊤ - A 0 k * E k ⊤)
    ((E 0 0 = 1 ∧ E ⊤ ⊤ = 1) →
      (E ^ 3 = E ↔ E 0 ⊤ = -(↑u2⁻¹ * (SF + 2 * S))) ∧ (E ^ 3 = E → A * E = E * A)) ∧
    ((E 0 0 = -1 ∧ E ⊤ ⊤ = -1) →
      (E ^ 3 = E ↔ E 0 ⊤ = -(↑u2⁻¹ * (SF - 2 * S))) ∧ (E ^ 3 = E → A * E = E * A)) ∧
    ((E 0 0 = 0 ∧ E ⊤ ⊤ = 0) →
      (E ^ 3 = E ↔ E 0 ⊤ = SF) ∧ (E ^ 3 = E → A * E = E * A)) ∧
    ((E 0 0 = 1 ∧ E ⊤ ⊤ = -1) →
      E ^ 3 = E ∧
        (A * E = E * A ↔
          Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤) (E 0 ⊤) = T + 2 * A 0 ⊤)) ∧
    ((E 0 0 = -1 ∧ E ⊤ ⊤ = 1) →
      E ^ 3 = E ∧
        (A * E = E * A ↔
          Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤) (E 0 ⊤) = T - 2 * A 0 ⊤)) ∧
    ((E 0 0 = 1 ∧ E ⊤ ⊤ = 0) →
      E ^ 3 = E ∧
        (A * E = E * A ↔
          Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤) (E 0 ⊤) = T + A 0 ⊤)) ∧
    ((E 0 0 = 0 ∧ E ⊤ ⊤ = 1) →
      E ^ 3 = E ∧
        (A * E = E * A ↔
          Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤) (E 0 ⊤) = T - A 0 ⊤)) ∧
    ((E 0 0 = -1 ∧ E ⊤ ⊤ = 0) →
      E ^ 3 = E ∧
        (A * E = E * A ↔
          Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤) (E 0 ⊤) = T - A 0 ⊤)) ∧
    ((E 0 0 = 0 ∧ E ⊤ ⊤ = -1) →
      E ^ 3 = E ∧
        (A * E = E * A ↔
          Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤) (E 0 ⊤) = T + A 0 ⊤)) := by
  let M : Finset (Fin n) := Finset.Ioo 0 ⊤
  let S : R := ∑ k ∈ M, E 0 k * E k ⊤
  let SF : R := ∑ i ∈ M, ∑ k ∈ M, E 0 i * E i k * E k ⊤
  let T : R := ∑ k ∈ M, (E 0 k * A k ⊤ - A 0 k * E k ⊤)
  let G0 : Fin n → R := fun j ↦ ∑ k ∈ M, E 0 k * E k j
  let G0_2 : Fin n → R := fun j ↦ ∑ k ∈ M, G0 k * E k j
  let Htop : Fin n → R := fun i ↦ ∑ k ∈ M, E i k * E k ⊤
  let Htop_2 : Fin n → R := fun i ↦ ∑ k ∈ M, E i k * Htop k
  have hE2tri : (E * E).IsUpperTriangular := hE.mul hE
  have hE3_eq_iff : E ^ 3 = E ↔ (E ^ 3) 0 ⊤ = E 0 ⊤ := by
    refine ⟨fun h ↦ by rw [h], fun h0t ↦ ?_⟩
    ext a b
    by_cases hab : (a, b) = (0, ⊤)
    · rcases Prod.ext_iff.mp hab with ⟨rfl, rfl⟩
      exact h0t
    · exact sub_eq_zero.mp (hE3 a b hab)
  have hAE_eq_iff : A * E = E * A ↔ (A * E) 0 ⊤ = (E * A) 0 ⊤ := by
    refine ⟨fun h ↦ by rw [h], fun h0t ↦ ?_⟩
    ext a b
    by_cases hab : (a, b) = (0, ⊤)
    · rcases Prod.ext_iff.mp hab with ⟨rfl, rfl⟩
      exact h0t
    · exact sub_eq_zero.mp (hAE a b hab)
  have hE2_00 : (E * E) 0 0 = E 0 0 * E 0 0 :=
    Matrix.mul_apply_diag_of_isUpperTriangular hE hE 0
  have hE2_tt : (E * E) ⊤ ⊤ = E ⊤ ⊤ * E ⊤ ⊤ :=
    Matrix.mul_apply_diag_of_isUpperTriangular hE hE ⊤
  have hE2_0t : (E * E) 0 ⊤ = E 0 0 * E 0 ⊤ + S + E 0 ⊤ * E ⊤ ⊤ := by
    rw [upper_mul_corner_decomp hE hE 0 ⊤, sum_Icc_zero_top_eq hn]
  have hSF_eq_G0 : ∑ j ∈ M, G0 j * E j ⊤ = SF := by
    calc ∑ j ∈ M, G0 j * E j ⊤
        = ∑ j ∈ M, ∑ i ∈ M, E 0 i * E i j * E j ⊤ :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul M _ _
      _ = SF := Finset.sum_comm
  have hSF_eq_Htop : ∑ i ∈ M, E 0 i * Htop i = SF :=
    Finset.sum_congr rfl fun i _ ↦ by simp only [Htop, Finset.mul_sum, mul_assoc]
  have hGF2D_eq : ∑ j ∈ M, G0_2 j * E j ⊤ = ∑ i ∈ M, E 0 i * Htop_2 i := by
    have hL : ∑ j ∈ M, G0_2 j * E j ⊤ =
        ∑ i ∈ M, ∑ k ∈ M, ∑ j ∈ M, E 0 i * (E i k * (E k j * E j ⊤)) := by
      calc ∑ j ∈ M, G0_2 j * E j ⊤
          = ∑ j ∈ M, ∑ k ∈ M, ∑ i ∈ M, E 0 i * (E i k * (E k j * E j ⊤)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [G0_2, G0, Finset.sum_mul, mul_assoc]
        _ = ∑ k ∈ M, ∑ j ∈ M, ∑ i ∈ M, E 0 i * (E i k * (E k j * E j ⊤)) := Finset.sum_comm
        _ = ∑ k ∈ M, ∑ i ∈ M, ∑ j ∈ M, E 0 i * (E i k * (E k j * E j ⊤)) :=
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        _ = ∑ i ∈ M, ∑ k ∈ M, ∑ j ∈ M, E 0 i * (E i k * (E k j * E j ⊤)) := Finset.sum_comm
    have hR : ∑ i ∈ M, E 0 i * Htop_2 i =
        ∑ i ∈ M, ∑ k ∈ M, ∑ j ∈ M, E 0 i * (E i k * (E k j * E j ⊤)) := by
      simp only [Htop_2, Htop, Finset.mul_sum]
    exact hL.trans hR.symm
  have hE3_0t : (E ^ 3) 0 ⊤ =
      E 0 0 * E 0 0 * E 0 ⊤ + E 0 0 * S + SF + (E 0 0 * E 0 ⊤ + S + E 0 ⊤ * E ⊤ ⊤) * E ⊤ ⊤ := by
    rw [pow_succ, sq, upper_mul_corner_decomp hE2tri hE 0 ⊤, sum_Icc_zero_top_eq hn, hE2_00, hE2_0t]
    have hsum : ∑ k ∈ M, (E * E) 0 k * E k ⊤ = E 0 0 * S + SF := by
      calc ∑ k ∈ M, (E * E) 0 k * E k ⊤
          = ∑ k ∈ M, (E 0 0 * E 0 k + G0 k) * E k ⊤ := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk' := Finset.mem_Ioo.mp hk
              rw [sum_Ioo_zero_lt_eq hk'.1 hk'.2 hE]
        _ = (∑ k ∈ M, E 0 0 * (E 0 k * E k ⊤)) + ∑ k ∈ M, G0 k * E k ⊤ := by
              simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
        _ = E 0 0 * S + SF := by rw [← Finset.mul_sum, hSF_eq_G0]
    rw [hsum]
    abel
  have hE0j : ∀ j ∈ M, E 0 0 * E 0 0 * E 0 j + E 0 0 * G0 j + G0_2 j = E 0 j := by
    intro j hj
    have hj' := Finset.mem_Ioo.mp hj
    have hne : ((0 : Fin n), j) ≠ (0, ⊤) := fun h ↦ hj'.2.ne (Prod.ext_iff.mp h).2
    have heq := sub_eq_zero.mp (hE3 0 j hne)
    rw [pow_succ, sq, sum_Ioo_zero_lt_eq hj'.1 hj'.2 hE, hE2_00] at heq
    have hsum : ∑ k ∈ M, (E * E) 0 k * E k j = E 0 0 * G0 j + G0_2 j := by
      calc ∑ k ∈ M, (E * E) 0 k * E k j
          = ∑ k ∈ M, (E 0 0 * E 0 k + G0 k) * E k j := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk' := Finset.mem_Ioo.mp hk
              rw [sum_Ioo_zero_lt_eq hk'.1 hk'.2 hE]
        _ = (∑ k ∈ M, E 0 0 * (E 0 k * E k j)) + G0_2 j := by
              simp only [add_mul, Finset.sum_add_distrib, mul_assoc]
              rfl
        _ = E 0 0 * G0 j + G0_2 j := by rw [← Finset.mul_sum]
    rw [hsum, ← add_assoc] at heq
    exact heq
  have hEitop : ∀ i ∈ M, Htop_2 i + Htop i * E ⊤ ⊤ + E i ⊤ * (E ⊤ ⊤ * E ⊤ ⊤) = E i ⊤ := by
    intro i hi
    have hi' := Finset.mem_Ioo.mp hi
    have hne : (i, (⊤ : Fin n)) ≠ (0, ⊤) := fun h ↦ hi'.1.ne' (Prod.ext_iff.mp h).1
    have heq := sub_eq_zero.mp (hE3 i ⊤ hne)
    rw [pow_succ', sq, sum_Ioo_lt_top_eq hi'.1 hi'.2 hE, hE2_tt] at heq
    have hsum : ∑ k ∈ M, E i k * (E * E) k ⊤ = Htop_2 i + Htop i * E ⊤ ⊤ := by
      calc ∑ k ∈ M, E i k * (E * E) k ⊤
          = ∑ k ∈ M, E i k * (Htop k + E k ⊤ * E ⊤ ⊤) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hk' := Finset.mem_Ioo.mp hk
              rw [sum_Ioo_lt_top_eq hk'.1 hk'.2 hE]
        _ = Htop_2 i + ∑ k ∈ M, E i k * (E k ⊤ * E ⊤ ⊤) := by
              simp only [mul_add, Finset.sum_add_distrib]
              rfl
        _ = Htop_2 i + Htop i * E ⊤ ⊤ := by
              congr 1
              simp only [Htop, Finset.sum_mul, mul_assoc]
    rw [hsum] at heq
    exact heq
  have hAE0j : ∀ j ∈ M,
      A 0 0 * E 0 j + ∑ k ∈ M, A 0 k * E k j = E 0 0 * A 0 j + ∑ k ∈ M, E 0 k * A k j := by
    intro j hj
    have hj' := Finset.mem_Ioo.mp hj
    have hne : ((0 : Fin n), j) ≠ (0, ⊤) := fun h ↦ hj'.2.ne (Prod.ext_iff.mp h).2
    have heq := sub_eq_zero.mp (hAE 0 j hne)
    rwa [sum_Ioo_zero_lt_eq hj'.1 hj'.2 hE, sum_Ioo_zero_lt_eq hj'.1 hj'.2 hA] at heq
  have hAEitop : ∀ i ∈ M,
      (∑ k ∈ M, A i k * E k ⊤) + A i ⊤ * E ⊤ ⊤ =
        (∑ k ∈ M, E i k * A k ⊤) + E i ⊤ * A ⊤ ⊤ := by
    intro i hi
    have hi' := Finset.mem_Ioo.mp hi
    have hne : (i, (⊤ : Fin n)) ≠ (0, ⊤) := fun h ↦ hi'.1.ne' (Prod.ext_iff.mp h).1
    have heq := sub_eq_zero.mp (hAE i ⊤ hne)
    rwa [sum_Ioo_lt_top_eq hi'.1 hi'.2 hA, sum_Ioo_lt_top_eq hi'.1 hi'.2 hE] at heq
  have hBF : ∀ i ∈ M, ∀ k ∈ M, ∑ m ∈ M, A i m * E m k = ∑ m ∈ M, E i m * A m k := by
    intro i hi k hk
    have hi' := Finset.mem_Ioo.mp hi
    have hk' := Finset.mem_Ioo.mp hk
    have hne : (i, k) ≠ (0, ⊤) := fun h ↦ hi'.1.ne' (Prod.ext_iff.mp h).1
    have heq := sub_eq_zero.mp (hAE i k hne)
    have hAEik : (A * E) i k = ∑ m ∈ M, A i m * E m k := by
      rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc (0 : Fin n) ⊤)),
        sum_Icc_zero_top_eq hn, hA hi'.1, zero_mul, zero_add, hE hk'.2, mul_zero, add_zero]
      intro m _ hm
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      rcases hm with hm0 | hmtop
      · exact absurd hm0 (not_lt.mpr (Fin.zero_le m))
      · exact absurd hmtop (not_lt.mpr (le_top : m ≤ ⊤))
    have hEAik : (E * A) i k = ∑ m ∈ M, E i m * A m k := by
      rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.Icc (0 : Fin n) ⊤)),
        sum_Icc_zero_top_eq hn, hE hi'.1, zero_mul, zero_add, hA hk'.2, mul_zero, add_zero]
      intro m _ hm
      simp only [Finset.mem_Icc, not_and_or, not_le] at hm
      rcases hm with hm0 | hmtop
      · exact absurd hm0 (not_lt.mpr (Fin.zero_le m))
      · exact absurd hmtop (not_lt.mpr (le_top : m ≤ ⊤))
    rwa [hAEik, hEAik] at heq
  have hC23 : ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k =
      ∑ i ∈ M, ∑ k ∈ M, G0 i * A i k * E k ⊤ := by
    have hL : ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k =
        ∑ i ∈ M, E 0 i * ∑ m ∈ M, (∑ k ∈ M, A i k * E k m) * E m ⊤ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ∑ k ∈ M, E 0 i * A i k * Htop k =
          E 0 i * ∑ k ∈ M, ∑ m ∈ M, A i k * (E k m * E m ⊤) := by
        simp only [Htop, Finset.mul_sum, mul_assoc]
      have h2 : E 0 i * ∑ m ∈ M, (∑ k ∈ M, A i k * E k m) * E m ⊤ =
          E 0 i * ∑ m ∈ M, ∑ k ∈ M, A i k * (E k m * E m ⊤) := by
        simp only [Finset.sum_mul, mul_assoc]
      rw [h1, h2]
      congr 1
      exact Finset.sum_comm
    have hM : ∑ i ∈ M, E 0 i * ∑ m ∈ M, (∑ k ∈ M, A i k * E k m) * E m ⊤ =
        ∑ i ∈ M, E 0 i * ∑ m ∈ M, (∑ k ∈ M, E i k * A k m) * E m ⊤ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hBF i hi m hm]
    have hR : ∑ i ∈ M, E 0 i * ∑ m ∈ M, (∑ k ∈ M, E i k * A k m) * E m ⊤ =
        ∑ k ∈ M, ∑ m ∈ M, G0 k * A k m * E m ⊤ := by
      have h1 : ∑ i ∈ M, E 0 i * ∑ m ∈ M, (∑ k ∈ M, E i k * A k m) * E m ⊤ =
          ∑ i ∈ M, ∑ m ∈ M, ∑ k ∈ M, E 0 i * (E i k * (A k m * E m ⊤)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have h2 : ∑ k ∈ M, ∑ m ∈ M, G0 k * A k m * E m ⊤ =
          ∑ k ∈ M, ∑ m ∈ M, ∑ i ∈ M, E 0 i * (E i k * (A k m * E m ⊤)) := by
        simp only [G0, Finset.sum_mul, mul_assoc]
      rw [h1, h2]
      calc ∑ i ∈ M, ∑ m ∈ M, ∑ k ∈ M, E 0 i * (E i k * (A k m * E m ⊤))
          = ∑ m ∈ M, ∑ i ∈ M, ∑ k ∈ M, E 0 i * (E i k * (A k m * E m ⊤)) := Finset.sum_comm
        _ = ∑ m ∈ M, ∑ k ∈ M, ∑ i ∈ M, E 0 i * (E i k * (A k m * E m ⊤)) :=
              Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
        _ = ∑ k ∈ M, ∑ m ∈ M, ∑ i ∈ M, E 0 i * (E i k * (A k m * E m ⊤)) := Finset.sum_comm
    exact hL.trans (hM.trans hR)
  have hAE_corner_iff : A * E = E * A ↔
      Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤) (E 0 ⊤) =
        T + (E 0 0 * A 0 ⊤ - A 0 ⊤ * E ⊤ ⊤) := by
    rw [hAE_eq_iff, upper_mul_corner_decomp hA hE 0 ⊤, upper_mul_corner_decomp hE hA 0 ⊤,
      sum_Icc_zero_top_eq hn, sum_Icc_zero_top_eq hn, Ring.leftMulSubRightMul_apply]
    have hdiff :
        (A 0 0 * E 0 ⊤ + (∑ k ∈ M, A 0 k * E k ⊤) + A 0 ⊤ * E ⊤ ⊤) -
            (E 0 0 * A 0 ⊤ + (∑ k ∈ M, E 0 k * A k ⊤) + E 0 ⊤ * A ⊤ ⊤) =
          (A 0 0 * E 0 ⊤ - E 0 ⊤ * A ⊤ ⊤) -
            (T + (E 0 0 * A 0 ⊤ - A 0 ⊤ * E ⊤ ⊤)) := by
      simp only [T, Finset.sum_sub_distrib]
      abel
    exact ⟨fun h ↦ sub_eq_zero.mp (hdiff ▸ sub_eq_zero.mpr h),
      fun h ↦ sub_eq_zero.mp (hdiff.symm ▸ sub_eq_zero.mpr h)⟩
  have hG0_one : E 0 0 = 1 → ∀ j ∈ M, G0_2 j = -G0 j := fun he0 j hj ↦ by
    have h := hE0j j hj
    rw [he0, one_mul, one_mul, one_mul, add_assoc] at h
    exact eq_neg_of_add_eq_zero_right (add_left_cancel (h.trans (add_zero (E 0 j)).symm))
  have hG0_neg_one : E 0 0 = -1 → ∀ j ∈ M, G0_2 j = G0 j := fun he0 j hj ↦ by
    have h := hE0j j hj
    rw [he0, neg_one_mul, neg_one_mul, neg_neg, one_mul, add_assoc] at h
    have h0 : -G0 j + G0_2 j = 0 := add_left_cancel (h.trans (add_zero (E 0 j)).symm)
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm]; exact h0)
  have hG0_zero : E 0 0 = 0 → ∀ j ∈ M, G0_2 j = E 0 j := fun he0 j hj ↦ by
    have h := hE0j j hj
    simp only [he0, zero_mul, zero_add] at h
    exact h
  have hHtop_one : E ⊤ ⊤ = 1 → ∀ i ∈ M, Htop_2 i = -Htop i := fun he1 i hi ↦ by
    have h := hEitop i hi
    simp only [he1, mul_one] at h
    exact eq_neg_of_add_eq_zero_left (add_right_cancel (h.trans (zero_add (E i ⊤)).symm))
  have hHtop_neg_one : E ⊤ ⊤ = -1 → ∀ i ∈ M, Htop_2 i = Htop i := fun he1 i hi ↦ by
    have h := hEitop i hi
    simp only [he1, mul_neg_one, neg_neg, mul_one] at h
    have h0 : Htop_2 i + -Htop i = 0 := add_right_cancel (h.trans (zero_add (E i ⊤)).symm)
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h0)
  have hHtop_zero : E ⊤ ⊤ = 0 → ∀ i ∈ M, Htop_2 i = E i ⊤ := fun he1 i hi ↦ by
    have h := hEitop i hi
    simp only [he1, mul_zero, add_zero] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Case (i): e = 1, f = 1
    rintro ⟨he0, he1⟩
    have hiff : E ^ 3 = E ↔ E 0 ⊤ = -(↑u2⁻¹ * (SF + 2 * S)) := by
      simp only [hE3_eq_iff, hE3_0t, he0, he1, one_mul, mul_one]
      have hsimp : E 0 ⊤ + S + SF + (E 0 ⊤ + S + E 0 ⊤) =
          E 0 ⊤ + (2 * E 0 ⊤ + (SF + 2 * S)) := by noncomm_ring
      rw [hsimp]
      constructor
      · intro h
        have h0 : 2 * E 0 ⊤ + (SF + 2 * S) = 0 :=
          add_left_cancel (h.trans (add_zero (E 0 ⊤)).symm)
        have h2z : 2 * E 0 ⊤ = 2 * -(↑u2⁻¹ * (SF + 2 * S)) := by
          calc 2 * E 0 ⊤ = -(SF + 2 * S) := eq_neg_of_add_eq_zero_left h0
            _ = -((u2 : R) * (↑u2⁻¹ * (SF + 2 * S))) := by
                  rw [← mul_assoc, u2.mul_inv, one_mul]
            _ = 2 * -(↑u2⁻¹ * (SF + 2 * S)) := by rw [hu2, mul_neg]
        exact sub_eq_of_two_mul_sub hu2 h2z
      · intro hz
        have h2z : 2 * E 0 ⊤ = -(SF + 2 * S) := by
          rw [hz, mul_neg, ← hu2, ← mul_assoc, u2.mul_inv, one_mul]
        rw [h2z, neg_add_cancel, add_zero]
    refine ⟨hiff, fun hE3_eq ↦ ?_⟩
    rw [hAE_corner_iff, he0, he1, one_mul, mul_one, sub_self, add_zero,
      Ring.leftMulSubRightMul_apply]
    have h2z : 2 * E 0 ⊤ = -(SF + 2 * S) := by
      rw [hiff.mp hE3_eq, mul_neg, ← hu2, ← mul_assoc, u2.mul_inv, one_mul]
    apply sub_eq_of_two_mul_sub hu2
    have hlhs : 2 * (A 0 0 * E 0 ⊤ - E 0 ⊤ * A ⊤ ⊤) =
        -(A 0 0 * SF + 2 * (A 0 0 * S)) + (SF * A ⊤ ⊤ + 2 * (S * A ⊤ ⊤)) := by
      calc 2 * (A 0 0 * E 0 ⊤ - E 0 ⊤ * A ⊤ ⊤)
          = A 0 0 * (2 * E 0 ⊤) - (2 * E 0 ⊤) * A ⊤ ⊤ := by noncomm_ring
        _ = A 0 0 * -(SF + 2 * S) - -(SF + 2 * S) * A ⊤ ⊤ := by rw [h2z]
        _ = -(A 0 0 * SF + 2 * (A 0 0 * S)) + (SF * A ⊤ ⊤ + 2 * (S * A ⊤ ⊤)) := by
              noncomm_ring
    have haE0k : ∀ k ∈ M,
        A 0 0 * E 0 k = A 0 k + (∑ i ∈ M, E 0 i * A i k) - ∑ i ∈ M, A 0 i * E i k := by
      intro k hk
      have h := hAE0j k hk
      rw [he0, one_mul] at h
      exact eq_sub_of_add_eq h
    have hEitopA : ∀ i ∈ M,
        E i ⊤ * A ⊤ ⊤ = (∑ k ∈ M, A i k * E k ⊤) + A i ⊤ - ∑ k ∈ M, E i k * A k ⊤ := by
      intro i hi
      have h := hAEitop i hi
      rw [he1, mul_one] at h
      calc E i ⊤ * A ⊤ ⊤
          = ((∑ k ∈ M, E i k * A k ⊤) + E i ⊤ * A ⊤ ⊤) - ∑ k ∈ M, E i k * A k ⊤ := by abel
        _ = (∑ k ∈ M, A i k * E k ⊤) + A i ⊤ - ∑ k ∈ M, E i k * A k ⊤ := by rw [← h]
    have hAS : A 0 0 * S =
        (∑ j ∈ M, A 0 j * E j ⊤) + (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) -
          ∑ k ∈ M, A 0 k * Htop k := by
      calc A 0 0 * S
          = ∑ j ∈ M, (A 0 0 * E 0 j) * E j ⊤ := by simp only [S, Finset.mul_sum, mul_assoc]
        _ = ∑ j ∈ M, (A 0 j + (∑ i ∈ M, E 0 i * A i j) - ∑ i ∈ M, A 0 i * E i j) * E j ⊤ :=
              Finset.sum_congr rfl fun j hj ↦ by rw [haE0k j hj]
        _ = (∑ j ∈ M, A 0 j * E j ⊤) + (∑ j ∈ M, ∑ i ∈ M, E 0 i * A i j * E j ⊤) -
              ∑ j ∈ M, ∑ i ∈ M, A 0 i * E i j * E j ⊤ := by
              simp only [sub_mul, add_mul, Finset.sum_mul, Finset.sum_sub_distrib,
                Finset.sum_add_distrib]
        _ = (∑ j ∈ M, A 0 j * E j ⊤) + (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) -
              ∑ k ∈ M, A 0 k * Htop k := by
              rw [Finset.sum_comm]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Htop, Finset.mul_sum, mul_assoc]
    have hASF : A 0 0 * SF =
        2 * (∑ j ∈ M, A 0 j * Htop j) + ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k := by
      calc A 0 0 * SF
          = ∑ j ∈ M, (A 0 0 * E 0 j) * Htop j := by
              rw [← hSF_eq_Htop]
              simp only [Finset.mul_sum, mul_assoc]
        _ = ∑ j ∈ M, (A 0 j + (∑ i ∈ M, E 0 i * A i j) - ∑ i ∈ M, A 0 i * E i j) * Htop j :=
              Finset.sum_congr rfl fun j hj ↦ by rw [haE0k j hj]
        _ = (∑ j ∈ M, A 0 j * Htop j) + (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k) -
              ∑ k ∈ M, A 0 k * Htop_2 k := by
              simp only [sub_mul, add_mul, Finset.sum_mul, Finset.sum_sub_distrib,
                Finset.sum_add_distrib]
              rw [Finset.sum_comm]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [Htop_2, Finset.mul_sum, mul_assoc]
        _ = 2 * (∑ j ∈ M, A 0 j * Htop j) + ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k := by
              have hneg : ∑ k ∈ M, A 0 k * Htop_2 k = -∑ k ∈ M, A 0 k * Htop k := by
                calc ∑ k ∈ M, A 0 k * Htop_2 k
                    = ∑ k ∈ M, -(A 0 k * Htop k) :=
                        Finset.sum_congr rfl fun k hk ↦ by rw [hHtop_one he1 k hk, mul_neg]
                  _ = -∑ k ∈ M, A 0 k * Htop k := Finset.sum_neg_distrib _
              rw [hneg]
              noncomm_ring
    have hSA : S * A ⊤ ⊤ =
        (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) + (∑ i ∈ M, E 0 i * A i ⊤) -
          ∑ i ∈ M, G0 i * A i ⊤ := by
      calc S * A ⊤ ⊤
          = ∑ i ∈ M, E 0 i * (E i ⊤ * A ⊤ ⊤) := by simp only [S, Finset.sum_mul, mul_assoc]
        _ = ∑ i ∈ M, E 0 i * ((∑ k ∈ M, A i k * E k ⊤) + A i ⊤ - ∑ k ∈ M, E i k * A k ⊤) :=
              Finset.sum_congr rfl fun i hi ↦ by rw [hEitopA i hi]
        _ = (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) + (∑ i ∈ M, E 0 i * A i ⊤) -
              ∑ i ∈ M, G0 i * A i ⊤ := by
              simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, mul_assoc]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [G0, Finset.sum_mul, mul_assoc]
    have hSFA : SF * A ⊤ ⊤ =
        (∑ i ∈ M, ∑ k ∈ M, G0 i * A i k * E k ⊤) + 2 * ∑ i ∈ M, G0 i * A i ⊤ := by
      have h1 : SF * A ⊤ ⊤ =
          ∑ i ∈ M, G0 i * ((∑ k ∈ M, A i k * E k ⊤) + A i ⊤ - ∑ k ∈ M, E i k * A k ⊤) := by
        rw [← hSF_eq_G0]
        simp only [Finset.sum_mul, mul_assoc]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hEitopA i hi]
      have h2 :
          ∑ i ∈ M, G0 i * ((∑ k ∈ M, A i k * E k ⊤) + A i ⊤ - ∑ k ∈ M, E i k * A k ⊤) =
            (∑ i ∈ M, ∑ k ∈ M, G0 i * A i k * E k ⊤) + (∑ i ∈ M, G0 i * A i ⊤) -
              ∑ i ∈ M, G0_2 i * A i ⊤ := by
        simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, mul_assoc]
        refine congrArg (fun X ↦
          ((∑ i ∈ M, ∑ k ∈ M, G0 i * (A i k * E k ⊤)) + ∑ i ∈ M, G0 i * A i ⊤) - X) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [G0_2, Finset.sum_mul, mul_assoc]
      have hneg : ∑ i ∈ M, G0_2 i * A i ⊤ = -∑ i ∈ M, G0 i * A i ⊤ := by
        calc ∑ i ∈ M, G0_2 i * A i ⊤
            = ∑ i ∈ M, -(G0 i * A i ⊤) :=
                Finset.sum_congr rfl fun i hi ↦ by rw [hG0_one he0 i hi, neg_mul]
          _ = -∑ i ∈ M, G0 i * A i ⊤ := Finset.sum_neg_distrib _
      rw [h1, h2, hneg]
      noncomm_ring
    have hT_eq : T = (∑ i ∈ M, E 0 i * A i ⊤) - ∑ j ∈ M, A 0 j * E j ⊤ := by
      simp only [T, Finset.sum_sub_distrib]
    rw [hlhs, hAS, hASF, hSA, hSFA, hC23, hT_eq]
    noncomm_ring
  · -- Case (ii): e = -1, f = -1
    rintro ⟨he0, he1⟩
    have hiff : E ^ 3 = E ↔ E 0 ⊤ = -(↑u2⁻¹ * (SF - 2 * S)) := by
      rw [hE3_eq_iff, hE3_0t, he0, he1]
      have hsimp : -1 * -1 * E 0 ⊤ + -1 * S + SF + (-1 * E 0 ⊤ + S + E 0 ⊤ * -1) * -1 =
          E 0 ⊤ + (2 * E 0 ⊤ + (SF - 2 * S)) := by noncomm_ring
      rw [hsimp]
      constructor
      · intro h
        have h0 : 2 * E 0 ⊤ + (SF - 2 * S) = 0 :=
          add_left_cancel (h.trans (add_zero (E 0 ⊤)).symm)
        have h2z : 2 * E 0 ⊤ = 2 * -(↑u2⁻¹ * (SF - 2 * S)) := by
          calc 2 * E 0 ⊤ = -(SF - 2 * S) := eq_neg_of_add_eq_zero_left h0
            _ = -((u2 : R) * (↑u2⁻¹ * (SF - 2 * S))) := by
                  rw [← mul_assoc, u2.mul_inv, one_mul]
            _ = 2 * -(↑u2⁻¹ * (SF - 2 * S)) := by rw [hu2, mul_neg]
        exact sub_eq_of_two_mul_sub hu2 h2z
      · intro hz
        have h2z : 2 * E 0 ⊤ = -(SF - 2 * S) := by
          rw [hz, mul_neg, ← hu2, ← mul_assoc, u2.mul_inv, one_mul]
        rw [h2z, neg_add_cancel, add_zero]
    refine ⟨hiff, fun hE3_eq ↦ ?_⟩
    rw [hAE_corner_iff, he0, he1, neg_one_mul, mul_neg_one, sub_neg_eq_add, neg_add_cancel,
      add_zero, Ring.leftMulSubRightMul_apply]
    have h2z : 2 * E 0 ⊤ = -(SF - 2 * S) := by
      rw [hiff.mp hE3_eq, mul_neg, ← hu2, ← mul_assoc, u2.mul_inv, one_mul]
    apply sub_eq_of_two_mul_sub hu2
    have hlhs : 2 * (A 0 0 * E 0 ⊤ - E 0 ⊤ * A ⊤ ⊤) =
        -(A 0 0 * SF - 2 * (A 0 0 * S)) + (SF * A ⊤ ⊤ - 2 * (S * A ⊤ ⊤)) := by
      calc 2 * (A 0 0 * E 0 ⊤ - E 0 ⊤ * A ⊤ ⊤)
          = A 0 0 * (2 * E 0 ⊤) - (2 * E 0 ⊤) * A ⊤ ⊤ := by noncomm_ring
        _ = A 0 0 * -(SF - 2 * S) - -(SF - 2 * S) * A ⊤ ⊤ := by rw [h2z]
        _ = -(A 0 0 * SF - 2 * (A 0 0 * S)) + (SF * A ⊤ ⊤ - 2 * (S * A ⊤ ⊤)) := by
              noncomm_ring
    have haE0k : ∀ k ∈ M,
        A 0 0 * E 0 k = -A 0 k + (∑ i ∈ M, E 0 i * A i k) - ∑ i ∈ M, A 0 i * E i k := by
      intro k hk
      have h := hAE0j k hk
      rw [he0, neg_one_mul] at h
      exact eq_sub_of_add_eq h
    have hEitopA : ∀ i ∈ M,
        E i ⊤ * A ⊤ ⊤ = (∑ k ∈ M, A i k * E k ⊤) - A i ⊤ - ∑ k ∈ M, E i k * A k ⊤ := by
      intro i hi
      have h := hAEitop i hi
      rw [he1, mul_neg_one] at h
      calc E i ⊤ * A ⊤ ⊤
          = ((∑ k ∈ M, E i k * A k ⊤) + E i ⊤ * A ⊤ ⊤) - ∑ k ∈ M, E i k * A k ⊤ := by abel
        _ = (∑ k ∈ M, A i k * E k ⊤) - A i ⊤ - ∑ k ∈ M, E i k * A k ⊤ := by
              rw [← h]; abel
    have hAS : A 0 0 * S =
        -(∑ j ∈ M, A 0 j * E j ⊤) + (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) -
          ∑ k ∈ M, A 0 k * Htop k := by
      have h1 : A 0 0 * S =
          ∑ j ∈ M, (-A 0 j + (∑ i ∈ M, E 0 i * A i j) - ∑ i ∈ M, A 0 i * E i j) * E j ⊤ := by
        simp only [S, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [← mul_assoc, haE0k j hj]
      rw [h1]
      simp only [sub_mul, add_mul, neg_mul, Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      rw [Finset.sum_neg_distrib,
        Finset.sum_comm (s := M) (t := M) (f := fun j i ↦ E 0 i * A i j * E j ⊤)]
      refine congrArg (fun X ↦
        -(∑ j ∈ M, A 0 j * E j ⊤) + (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) - X) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Htop, Finset.mul_sum, mul_assoc]
    have hASF : A 0 0 * SF =
        -2 * (∑ j ∈ M, A 0 j * Htop j) + ∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k := by
      have h1 : A 0 0 * SF =
          ∑ j ∈ M, (-A 0 j + (∑ i ∈ M, E 0 i * A i j) - ∑ i ∈ M, A 0 i * E i j) * Htop j := by
        rw [← hSF_eq_Htop]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [← mul_assoc, haE0k j hj]
      have h2 :
          ∑ j ∈ M, (-A 0 j + (∑ i ∈ M, E 0 i * A i j) - ∑ i ∈ M, A 0 i * E i j) * Htop j =
            -(∑ j ∈ M, A 0 j * Htop j) + (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k) -
              ∑ k ∈ M, A 0 k * Htop_2 k := by
        simp only [sub_mul, add_mul, neg_mul, Finset.sum_mul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib]
        rw [Finset.sum_neg_distrib,
          Finset.sum_comm (s := M) (t := M) (f := fun j i ↦ E 0 i * A i j * Htop j)]
        refine congrArg (fun X ↦
          -(∑ j ∈ M, A 0 j * Htop j) + (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k) - X) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Htop_2, Finset.mul_sum, mul_assoc]
      have hpos : ∑ k ∈ M, A 0 k * Htop_2 k = ∑ k ∈ M, A 0 k * Htop k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hHtop_neg_one he1 k hk]
      rw [h1, h2, hpos]
      noncomm_ring
    have hSA : S * A ⊤ ⊤ =
        (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) - (∑ i ∈ M, E 0 i * A i ⊤) -
          ∑ i ∈ M, G0 i * A i ⊤ := by
      calc S * A ⊤ ⊤
          = ∑ i ∈ M, E 0 i * (E i ⊤ * A ⊤ ⊤) := by simp only [S, Finset.sum_mul, mul_assoc]
        _ = ∑ i ∈ M, E 0 i * ((∑ k ∈ M, A i k * E k ⊤) - A i ⊤ - ∑ k ∈ M, E i k * A k ⊤) :=
              Finset.sum_congr rfl fun i hi ↦ by rw [hEitopA i hi]
        _ = (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * E k ⊤) - (∑ i ∈ M, E 0 i * A i ⊤) -
              ∑ i ∈ M, G0 i * A i ⊤ := by
              simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp only [G0, Finset.sum_mul, mul_assoc]
    have hSFA : SF * A ⊤ ⊤ =
        (∑ i ∈ M, ∑ k ∈ M, G0 i * A i k * E k ⊤) - 2 * ∑ i ∈ M, G0 i * A i ⊤ := by
      have h1 : SF * A ⊤ ⊤ =
          ∑ i ∈ M, G0 i * ((∑ k ∈ M, A i k * E k ⊤) - A i ⊤ - ∑ k ∈ M, E i k * A k ⊤) := by
        rw [← hSF_eq_G0]
        simp only [Finset.sum_mul, mul_assoc]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hEitopA i hi]
      have h2 :
          ∑ i ∈ M, G0 i * ((∑ k ∈ M, A i k * E k ⊤) - A i ⊤ - ∑ k ∈ M, E i k * A k ⊤) =
            (∑ i ∈ M, ∑ k ∈ M, G0 i * A i k * E k ⊤) - (∑ i ∈ M, G0 i * A i ⊤) -
              ∑ i ∈ M, G0_2 i * A i ⊤ := by
        simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
        refine congrArg (fun X ↦
          ((∑ i ∈ M, ∑ k ∈ M, G0 i * (A i k * E k ⊤)) - ∑ i ∈ M, G0 i * A i ⊤) - X) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [G0_2, Finset.sum_mul, mul_assoc]
      have hpos : ∑ i ∈ M, G0_2 i * A i ⊤ = ∑ i ∈ M, G0 i * A i ⊤ :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hG0_neg_one he0 i hi]
      rw [h1, h2, hpos]
      noncomm_ring
    have hT_eq : T = (∑ i ∈ M, E 0 i * A i ⊤) - ∑ j ∈ M, A 0 j * E j ⊤ := by
      simp only [T, Finset.sum_sub_distrib]
    rw [hlhs, hAS, hASF, hSA, hSFA, hC23, hT_eq]
    noncomm_ring
  · -- Case (iii): e = 0, f = 0
    rintro ⟨he0, he1⟩
    have hiff : E ^ 3 = E ↔ E 0 ⊤ = SF := by
      rw [hE3_eq_iff, hE3_0t, he0, he1, zero_mul, zero_mul, zero_mul, zero_add, zero_add,
        mul_zero, add_zero, eq_comm]
    refine ⟨hiff, fun hE3_eq ↦ ?_⟩
    rw [hAE_corner_iff, he0, he1, zero_mul, mul_zero, sub_self, add_zero,
      Ring.leftMulSubRightMul_apply, hiff.mp hE3_eq]
    have haE0k : ∀ k ∈ M,
        A 0 0 * E 0 k = (∑ i ∈ M, E 0 i * A i k) - ∑ i ∈ M, A 0 i * E i k := by
      intro k hk
      have h := hAE0j k hk
      rw [he0, zero_mul, zero_add] at h
      exact eq_sub_of_add_eq h
    have hEitopA : ∀ i ∈ M,
        E i ⊤ * A ⊤ ⊤ = (∑ k ∈ M, A i k * E k ⊤) - ∑ k ∈ M, E i k * A k ⊤ := by
      intro i hi
      have h := hAEitop i hi
      rw [he1, mul_zero, add_zero] at h
      calc E i ⊤ * A ⊤ ⊤
          = ((∑ k ∈ M, E i k * A k ⊤) + E i ⊤ * A ⊤ ⊤) - ∑ k ∈ M, E i k * A k ⊤ := by abel
        _ = (∑ k ∈ M, A i k * E k ⊤) - ∑ k ∈ M, E i k * A k ⊤ := by rw [← h]
    have hASF : A 0 0 * SF =
        (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k) - ∑ k ∈ M, A 0 k * E k ⊤ := by
      have h1 : A 0 0 * SF =
          ∑ j ∈ M, ((∑ i ∈ M, E 0 i * A i j) - ∑ i ∈ M, A 0 i * E i j) * Htop j := by
        rw [← hSF_eq_Htop]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [← mul_assoc, haE0k j hj]
      have h2 :
          ∑ j ∈ M, ((∑ i ∈ M, E 0 i * A i j) - ∑ i ∈ M, A 0 i * E i j) * Htop j =
            (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k) - ∑ k ∈ M, A 0 k * Htop_2 k := by
        simp only [sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
        rw [Finset.sum_comm (s := M) (t := M) (f := fun j i ↦ E 0 i * A i j * Htop j)]
        refine congrArg (fun X ↦ (∑ i ∈ M, ∑ k ∈ M, E 0 i * A i k * Htop k) - X) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Htop_2, Finset.mul_sum, mul_assoc]
      have hzero : ∑ k ∈ M, A 0 k * Htop_2 k = ∑ k ∈ M, A 0 k * E k ⊤ :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hHtop_zero he1 k hk]
      rw [h1, h2, hzero]
    have hSFA : SF * A ⊤ ⊤ =
        (∑ i ∈ M, ∑ k ∈ M, G0 i * A i k * E k ⊤) - ∑ i ∈ M, E 0 i * A i ⊤ := by
      have h1 : SF * A ⊤ ⊤ =
          ∑ i ∈ M, G0 i * ((∑ k ∈ M, A i k * E k ⊤) - ∑ k ∈ M, E i k * A k ⊤) := by
        rw [← hSF_eq_G0]
        simp only [Finset.sum_mul, mul_assoc]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hEitopA i hi]
      have h2 :
          ∑ i ∈ M, G0 i * ((∑ k ∈ M, A i k * E k ⊤) - ∑ k ∈ M, E i k * A k ⊤) =
            (∑ i ∈ M, ∑ k ∈ M, G0 i * A i k * E k ⊤) - ∑ i ∈ M, G0_2 i * A i ⊤ := by
        simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_assoc]
        refine congrArg (fun X ↦ (∑ i ∈ M, ∑ k ∈ M, G0 i * (A i k * E k ⊤)) - X) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [G0_2, Finset.sum_mul, mul_assoc]
      have hzero : ∑ i ∈ M, G0_2 i * A i ⊤ = ∑ i ∈ M, E 0 i * A i ⊤ :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hG0_zero he0 i hi]
      rw [h1, h2, hzero]
    have hT_eq : T = (∑ i ∈ M, E 0 i * A i ⊤) - ∑ k ∈ M, A 0 k * E k ⊤ := by
      simp only [T, Finset.sum_sub_distrib]
    rw [hASF, hSFA, hC23, hT_eq]
    abel
  · -- Case (iv): e = 1, f = -1
    rintro ⟨he0, he1⟩
    have hSF0 : SF = 0 := by
      have h1 : ∑ j ∈ M, G0_2 j * E j ⊤ = -SF := by
        calc ∑ j ∈ M, G0_2 j * E j ⊤
            = ∑ j ∈ M, -(G0 j * E j ⊤) :=
                Finset.sum_congr rfl fun j hj ↦ by rw [hG0_one he0 j hj, neg_mul]
          _ = -∑ j ∈ M, G0 j * E j ⊤ := Finset.sum_neg_distrib _
          _ = -SF := by rw [hSF_eq_G0]
      have h2 : ∑ i ∈ M, E 0 i * Htop_2 i = SF := by
        calc ∑ i ∈ M, E 0 i * Htop_2 i
            = ∑ i ∈ M, E 0 i * Htop i :=
                Finset.sum_congr rfl fun i hi ↦ by rw [hHtop_neg_one he1 i hi]
          _ = SF := hSF_eq_Htop
      have h2SF : 2 * SF = 0 := by
        have h : SF = -SF := h2.symm.trans (hGF2D_eq.symm.trans h1)
        calc 2 * SF = SF + SF := two_mul SF
          _ = -SF + SF := by nth_rw 1 [h]
          _ = 0 := neg_add_cancel SF
      exact cancel_two_of_isUnit hu2 h2SF
    refine ⟨hE3_eq_iff.mpr ?_, ?_⟩
    · rw [hE3_0t, he0, he1, hSF0]
      noncomm_ring
    · rw [hAE_corner_iff, he0, he1]
      have h2c : (1 : R) * A 0 ⊤ - A 0 ⊤ * -1 = 2 * A 0 ⊤ := by noncomm_ring
      rw [h2c]
  · -- Case (v): e = -1, f = 1
    rintro ⟨he0, he1⟩
    have hSF0 : SF = 0 := by
      have h1 : ∑ j ∈ M, G0_2 j * E j ⊤ = SF := by
        calc ∑ j ∈ M, G0_2 j * E j ⊤
            = ∑ j ∈ M, G0 j * E j ⊤ :=
                Finset.sum_congr rfl fun j hj ↦ by rw [hG0_neg_one he0 j hj]
          _ = SF := hSF_eq_G0
      have h2 : ∑ i ∈ M, E 0 i * Htop_2 i = -SF := by
        calc ∑ i ∈ M, E 0 i * Htop_2 i
            = ∑ i ∈ M, -(E 0 i * Htop i) :=
                Finset.sum_congr rfl fun i hi ↦ by rw [hHtop_one he1 i hi, mul_neg]
          _ = -∑ i ∈ M, E 0 i * Htop i := Finset.sum_neg_distrib _
          _ = -SF := by rw [hSF_eq_Htop]
      have h2SF : 2 * SF = 0 := by
        have h : SF = -SF := h1.symm.trans (hGF2D_eq.trans h2)
        calc 2 * SF = SF + SF := two_mul SF
          _ = -SF + SF := by nth_rw 1 [h]
          _ = 0 := neg_add_cancel SF
      exact cancel_two_of_isUnit hu2 h2SF
    refine ⟨hE3_eq_iff.mpr ?_, ?_⟩
    · rw [hE3_0t, he0, he1, hSF0]
      noncomm_ring
    · rw [hAE_corner_iff, he0, he1]
      have h2c : (-1 : R) * A 0 ⊤ - A 0 ⊤ * 1 = -(2 * A 0 ⊤) := by noncomm_ring
      rw [h2c, ← sub_eq_add_neg]
  · -- Case (vi): e = 1, f = 0
    rintro ⟨he0, he1⟩
    have hSF : SF = -S := by
      have h1 : ∑ j ∈ M, G0_2 j * E j ⊤ = -SF := by
        calc ∑ j ∈ M, G0_2 j * E j ⊤
            = ∑ j ∈ M, -(G0 j * E j ⊤) :=
                Finset.sum_congr rfl fun j hj ↦ by rw [hG0_one he0 j hj, neg_mul]
          _ = -∑ j ∈ M, G0 j * E j ⊤ := Finset.sum_neg_distrib _
          _ = -SF := by rw [hSF_eq_G0]
      have h2 : ∑ i ∈ M, E 0 i * Htop_2 i = S :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hHtop_zero he1 i hi]
      exact neg_eq_iff_eq_neg.mp (h1.symm.trans (hGF2D_eq.trans h2))
    refine ⟨hE3_eq_iff.mpr ?_, ?_⟩
    · rw [hE3_0t, he0, he1, hSF]
      noncomm_ring
    · rw [hAE_corner_iff, he0, he1, one_mul, mul_zero, sub_zero]
  · -- Case (vii): e = 0, f = 1
    rintro ⟨he0, he1⟩
    have hSF : SF = -S := by
      have h1 : ∑ j ∈ M, G0_2 j * E j ⊤ = S :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hG0_zero he0 j hj]
      have h2 : ∑ i ∈ M, E 0 i * Htop_2 i = -SF := by
        calc ∑ i ∈ M, E 0 i * Htop_2 i
            = ∑ i ∈ M, -(E 0 i * Htop i) :=
                Finset.sum_congr rfl fun i hi ↦ by rw [hHtop_one he1 i hi, mul_neg]
          _ = -∑ i ∈ M, E 0 i * Htop i := Finset.sum_neg_distrib _
          _ = -SF := by rw [hSF_eq_Htop]
      exact neg_eq_iff_eq_neg.mp (h2.symm.trans (hGF2D_eq.symm.trans h1))
    refine ⟨hE3_eq_iff.mpr ?_, ?_⟩
    · rw [hE3_0t, he0, he1, hSF]
      noncomm_ring
    · rw [hAE_corner_iff, he0, he1, zero_mul, mul_one, zero_sub, ← sub_eq_add_neg]
  · -- Case (viii): e = -1, f = 0
    rintro ⟨he0, he1⟩
    have hSF : SF = S := by
      have h1 : ∑ j ∈ M, G0_2 j * E j ⊤ = SF := by
        calc ∑ j ∈ M, G0_2 j * E j ⊤
            = ∑ j ∈ M, G0 j * E j ⊤ :=
                Finset.sum_congr rfl fun j hj ↦ by rw [hG0_neg_one he0 j hj]
          _ = SF := hSF_eq_G0
      have h2 : ∑ i ∈ M, E 0 i * Htop_2 i = S :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hHtop_zero he1 i hi]
      exact h1.symm.trans (hGF2D_eq.trans h2)
    refine ⟨hE3_eq_iff.mpr ?_, ?_⟩
    · rw [hE3_0t, he0, he1, hSF]
      noncomm_ring
    · rw [hAE_corner_iff, he0, he1, neg_one_mul, mul_zero, sub_zero, ← sub_eq_add_neg]
  · -- Case (w): e = 0, f = -1
    rintro ⟨he0, he1⟩
    have hSF : SF = S := by
      have h1 : ∑ j ∈ M, G0_2 j * E j ⊤ = S :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hG0_zero he0 j hj]
      have h2 : ∑ i ∈ M, E 0 i * Htop_2 i = SF := by
        calc ∑ i ∈ M, E 0 i * Htop_2 i
            = ∑ i ∈ M, E 0 i * Htop i :=
                Finset.sum_congr rfl fun i hi ↦ by rw [hHtop_neg_one he1 i hi]
          _ = SF := hSF_eq_Htop
      exact h2.symm.trans (hGF2D_eq.symm.trans h1)
    refine ⟨hE3_eq_iff.mpr ?_, ?_⟩
    · rw [hE3_0t, he0, he1, hSF]
      noncomm_ring
    · rw [hAE_corner_iff, he0, he1, zero_mul, mul_neg_one, zero_sub, neg_neg]

private lemma mul_left_corner_update_ne {n : ℕ} [NeZero n]
    {X Y Y' : Matrix (Fin n) (Fin n) R}
    (hX : X.IsUpperTriangular)
    (hYY' : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → Y' a b = Y a b)
    {a b : Fin n} (hab : (a, b) ≠ (0, ⊤)) :
    (X * Y') a b = (X * Y) a b := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hkb : (k, b) = (0, ⊤)
  · rcases Prod.ext_iff.mp hkb with ⟨rfl, rfl⟩
    have ha0 : 0 < a := lt_of_le_of_ne (Fin.zero_le a) fun h ↦ hab (Prod.ext h.symm rfl)
    rw [hX ha0, zero_mul, zero_mul]
  · rw [hYY' k b hkb]

private lemma mul_right_corner_update_ne {n : ℕ} [NeZero n]
    {X X' Y : Matrix (Fin n) (Fin n) R}
    (hY : Y.IsUpperTriangular)
    (hXX' : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → X' a b = X a b)
    {a b : Fin n} (hab : (a, b) ≠ (0, ⊤)) :
    (X' * Y) a b = (X * Y) a b := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hak : (a, k) = (0, ⊤)
  · rcases Prod.ext_iff.mp hak with ⟨rfl, rfl⟩
    have hbtop : b < ⊤ := lt_of_le_of_ne le_top fun h ↦ hab (Prod.ext rfl h)
    rw [hY hbtop, mul_zero, mul_zero]
  · rw [hXX' a k hak]

private lemma exists_tripotent_corner_entry_of_workhorse {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (u2 : Rˣ) (hu2 : (u2 : R) = 2)
    {A E : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperTriangular) (hE : E.IsUpperTriangular)
    (hE3 : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → (E ^ 3 - E) a b = 0)
    (hAE : ∀ a b : Fin n, (a, b) ≠ (0, ⊤) → (A * E - E * A) a b = 0)
    (h0 : E 0 0 = 0 ∨ E 0 0 = 1 ∨ E 0 0 = -1)
    (h1 : E ⊤ ⊤ = 0 ∨ E ⊤ ⊤ = 1 ∨ E ⊤ ⊤ = -1)
    (hcase : E 0 0 = E ⊤ ⊤ ∨ Function.Surjective (Ring.leftMulSubRightMul (A 0 0) (A ⊤ ⊤))) :
    ∃ z : R,
      let E' : Matrix (Fin n) (Fin n) R :=
        Matrix.of fun a b ↦ if a = 0 ∧ b = ⊤ then z else E a b
      E'.IsUpperTriangular ∧ E' ^ 3 = E' ∧ A * E' = E' * A := by
  by_cases hsub : Subsingleton R
  · exact ⟨0, fun _ _ _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have hnt : Nontrivial R := not_subsingleton_iff_nontrivial.mp hsub
  have h01 : (0 : R) ≠ 1 := zero_ne_one
  have h0m1 : (0 : R) ≠ -1 := fun h ↦ zero_ne_one (neg_eq_zero.mp h.symm).symm
  have h1m1 : (1 : R) ≠ -1 := fun h ↦ by
    have h20 : (2 : R) = 0 := by
      calc (2 : R) = 1 + 1 := one_add_one_eq_two.symm
        _ = 1 + -1 := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel 1
    exact u2.ne_zero (hu2.trans h20)
  have h0top : (0 : Fin n) < ⊤ := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_top]
    omega
  let upd (z : R) : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun a b ↦ if a = 0 ∧ b = ⊤ then z else E a b
  have upd_tri (z : R) : (upd z).IsUpperTriangular := by
    intro a b hba
    have hnot : ¬ (a = 0 ∧ b = ⊤) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm h0top hba
    simp [upd, hnot, hE hba]
  have upd_ne (z : R) (a b : Fin n) (hab : (a, b) ≠ (0, ⊤)) : upd z a b = E a b := by
    have hnot : ¬ (a = 0 ∧ b = ⊤) := fun h ↦ hab (Prod.ext h.1 h.2)
    simp [upd, hnot]
  have upd_00 (z : R) : upd z 0 0 = E 0 0 :=
    upd_ne z 0 0 fun h ↦ h0top.ne (Prod.ext_iff.mp h).2
  have upd_toptop (z : R) : upd z ⊤ ⊤ = E ⊤ ⊤ :=
    upd_ne z ⊤ ⊤ fun h ↦ h0top.ne (Prod.ext_iff.mp h).1.symm
  have upd_0top (z : R) : upd z 0 ⊤ = z := by simp [upd]
  have upd_hE3 (z : R) (a b : Fin n) (hab : (a, b) ≠ (0, ⊤)) :
      (upd z ^ 3 - upd z) a b = 0 := by
    have h2_ne : ∀ p q : Fin n, (p, q) ≠ (0, ⊤) → (upd z * upd z) p q = (E * E) p q :=
      fun p q hpq ↦ by
        rw [mul_left_corner_update_ne (upd_tri z) (upd_ne z) hpq,
          mul_right_corner_update_ne hE (upd_ne z) hpq]
    rw [Matrix.sub_apply, pow_succ, sq,
      mul_left_corner_update_ne ((upd_tri z).mul (upd_tri z)) (upd_ne z) hab,
      mul_right_corner_update_ne hE h2_ne hab, ← sq, ← pow_succ, upd_ne z a b hab]
    exact hE3 a b hab
  have upd_hAE (z : R) (a b : Fin n) (hab : (a, b) ≠ (0, ⊤)) :
      (A * upd z - upd z * A) a b = 0 := by
    rw [Matrix.sub_apply,
      mul_left_corner_update_ne hA (upd_ne z) hab,
      mul_right_corner_update_ne hA (upd_ne z) hab]
    exact hAE a b hab
  let M : Finset (Fin n) := Finset.Ioo 0 ⊤
  let S : R := ∑ k ∈ M, E 0 k * E k ⊤
  let SF : R := ∑ i ∈ M, ∑ k ∈ M, E 0 i * E i k * E k ⊤
  let T : R := ∑ k ∈ M, (E 0 k * A k ⊤ - A 0 k * E k ⊤)
  have upd_S (z : R) : (∑ k ∈ M, upd z 0 k * upd z k ⊤) = S :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_Ioo.mp hk
      rw [upd_ne z 0 k (fun h ↦ hk'.2.ne (Prod.ext_iff.mp h).2),
        upd_ne z k ⊤ (fun h ↦ hk'.1.ne' (Prod.ext_iff.mp h).1)]
  have upd_SF (z : R) : (∑ i ∈ M, ∑ k ∈ M, upd z 0 i * upd z i k * upd z k ⊤) = SF :=
    Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k hk ↦ by
      have hi' := Finset.mem_Ioo.mp hi
      have hk' := Finset.mem_Ioo.mp hk
      rw [upd_ne z 0 i (fun h ↦ hi'.2.ne (Prod.ext_iff.mp h).2),
        upd_ne z i k (fun h ↦ hi'.1.ne' (Prod.ext_iff.mp h).1),
        upd_ne z k ⊤ (fun h ↦ hk'.1.ne' (Prod.ext_iff.mp h).1)]
  have upd_T (z : R) :
      (∑ k ∈ M, (upd z 0 k * A k ⊤ - A 0 k * upd z k ⊤)) = T :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk' := Finset.mem_Ioo.mp hk
      rw [upd_ne z 0 k (fun h ↦ hk'.2.ne (Prod.ext_iff.mp h).2),
        upd_ne z k ⊤ (fun h ↦ hk'.1.ne' (Prod.ext_iff.mp h).1)]
  have hwork (z : R) :=
    tripotent_workhorse hn u2 hu2 hA (upd_tri z) (upd_hE3 z) (upd_hAE z)
  rcases h0 with h00 | h00 | h00 <;> rcases h1 with h11 | h11 | h11
  · -- (0, 0)
    refine ⟨SF, upd_tri SF, ?_⟩
    have hw := (hwork SF).2.2.1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
    have hE3_eq : upd SF ^ 3 = upd SF := hw.1.mpr (by rw [upd_0top, upd_SF])
    exact ⟨hE3_eq, hw.2 hE3_eq⟩
  · -- (0, 1)
    rcases hcase with hdiag | hsurj
    · exact absurd (h00.symm.trans (hdiag.trans h11)) h01
    · obtain ⟨z, hz⟩ := hsurj (T - A 0 ⊤)
      refine ⟨z, upd_tri z, ?_⟩
      have hw := (hwork z).2.2.2.2.2.2.1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
      exact ⟨hw.1, hw.2.mpr (by rw [upd_0top, upd_T, hz])⟩
  · -- (0, -1)
    rcases hcase with hdiag | hsurj
    · exact absurd (h00.symm.trans (hdiag.trans h11)) h0m1
    · obtain ⟨z, hz⟩ := hsurj (T + A 0 ⊤)
      refine ⟨z, upd_tri z, ?_⟩
      have hw := (hwork z).2.2.2.2.2.2.2.2 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
      exact ⟨hw.1, hw.2.mpr (by rw [upd_0top, upd_T, hz])⟩
  · -- (1, 0)
    rcases hcase with hdiag | hsurj
    · exact absurd (h00.symm.trans (hdiag.trans h11)) h01.symm
    · obtain ⟨z, hz⟩ := hsurj (T + A 0 ⊤)
      refine ⟨z, upd_tri z, ?_⟩
      have hw := (hwork z).2.2.2.2.2.1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
      exact ⟨hw.1, hw.2.mpr (by rw [upd_0top, upd_T, hz])⟩
  · -- (1, 1)
    let z0 : R := -(↑u2⁻¹ * (SF + 2 * S))
    refine ⟨z0, upd_tri z0, ?_⟩
    have hw := (hwork z0).1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
    have hE3_eq : upd z0 ^ 3 = upd z0 := hw.1.mpr (by rw [upd_0top, upd_SF, upd_S])
    exact ⟨hE3_eq, hw.2 hE3_eq⟩
  · -- (1, -1)
    rcases hcase with hdiag | hsurj
    · exact absurd (h00.symm.trans (hdiag.trans h11)) h1m1
    · obtain ⟨z, hz⟩ := hsurj (T + 2 * A 0 ⊤)
      refine ⟨z, upd_tri z, ?_⟩
      have hw := (hwork z).2.2.2.1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
      exact ⟨hw.1, hw.2.mpr (by rw [upd_0top, upd_T, hz])⟩
  · -- (-1, 0)
    rcases hcase with hdiag | hsurj
    · exact absurd (h00.symm.trans (hdiag.trans h11)) h0m1.symm
    · obtain ⟨z, hz⟩ := hsurj (T - A 0 ⊤)
      refine ⟨z, upd_tri z, ?_⟩
      have hw := (hwork z).2.2.2.2.2.2.2.1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
      exact ⟨hw.1, hw.2.mpr (by rw [upd_0top, upd_T, hz])⟩
  · -- (-1, 1)
    rcases hcase with hdiag | hsurj
    · exact absurd (h00.symm.trans (hdiag.trans h11)) h1m1.symm
    · obtain ⟨z, hz⟩ := hsurj (T - 2 * A 0 ⊤)
      refine ⟨z, upd_tri z, ?_⟩
      have hw := (hwork z).2.2.2.2.1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
      exact ⟨hw.1, hw.2.mpr (by rw [upd_0top, upd_T, hz])⟩
  · -- (-1, -1)
    let z0 : R := -(↑u2⁻¹ * (SF - 2 * S))
    refine ⟨z0, upd_tri z0, ?_⟩
    have hw := (hwork z0).2.1 ⟨by rw [upd_00, h00], by rw [upd_toptop, h11]⟩
    have hE3_eq : upd z0 ^ 3 = upd z0 := hw.1.mpr (by rw [upd_0top, upd_SF, upd_S])
    exact ⟨hE3_eq, hw.2 hE3_eq⟩

private lemma upper_cube_sub_eq_of_lt {n : ℕ} {A E E' : Matrix (Fin n) (Fin n) R}
    (hA : A.IsUpperTriangular) (hE : E.IsUpperTriangular) (hE' : E'.IsUpperTriangular)
    {k : ℕ} (hagree : ∀ a b : Fin n, b.1 - a.1 < k → E' a b = E a b)
    {i j : Fin n} (hij : j.1 - i.1 < k) :
    (E' ^ 3 - E') i j = (E ^ 3 - E) i j ∧ (A * E' - E' * A) i j = (A * E - E * A) i j := by
  have hE2_agree : ∀ a b : Fin n, b.1 - a.1 < k → (E' * E') a b = (E * E) a b := by
    intro a b hab
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hta : t < a
    · simp only [hE' hta, hE hta, zero_mul]
    · by_cases hbt : b < t
      · simp only [hE' hbt, hE hbt, mul_zero]
      · have ha1 : a.1 ≤ t.1 := not_lt.mp hta
        have hb1 : t.1 ≤ b.1 := not_lt.mp hbt
        rw [hagree a t (by omega), hagree t b (by omega)]
  have hE3 : (E' ^ 3) i j = (E ^ 3) i j := by
    rw [pow_succ, sq, pow_succ, sq, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hti : t < i
    · simp only [(hE'.mul hE') hti, (hE.mul hE) hti, zero_mul]
    · by_cases hjt : j < t
      · simp only [hE' hjt, hE hjt, mul_zero]
      · have hi1 : i.1 ≤ t.1 := not_lt.mp hti
        have hj1 : t.1 ≤ j.1 := not_lt.mp hjt
        rw [hE2_agree i t (by omega), hagree t j (by omega)]
  have hAE : (A * E') i j = (A * E) i j := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hti : t < i
    · simp only [hA hti, zero_mul]
    · by_cases hjt : j < t
      · simp only [hE' hjt, hE hjt, mul_zero]
      · have hi1 : i.1 ≤ t.1 := not_lt.mp hti
        have hj1 : t.1 ≤ j.1 := not_lt.mp hjt
        rw [hagree t j (by omega)]
  have hEA : (E' * A) i j = (E * A) i j := by
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hti : t < i
    · simp only [hE' hti, hE hti, zero_mul]
    · by_cases hjt : j < t
      · simp only [hA hjt, mul_zero]
      · have hi1 : i.1 ≤ t.1 := not_lt.mp hti
        have hj1 : t.1 ≤ j.1 := not_lt.mp hjt
        rw [hagree i t (by omega)]
  exact ⟨by rw [Matrix.sub_apply, Matrix.sub_apply, hE3, hagree i j hij],
    by rw [Matrix.sub_apply, Matrix.sub_apply, hAE, hEA]⟩

/-- **Diagonal tripotent lifting** (Lemma 4.3, `main.tex:753–759`): over a local ring `R` with
`IsUnit (2 : R)`, given `A : upperTriangularSubring (Fin n) R` and a diagonal template
`eDiag : Fin n → R` of tripotents in `R` such that `eDiag i = eDiag j` whenever `i < j` and
`Ring.leftMulSubRightMul (A.1 i i) (A.1 j j)` is not surjective, there exists a commuting
tripotent `E : upperTriangularSubring (Fin n) R` with `E.1 i i = eDiag i` for every `i`. -/
theorem exists_tripotent_commute_of_diag [IsLocalRing R] (h2 : IsUnit (2 : R)) {n : ℕ}
    (A : upperTriangularSubring (Fin n) R) (eDiag : Fin n → R)
    (he : ∀ i : Fin n, IsTripotentElem (eDiag i))
    (hsurj : ∀ i j : Fin n, i < j →
      ¬ Function.Surjective (Ring.leftMulSubRightMul (A.1 i i) (A.1 j j)) →
        eDiag i = eDiag j) :
    ∃ E : upperTriangularSubring (Fin n) R,
      IsTripotentElem E ∧ Commute A E ∧ ∀ i : Fin n, E.1 i i = eDiag i := by
  classical
  obtain ⟨u2, hu2⟩ := h2
  have he_cases : ∀ i : Fin n, eDiag i = 0 ∨ eDiag i = 1 ∨ eDiag i = -1 := fun i ↦
    IsLocalRing.eq_zero_or_one_or_neg_one_of_isTripotentElem ⟨u2, hu2⟩ (he i)
  have hA : A.1.IsUpperTriangular := mem_upperTriangularSubring.mp A.2
  have hind : ∀ m : ℕ, ∃ E : Matrix (Fin n) (Fin n) R,
      E.IsUpperTriangular ∧ (∀ i : Fin n, E i i = eDiag i) ∧
        ∀ i j : Fin n, j.1 - i.1 < m + 1 →
          (E ^ 3 - E) i j = 0 ∧ (A.1 * E - E * A.1) i j = 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨Matrix.diagonal eDiag, blockTriangular_diagonal eDiag,
        fun i ↦ Matrix.diagonal_apply_eq eDiag i, fun i j hij ↦ ?_⟩
      have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
      have hE : (Matrix.diagonal eDiag).IsUpperTriangular := blockTriangular_diagonal eDiag
      rcases lt_or_eq_of_le hji with hlt | rfl
      · rw [Matrix.sub_apply, (hE.pow 3) hlt, hE hlt, sub_zero,
          Matrix.sub_apply, (hA.mul hE) hlt, (hE.mul hA) hlt, sub_zero]
        exact ⟨rfl, rfl⟩
      · have hE3_diag : ((Matrix.diagonal eDiag) ^ 3) j j = (eDiag j) ^ 3 := by
          rw [pow_succ, sq, mul_apply_diag_of_isUpperTriangular (hE.mul hE) hE j,
            mul_apply_diag_of_isUpperTriangular hE hE j, Matrix.diagonal_apply_eq,
            ← sq, ← pow_succ]
        rw [Matrix.sub_apply, hE3_diag, Matrix.diagonal_apply_eq, (he j).eq, sub_self,
          Matrix.sub_apply, mul_apply_diag_of_isUpperTriangular hA hE j,
          mul_apply_diag_of_isUpperTriangular hE hA j, Matrix.diagonal_apply_eq]
        rcases he_cases j with hj0 | hj1 | hjm1
        · simp [hj0]
        · simp [hj1]
        · simp [hjm1]
    | succ m ih =>
      obtain ⟨E, hE, hdiag, hstep⟩ := ih
      let k : ℕ := m + 1
      have hcorner (i j : Fin n) (hdiff : j.1 - i.1 = k) :
          ∃ z : R,
            let e := Matrix.intervalEmb i j (Fin.le_iff_val_le_val.mpr (by omega))
            let E' : Matrix (Fin (j.1 - i.1 + 1)) (Fin (j.1 - i.1 + 1)) R :=
              Matrix.of fun p q ↦ if p = 0 ∧ q = ⊤ then z else E.submatrix e e p q
            E'.IsUpperTriangular ∧ E' ^ 3 = E' ∧
              A.1.submatrix e e * E' = E' * A.1.submatrix e e := by
        have hij_le : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
        have hij_lt : i < j := Fin.lt_def.mpr (by omega)
        let e := Matrix.intervalEmb i j hij_le
        have hn2 : 2 ≤ j.1 - i.1 + 1 := by omega
        have he_ord := Matrix.ordConnected_range_intervalEmb i j hij_le
        have hAsub : (A.1.submatrix e e).IsUpperTriangular :=
          hA.submatrix_of_strictMono (Matrix.strictMono_intervalEmb i j hij_le)
        have hEsub : (E.submatrix e e).IsUpperTriangular :=
          hE.submatrix_of_strictMono (Matrix.strictMono_intervalEmb i j hij_le)
        have hEsub3 : ∀ p q : Fin (j.1 - i.1 + 1), (p, q) ≠ (0, ⊤) →
            ((E.submatrix e e) ^ 3 - E.submatrix e e) p q = 0 := by
          intro p q hpq
          rw [← hE.submatrix_pow e he_ord 3, Matrix.sub_apply, Matrix.submatrix_apply,
            Matrix.submatrix_apply, ← Matrix.sub_apply]
          by_cases hqp : q < p
          · rw [Matrix.sub_apply, (hE.pow 3) (Matrix.strictMono_intervalEmb i j hij_le hqp),
              hE (Matrix.strictMono_intervalEmb i j hij_le hqp), sub_zero]
          · have hpq_le : p ≤ q := not_lt.mp hqp
            have hlt_k : (e q).1 - (e p).1 < k := by
              have hne : ¬ (p.1 = 0 ∧ q.1 = j.1 - i.1) := by
                rintro ⟨hp0, hqt⟩
                apply hpq
                ext <;> simp [hp0, hqt, Fin.val_top]
              have hp1 : p.1 ≤ q.1 := hpq_le
              have hq1 : q.1 ≤ j.1 - i.1 := by have := q.isLt; omega
              simp only [e, Matrix.intervalEmb_apply_val]
              omega
            exact (hstep (e p) (e q) hlt_k).1
        have hAEsub : ∀ p q : Fin (j.1 - i.1 + 1), (p, q) ≠ (0, ⊤) →
            (A.1.submatrix e e * E.submatrix e e -
              E.submatrix e e * A.1.submatrix e e) p q = 0 := by
          intro p q hpq
          rw [← hA.submatrix_mul hE e he_ord, ← hE.submatrix_mul hA e he_ord,
            Matrix.sub_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, ← Matrix.sub_apply]
          by_cases hqp : q < p
          · rw [Matrix.sub_apply, (hA.mul hE) (Matrix.strictMono_intervalEmb i j hij_le hqp),
              (hE.mul hA) (Matrix.strictMono_intervalEmb i j hij_le hqp), sub_zero]
          · have hpq_le : p ≤ q := not_lt.mp hqp
            have hlt_k : (e q).1 - (e p).1 < k := by
              have hne : ¬ (p.1 = 0 ∧ q.1 = j.1 - i.1) := by
                rintro ⟨hp0, hqt⟩
                apply hpq
                ext <;> simp [hp0, hqt, Fin.val_top]
              have hp1 : p.1 ≤ q.1 := hpq_le
              have hq1 : q.1 ≤ j.1 - i.1 := by have := q.isLt; omega
              simp only [e, Matrix.intervalEmb_apply_val]
              omega
            exact (hstep (e p) (e q) hlt_k).2
        have hsub00 : E.submatrix e e 0 0 = eDiag i := by simp [e, hdiag i]
        have hsubtt : E.submatrix e e ⊤ ⊤ = eDiag j := by
          have htop : (⊤ : Fin (j.1 - i.1 + 1)) = Fin.last (j.1 - i.1) := rfl
          simp [e, htop, hdiag j]
        have hA00 : A.1.submatrix e e 0 0 = A.1 i i := by simp [e]
        have hAtt : A.1.submatrix e e ⊤ ⊤ = A.1 j j := by
          have htop : (⊤ : Fin (j.1 - i.1 + 1)) = Fin.last (j.1 - i.1) := rfl
          simp [e, htop]
        have hcase : E.submatrix e e 0 0 = E.submatrix e e ⊤ ⊤ ∨
            Function.Surjective
              (Ring.leftMulSubRightMul (A.1.submatrix e e 0 0) (A.1.submatrix e e ⊤ ⊤)) := by
          rw [hsub00, hsubtt, hA00, hAtt, or_iff_not_imp_right]
          exact hsurj i j hij_lt
        exact exists_tripotent_corner_entry_of_workhorse hn2 u2 hu2 hAsub hEsub hEsub3 hAEsub
          (hsub00 ▸ he_cases i) (hsubtt ▸ he_cases j) hcase
      let E' : Matrix (Fin n) (Fin n) R :=
        Matrix.of fun i j ↦
          if hdiff : j.1 - i.1 = k then (hcorner i j hdiff).choose else E i j
      have hE'tri : E'.IsUpperTriangular := by
        intro i j hji
        have hneq : j.1 - i.1 ≠ k := by
          have hlt : j.1 < i.1 := hji
          omega
        simp [E', hneq, hE hji]
      have hE'diag : ∀ i : Fin n, E' i i = eDiag i := fun i ↦ by
        have hneq : i.1 - i.1 ≠ k := by omega
        simp [E', hdiag i]
      have hE'agree : ∀ a b : Fin n, b.1 - a.1 < k → E' a b = E a b := fun a b hab ↦ by
        have hneq : b.1 - a.1 ≠ k := by omega
        simp [E', hneq]
      refine ⟨E', hE'tri, hE'diag, fun i j hij ↦ ?_⟩
      by_cases hlt : j.1 - i.1 < k
      · obtain ⟨h1, h2⟩ := upper_cube_sub_eq_of_lt hA hE hE'tri hE'agree hlt
        exact ⟨h1.trans (hstep i j hlt).1, h2.trans (hstep i j hlt).2⟩
      · have hdiff : j.1 - i.1 = k := by omega
        have hij_le : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
        let e := Matrix.intervalEmb i j hij_le
        have he_ord := Matrix.ordConnected_range_intervalEmb i j hij_le
        have hspec := (hcorner i j hdiff).choose_spec
        let E_loc : Matrix (Fin (j.1 - i.1 + 1)) (Fin (j.1 - i.1 + 1)) R :=
          Matrix.of fun p q ↦
            if p = 0 ∧ q = ⊤ then (hcorner i j hdiff).choose else E.submatrix e e p q
        have hsub_eq : E'.submatrix e e = E_loc := by
          ext p q
          simp only [Matrix.submatrix_apply, E_loc, Matrix.of_apply]
          by_cases hpq : p = 0 ∧ q = ⊤
          · rcases hpq with ⟨rfl, rfl⟩
            have htop : (⊤ : Fin (j.1 - i.1 + 1)) = Fin.last (j.1 - i.1) := rfl
            simp only [e, Matrix.intervalEmb_zero, htop, Matrix.intervalEmb_last,
              and_self, ↓reduceIte, E', Matrix.of_apply]
            split_ifs
            rfl
          · have hneq : (e q).1 - (e p).1 ≠ k := by
              have hne : ¬ (p.1 = 0 ∧ q.1 = j.1 - i.1) := by
                rintro ⟨hp0, hqt⟩
                apply hpq
                exact ⟨Fin.ext hp0, Fin.ext (by simpa [Fin.val_top] using hqt)⟩
              have hq1 : q.1 ≤ j.1 - i.1 := by have := q.isLt; omega
              simp only [e, Matrix.intervalEmb_apply_val]
              omega
            simp only [hpq, ↓reduceIte, E', Matrix.of_apply]
            split_ifs with heq <;> first | rfl | exact False.elim (hneq heq)
        have htop : (⊤ : Fin (j.1 - i.1 + 1)) = Fin.last (j.1 - i.1) := rfl
        have hE'sub_pow : (E' ^ 3) i j = (E_loc ^ 3) 0 ⊤ := by
          have h := congrArg (fun M : Matrix _ _ R ↦ M 0 ⊤) (hE'tri.submatrix_pow e he_ord 3)
          simpa [e, htop, hsub_eq] using h
        have hAE'sub_mul : (A.1 * E') i j = (A.1.submatrix e e * E_loc) 0 ⊤ := by
          have h := congrArg (fun M : Matrix _ _ R ↦ M 0 ⊤) (hA.submatrix_mul hE'tri e he_ord)
          simpa [e, htop, hsub_eq] using h
        have hE'Asub_mul : (E' * A.1) i j = (E_loc * A.1.submatrix e e) 0 ⊤ := by
          have h := congrArg (fun M : Matrix _ _ R ↦ M 0 ⊤) (hE'tri.submatrix_mul hA e he_ord)
          simpa [e, htop, hsub_eq] using h
        have hE'ij_eq : E' i j = E_loc 0 ⊤ := by
          have h := congrArg (fun M : Matrix _ _ R ↦ M 0 ⊤) hsub_eq
          simpa [e, htop] using h
        refine ⟨?_, ?_⟩
        · rw [Matrix.sub_apply, hE'sub_pow, hE'ij_eq, hspec.2.1, sub_self]
        · rw [Matrix.sub_apply, hAE'sub_mul, hE'Asub_mul, hspec.2.2, sub_self]
  obtain ⟨E, hE, hdiag, hfull⟩ := hind n
  have hlt_n : ∀ i j : Fin n, j.1 - i.1 < n + 1 := fun i j ↦ by
    have := j.isLt
    omega
  refine ⟨⟨E, mem_upperTriangularSubring.mpr hE⟩, ?_, ?_, hdiag⟩
  · rw [isTripotentElem_iff]
    ext i j
    exact sub_eq_zero.mp (hfull i j (hlt_n i j)).1
  · ext i j
    exact sub_eq_zero.mp (hfull i j (hlt_n i j)).2

end GeneralizedWorkhorse

end Matrix.upperTriangularSubring

end Papers.arxiv_2501_14632
