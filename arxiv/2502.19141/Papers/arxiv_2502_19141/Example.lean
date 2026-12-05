module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Reis, "Iterating additive polynomials
   over finite fields", arXiv:2502.19141, https://arxiv.org/abs/2502.19141, DOI:
   https://doi.org/10.1017/S0013091525000173. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2502_19141.AverageDegree
public import Papers.arxiv_2502_19141.Basic
public import Papers.arxiv_2502_19141.MainTheoremCore
public import Papers.arxiv_2502_19141.MainTheoremNilpotent
public import Papers.arxiv_2502_19141.PeriodicPoints
public import Papers.arxiv_2502_19141.RemarkLinearLower

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Example Over $\mathbb{F}_4$, Joint Non-Vacuity Witnesses, and Proof-Step Counterexamples

This module formalizes, under standard Lean axioms:
* The explicit example $A(X) = X^8 + \alpha X \in \mathbb{F}_4[X]$ ($\alpha^2 = \alpha + 1$),
  verifying $s_A(1) = 3$, $s_A(2) = 6$, $s_0 = 1$, $A_*(A(X)) = X^{256} - X^4$, non-nilpotence
  of the companion map over $\mathbb{F}_{64}$, $c_A = 3$, and
  $s_A(n) = 3 \cdot 2^{\lceil \log_2 n \rceil}$ for all $n \ge 2$, both over any 4-element field
  and specialized to `GaloisField 2 2`.
* Joint intended-domain non-vacuity witnesses over `GaloisField 2 2` simultaneously satisfying all
  hypotheses of the paper's main theorems.
* Compiling counterexamples to two intermediate proof steps in the source manuscript:
  1. Over $\mathbb{F}_2$, the inseparable additive polynomial
     $A(X) = (X^8 + X^4 + X^2 + X)^{32}$ has $s_A(1) = 4$, $s_0 = 1$, companion
     $A_* = (X^2 + X)^2$, $A_*^{(4)}$ not of the form $E(A(X))$, yet $s_2 = 5 > 4 = s_0 \cdot 2^2$.
  2. Over $\mathbb{F}_2$, the affine polynomial $B(X) = X^2 + X + 1$ has $M = s_B(1) = 2$, yet for
     all $n \ge 2$ the set of roots of $B^{(n)}$ in $\mathbb{F}_{2^M}$ is empty (and in
     $\mathbb{F}_{2^{s_A(1)}} = \mathbb{F}_2$ it is empty for all $n \ge 1$).
-/

@[expose] public section

namespace Papers.arxiv_2502_19141

open Polynomial

private lemma add_pow_two_pow_of_char_two {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (k : ℕ) (u v : R) : (u + v) ^ (2 ^ k) = u ^ (2 ^ k) + v ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    linear_combination (u ^ 2 ^ k * v ^ 2 ^ k) * h2

private lemma not_isExceptionalAdditive_of_two_coeffs {K : Type*} [Field K] {P : K[X]}
    {i j : ℕ} (hij : i < j) (hi : P.coeff i ≠ 0) (hj : P.coeff j ≠ 0) :
    ¬ IsExceptionalAdditive K P := by
  rintro ⟨a, h, heq⟩
  rw [heq, coeff_C_mul_X_pow] at hi hj
  have h1 : i = ringChar K ^ h := by by_contra hne; exact hi (by simp [hne])
  have h2 : j = ringChar K ^ h := by by_contra hne; exact hj (by simp [hne])
  omega

private lemma plateauMax_eq_of_mem_of_le {K : Type*} [Field K] [Finite K] {A : K[X]}
    {i m : ℕ} (hm0 : 0 < m)
    (hm : splittingDegIter K A m = splittingDegIter K A 1 * ringChar K ^ i)
    (hle : ∀ j, m < j →
      splittingDegIter K A j ≠ splittingDegIter K A 1 * ringChar K ^ i) :
    plateauMax K A i = m := by
  rw [plateauMax_def]
  have hmem : m ∈ {j : ℕ | 0 < j ∧ splittingDegIter K A j =
      splittingDegIter K A 1 * ringChar K ^ i} := ⟨hm0, hm⟩
  have hbd : ∀ j ∈ {j : ℕ | 0 < j ∧ splittingDegIter K A j =
      splittingDegIter K A 1 * ringChar K ^ i}, j ≤ m := fun j hj ↦ by
    by_contra hgt; exact hle j (Nat.lt_of_not_ge hgt) hj.2
  exact le_antisymm (csSup_le ⟨m, hmem⟩ hbd) (le_csSup ⟨m, hbd⟩ hmem)

/-! ### 1. Explicit Example Over $\mathbb{F}_4$ -/

section F4Example

/-- There exists an element $\alpha$ in `GaloisField 2 2` satisfying $\alpha^2 = \alpha + 1$. -/
theorem exists_root_X_sq_eq_add_one_galoisField_two_two :
    ∃ α : GaloisField 2 2, α ^ 2 = α + 1 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have hsub : ¬ Finset.univ ⊆ ({0, 1} : Finset (GaloisField 2 2)) := fun h ↦ by
    have := (Finset.card_le_card h).trans (Finset.card_insert_le _ _)
    rw [Finset.card_univ, hcard] at this
    exact absurd this (by simp)
  obtain ⟨α, _, hα⟩ := Finset.not_subset.mp hsub
  have hne0 : α ≠ 0 := fun h ↦ hα (Finset.mem_insert.mpr (Or.inl h))
  have hne1 : α ≠ 1 := fun h ↦ hα (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have h2 : (2 : GaloisField 2 2) = 0 := CharP.cast_eq_zero (GaloisField 2 2) 2
  have hpow4 : α ^ 4 = α := by simpa [hcard] using FiniteField.pow_card α
  have hprod : α * (α + 1) * (α ^ 2 + α + 1) = 0 := by
    linear_combination hpow4 + (α ^ 3 + α ^ 2 + α) * h2
  have hne_add : α + 1 ≠ 0 := fun h ↦ hne1 (by linear_combination h - h2)
  have hsum : α ^ 2 + α + 1 = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hne0 hne_add)
  exact ⟨α, by linear_combination hsum - (α + 1) * h2⟩

/-- The polynomial $X^8 + \alpha X \in K[X]$. -/
noncomputable def examplePoly {K : Type*} [Field K] (α : K) : K[X] := X ^ 8 + C α * X

/-- Definitional unfolding of `examplePoly`. -/
theorem examplePoly_def {K : Type*} [Field K] (α : K) :
    examplePoly α = X ^ 8 + C α * X := rfl

/-- The auxiliary polynomial $X^8 + \alpha^2 X \in K[X]$. -/
noncomputable def exampleR {K : Type*} [Field K] (α : K) : K[X] := X ^ 8 + C (α ^ 2) * X

/-- Definitional unfolding of `exampleR`. -/
theorem exampleR_def {K : Type*} [Field K] (α : K) :
    exampleR α = X ^ 8 + C (α ^ 2) * X := rfl

/-- The companion polynomial $R(X)^4 = (X^8 + \alpha^2 X)^4 \in K[X]$. -/
noncomputable def exampleCompanionPoly {K : Type*} [Field K] (α : K) : K[X] := exampleR α ^ 4

/-- Definitional unfolding of `exampleCompanionPoly`. -/
theorem exampleCompanionPoly_def {K : Type*} [Field K] (α : K) :
    exampleCompanionPoly α = exampleR α ^ 4 := rfl

private lemma ringChar_eq_two_of_natCard_eq_four {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) : ringChar K = 2 := by
  let _ := Fintype.ofFinite K
  obtain ⟨r, hp, hcr⟩ := FiniteField.card K (ringChar K)
  rw [← Nat.card_eq_fintype_card, hcard] at hcr
  have hdvd : ringChar K ∣ 2 ^ 2 := by
    rw [show 2 ^ 2 = ringChar K ^ (r : ℕ) by omega]; exact dvd_pow_self _ r.pos.ne'
  exact ((Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp (hp.dvd_of_dvd_pow hdvd)).symm

private lemma two_eq_zero_of_natCard_eq_four {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) : (2 : K) = 0 := by
  have _ : CharP K 2 := ringChar_eq_two_of_natCard_eq_four hcard ▸ ringChar.charP K
  simpa using CharP.cast_eq_zero K 2

private lemma two_poly_eq_zero_of_natCard_eq_four {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) : (2 : K[X]) = 0 := by
  rw [← map_ofNat C 2, two_eq_zero_of_natCard_eq_four hcard, C_0]

private lemma pow_four_eq_self_of_natCard_eq_four {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) (x : K) : x ^ 4 = x := by
  let _ := Fintype.ofFinite K
  have hf : Fintype.card K = 4 := (Nat.card_eq_fintype_card (α := K)).symm.trans hcard
  simpa [hf] using FiniteField.pow_card x

private lemma ne_zero_of_sq_eq_add_one {K : Type*} [Field K] {α : K}
    (hα : α ^ 2 = α + 1) : α ≠ 0 := by
  intro h0; rw [h0] at hα; norm_num at hα

private lemma alpha_cube_eq_one {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) : α ^ 3 = 1 := by
  linear_combination (α + 1) * hα + α * two_eq_zero_of_natCard_eq_four hcard

private lemma alpha_pow_32 {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) (α : K) : α ^ 32 = α ^ 2 := by
  have hα4 := pow_four_eq_self_of_natCard_eq_four hcard α
  rw [show (32 : ℕ) = 4 * 8 by norm_num, pow_mul, hα4,
    show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, hα4]

/-- Over any 4-element field $K$, `examplePoly α` is additive. -/
theorem isAdditivePoly_examplePoly {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) (α : K) : IsAdditivePoly K (examplePoly α) := by
  rw [examplePoly_def,
    show (8 : ℕ) = ringChar K ^ 3 by rw [ringChar_eq_two_of_natCard_eq_four hcard]; norm_num]
  exact (IsAdditivePoly.X_pow K 3).add
    (by simpa only [pow_zero, pow_one] using IsAdditivePoly.C_mul_X_pow K α 0)

/-- Over any 4-element field $K$, `exampleR α` is additive. -/
theorem isAdditivePoly_exampleR {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) (α : K) : IsAdditivePoly K (exampleR α) := by
  rw [exampleR_def,
    show (8 : ℕ) = ringChar K ^ 3 by rw [ringChar_eq_two_of_natCard_eq_four hcard]; norm_num]
  exact (IsAdditivePoly.X_pow K 3).add
    (by simpa only [pow_zero, pow_one] using IsAdditivePoly.C_mul_X_pow K (α ^ 2) 0)

/-- Over any 4-element field $K$, `exampleCompanionPoly α` is additive. -/
theorem isAdditivePoly_exampleCompanionPoly {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) (α : K) : IsAdditivePoly K (exampleCompanionPoly α) := by
  rw [exampleCompanionPoly_def, ← hcard]
  exact (isAdditivePoly_exampleR hcard α).pow_natCard

/-- For $\alpha$ satisfying $\alpha^2 = \alpha + 1$, `examplePoly α` is not exceptional additive. -/
theorem not_isExceptionalAdditive_examplePoly {K : Type*} [Field K]
    {α : K} (hα : α ^ 2 = α + 1) : ¬ IsExceptionalAdditive K (examplePoly α) :=
  not_isExceptionalAdditive_of_two_coeffs (i := 1) (j := 8) (by norm_num)
    (by simp [examplePoly_def, ne_zero_of_sq_eq_add_one hα]) (by simp [examplePoly_def])

/-- Over any 4-element field $K$, `exampleCompanionPoly α = X ^ 32 + C (α ^ 2) * X ^ 4`. -/
theorem exampleCompanionPoly_eq {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) (α : K) :
    exampleCompanionPoly α = X ^ 32 + C (α ^ 2) * X ^ 4 := by
  have h2 := two_poly_eq_zero_of_natCard_eq_four hcard
  rw [exampleCompanionPoly_def, exampleR_def, show (4 : ℕ) = 2 ^ 2 by norm_num,
    add_pow_two_pow_of_char_two h2 2]
  norm_num only
  rw [mul_pow, ← C_pow, pow_four_eq_self_of_natCard_eq_four hcard (α ^ 2), ← pow_mul]

/-- Over any 4-element field $K$ and $\alpha^2 = \alpha + 1$,
`exampleCompanionPoly α ∘ examplePoly α = frobeniusDiffPoly K 3 1`. -/
theorem exampleCompanionPoly_comp_examplePoly {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) :
    (exampleCompanionPoly α).comp (examplePoly α) = frobeniusDiffPoly K 3 1 := by
  have h2X := two_poly_eq_zero_of_natCard_eq_four hcard
  rw [exampleCompanionPoly_eq hcard α, add_comp, pow_comp, X_comp, mul_comp, C_comp, pow_comp,
    X_comp, examplePoly_def, show (32 : ℕ) = 2 ^ 5 by norm_num,
    add_pow_two_pow_of_char_two h2X 5, show (4 : ℕ) = 2 ^ 2 by norm_num,
    add_pow_two_pow_of_char_two h2X 2]
  norm_num only
  rw [mul_pow, mul_pow, ← C_pow, ← C_pow, ← pow_mul, ← pow_mul, alpha_pow_32 hcard α,
    pow_four_eq_self_of_natCard_eq_four hcard α, mul_add, ← mul_assoc, ← C_mul,
    show α ^ 2 * α = α ^ 3 by ring, alpha_cube_eq_one hcard hα, C_1, one_mul,
    frobeniusDiffPoly_def, hcard]
  norm_num only
  linear_combination (C (α ^ 2) * X ^ 32 + X ^ 4) * h2X

/-- Over any 4-element field $K$ and $\alpha^2 = \alpha + 1$,
`splittingDegIter K (examplePoly α) 1 = 3`. -/
theorem splittingDegIter_examplePoly_one {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) :
    splittingDegIter K (examplePoly α) 1 = 3 := by
  have hA := isAdditivePoly_examplePoly hcard α
  have hA0 := ne_zero_of_not_exceptionalAdditive (not_isExceptionalAdditive_examplePoly hα)
  have hwit : ∃ (r : ℕ) (B : K[X]), IsAdditivePoly K B ∧
      B.comp (examplePoly α) = frobeniusDiffPoly K 3 r :=
    ⟨1, exampleCompanionPoly α, isAdditivePoly_exampleCompanionPoly hcard α,
      exampleCompanionPoly_comp_examplePoly hcard hα⟩
  have hsp3 : ((examplePoly α).map (algebraMap K (extField K 3))).Splits :=
    ((splits_extField_tfae_frobeniusDiffPoly hA hA0 (by norm_num : 1 ≤ 3)).out 3 1).mp hwit
  have hdvd : splittingDegIter K (examplePoly α) 1 ∣ 3 := by
    rw [splittingDegIter_def, polyIterate_one, splittingDeg_dvd_iff (by norm_num : 1 ≤ 3)]
    exact hsp3
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exfalso
    have hsp1 : ((examplePoly α).map (algebraMap K (extField K 1))).Splits :=
      (splittingDeg_dvd_iff le_rfl).mp
        (by rw [← polyIterate_one (examplePoly α), ← splittingDegIter_def, h1])
    have hsep : (examplePoly α).Separable := hA.separable_iff_coeff_one_ne_zero.mpr
      (by simp [examplePoly_def, ne_zero_of_sq_eq_add_one hα])
    have hdeg1 := natDegree_le_of_dvd
      (separable_additive_dvd_frobeniusDiffPoly_zero hA hsep le_rfl hsp1)
      (frobeniusDiffPoly_ne_zero le_rfl 0)
    have hdeg_ex : (examplePoly α).natDegree = 8 := by
      rw [examplePoly_def, natDegree_add_eq_left_of_natDegree_lt
        ((natDegree_C_mul_le α X).trans_lt (by simp))]; simp
    have hdeg_frob : (frobeniusDiffPoly K 1 0).natDegree ≤ 4 := by
      rw [frobeniusDiffPoly_def, hcard, add_zero, pow_one, pow_zero, pow_one]
      exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    omega
  · exact h3

private lemma examplePoly_polyIterate_two {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) :
    (examplePoly α).polyIterate 2 = X ^ 64 + X ^ 8 + C (α ^ 2) * X := by
  have h2X := two_poly_eq_zero_of_natCard_eq_four hcard
  have hα8 : α ^ 8 = α ^ 2 := by
    rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, pow_four_eq_self_of_natCard_eq_four hcard α]
  have hsum : α ^ 2 + α = 1 := by
    linear_combination hα + α * two_eq_zero_of_natCard_eq_four hcard
  rw [polyIterate_two, examplePoly_def, add_comp, pow_comp, X_comp, mul_comp, C_comp, X_comp,
    show (8 : ℕ) = 2 ^ 3 by norm_num, add_pow_two_pow_of_char_two h2X 3]
  norm_num only
  rw [mul_pow, ← C_pow, ← pow_mul, hα8, mul_add, ← mul_assoc, ← C_mul]
  calc X ^ 8 ^ 2 + C (α ^ 2) * X ^ 8 + (C α * X ^ 8 + C (α * α) * X)
      = X ^ 64 + C (α ^ 2 + α) * X ^ 8 + C (α ^ 2) * X := by rw [C_add, ← sq]; ring
    _ = X ^ 64 + X ^ 8 + C (α ^ 2) * X := by rw [hsum, C_1, one_mul]

/-- Over any 4-element field $K$ and $\alpha^2 = \alpha + 1$,
`splittingDegIter K (examplePoly α) 2 = 6`. -/
theorem splittingDegIter_examplePoly_two {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) :
    splittingDegIter K (examplePoly α) 2 = 6 := by
  have hA := isAdditivePoly_examplePoly hcard α
  have hA0 := ne_zero_of_not_exceptionalAdditive (not_isExceptionalAdditive_examplePoly hα)
  have hchar := ringChar_eq_two_of_natCard_eq_four hcard
  have hs1 := splittingDegIter_examplePoly_one hcard hα
  rcases splittingDegIter_mul_char hA hA0 le_rfl with h | h
  · exfalso
    rw [one_mul, hchar, hs1] at h
    have hsp : (((examplePoly α).polyIterate 2).map (algebraMap K (extField K 3))).Splits :=
      (splittingDeg_dvd_iff (by norm_num : 1 ≤ 3)).mp (by rw [← splittingDegIter_def, h])
    have hit2 := examplePoly_polyIterate_two hcard hα
    have hc1 : ((examplePoly α).polyIterate 2).coeff 1 ≠ 0 := by
      rw [hit2, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow, coeff_C_mul_X]
      simpa using pow_ne_zero 2 (ne_zero_of_sq_eq_add_one hα)
    have hdvd := separable_additive_dvd_frobeniusDiffPoly_zero (hA.polyIterate 2)
      ((hA.polyIterate 2).separable_iff_coeff_one_ne_zero.mpr hc1) (by norm_num : 1 ≤ 3) hsp
    have hlt : (X ^ 8 + C (α ^ 2) * X : K[X]).degree < (X ^ 64 : K[X]).degree :=
      (degree_add_le _ _).trans_lt (max_lt (by rw [degree_X_pow, degree_X_pow]; norm_num)
        ((degree_C_mul_X_le _).trans_lt (by rw [degree_X_pow]; norm_num)))
    have hmonA : ((examplePoly α).polyIterate 2).Monic := by
      rw [hit2, add_assoc]; exact (monic_X_pow 64).add_of_left hlt
    have hmonF : (frobeniusDiffPoly K 3 0).Monic := by
      rw [frobeniusDiffPoly_def, hcard, add_zero, pow_zero, pow_one]
      exact (monic_X_pow _).sub_of_left (by rw [degree_X_pow, degree_X]; norm_num)
    have hdegF : (frobeniusDiffPoly K 3 0).natDegree ≤
        ((examplePoly α).polyIterate 2).natDegree := by
      rw [hit2, add_assoc, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow,
        frobeniusDiffPoly_def, hcard, add_zero, pow_zero, pow_one]
      exact (natDegree_sub_le _ _).trans (max_le (by norm_num) (by simp))
    have hcoeff8 := congrArg (fun P : K[X] ↦ P.coeff 8)
      (eq_of_monic_of_dvd_of_natDegree_le hmonA hmonF hdvd hdegF)
    rw [hit2, frobeniusDiffPoly_def, hcard, add_zero, pow_zero, pow_one, coeff_sub,
      coeff_X_pow, coeff_X, coeff_add, coeff_add, coeff_X_pow, coeff_X_pow,
      coeff_C_mul_X] at hcoeff8
    norm_num at hcoeff8
  · rwa [one_mul, hchar, hs1] at h

/-- Over any 4-element field $K$ and $\alpha^2 = \alpha + 1$,
`plateauMax K (examplePoly α) 0 = 1`. -/
theorem plateauMax_examplePoly_zero {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) :
    plateauMax K (examplePoly α) 0 = 1 :=
  plateauMax_eq_of_mem_of_le Nat.zero_lt_one (by simp) fun j hj ↦ by
    have hdvd := splittingDegIter_dvd_of_le (isAdditivePoly_examplePoly hcard α).eval_zero
      (by norm_num : 1 ≤ 2) (by omega : 2 ≤ j)
    rw [splittingDegIter_examplePoly_two hcard hα] at hdvd
    intro heq
    rw [heq, splittingDegIter_examplePoly_one hcard hα, pow_zero, mul_one] at hdvd
    exact absurd hdvd (by decide)

private theorem not_isNilpotent_exampleCompanionPoly_of_all {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) (M : ℕ) :
    ¬ IsNilpotent
      (additiveEvalAddEnd K (isAdditivePoly_exampleCompanionPoly hcard α) M) := by
  let L := AlgebraicClosure K
  have hα4 := pow_four_eq_self_of_natCard_eq_four hcard α
  have hα_pow : α ^ (4 ^ M) = α := by
    induction M with | zero => simp | succ M ih => rw [pow_succ, pow_mul, ih, hα4]
  let x : extField K M := ⟨algebraMap K L α, by rw [mem_extField, hcard, ← map_pow, hα_pow]⟩
  have hx_ne : x ≠ 0 := fun h0 ↦ ne_zero_of_sq_eq_add_one hα
    ((map_eq_zero (algebraMap K L)).mp (congrArg Subtype.val h0))
  have heval : (exampleCompanionPoly α).eval α = α := by
    rw [exampleCompanionPoly_eq hcard α, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_pow,
      eval_X, alpha_pow_32 hcard α, hα4, show α ^ 2 * α = α ^ 3 by ring,
      alpha_cube_eq_one hcard hα, hα]
    linear_combination two_eq_zero_of_natCard_eq_four hcard
  have hfix : additiveEvalAddEnd K (isAdditivePoly_exampleCompanionPoly hcard α) M x = x :=
    Subtype.ext (by
      rw [coe_additiveEvalAddEnd_apply]
      change aeval (algebraMap K L α) (exampleCompanionPoly α) = algebraMap K L α
      rw [aeval_algebraMap_apply, aeval_def, Algebra.algebraMap_self, eval₂_id, heval])
  have hpow_fix : ∀ k : ℕ,
      (additiveEvalAddEnd K (isAdditivePoly_exampleCompanionPoly hcard α) M ^ k) x = x := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      change (additiveEvalAddEnd K (isAdditivePoly_exampleCompanionPoly hcard α) M)
        ((additiveEvalAddEnd K (isAdditivePoly_exampleCompanionPoly hcard α) M ^ k) x) = x
      rw [ih, hfix]
  rintro ⟨k, hk⟩
  have h0 := hpow_fix k; rw [hk] at h0; exact hx_ne h0.symm

/-- Over any 4-element field $K$ and $\alpha^2 = \alpha + 1$, the companion map
$z \mapsto A_*(z)$ is not nilpotent over `extField K 3`. -/
theorem not_isNilpotent_exampleCompanionPoly {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) :
    ¬ IsNilpotent
      (additiveEvalAddEnd K (isAdditivePoly_exampleCompanionPoly hcard α) 3) :=
  not_isNilpotent_exampleCompanionPoly_of_all hcard hα 3

private lemma companion_spec_examplePoly {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) :
    limitConstant K (examplePoly α) = 3 ∧
      ∀ n : ℕ, 2 ≤ n →
        splittingDegIter K (examplePoly α) n = 3 * 2 ^ Nat.ceil (Real.logb 2 n) := by
  have hcomp : (exampleCompanionPoly α).comp
      ((examplePoly α).polyIterate (plateauMax K (examplePoly α) 0)) =
      frobeniusDiffPoly K (splittingDegIter K (examplePoly α) 1) 1 := by
    rw [plateauMax_examplePoly_zero hcard hα, polyIterate_one,
      splittingDegIter_examplePoly_one hcard hα]
    exact exampleCompanionPoly_comp_examplePoly hcard hα
  have hmain := companionPoly_limitConstant_le_and_eq_iff (isAdditivePoly_examplePoly hcard α)
    (not_isExceptionalAdditive_examplePoly hα) (exampleCompanionPoly α) (exampleR α) 1
    (isAdditivePoly_exampleR hcard α) (by rw [exampleCompanionPoly_def, hcard]) hcomp
  have hlim : limitConstant K (examplePoly α) =
      (splittingDegIter K (examplePoly α) 1 : ℝ) / plateauMax K (examplePoly α) 0 :=
    hmain.2.1.mpr (not_isNilpotent_exampleCompanionPoly_of_all hcard hα _)
  have hlim3 : limitConstant K (examplePoly α) = 3 := by
    rw [hlim, splittingDegIter_examplePoly_one hcard hα, plateauMax_examplePoly_zero hcard hα]
    norm_num
  refine ⟨hlim3, fun n hn ↦ ?_⟩
  have hfor := hmain.2.2 hlim n (by rw [plateauMax_examplePoly_zero hcard hα]; omega)
  rwa [splittingDegIter_examplePoly_one hcard hα, plateauMax_examplePoly_zero hcard hα,
    ringChar_eq_two_of_natCard_eq_four hcard, Nat.cast_one, div_one] at hfor

/-- Over any 4-element field $K$ and $\alpha^2 = \alpha + 1$,
`limitConstant K (examplePoly α) = 3`. -/
theorem limitConstant_examplePoly {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) :
    limitConstant K (examplePoly α) = 3 :=
  (companion_spec_examplePoly hcard hα).1

/-- Over any 4-element field $K$ and $\alpha^2 = \alpha + 1$,
`splittingDegIter K (examplePoly α) n = 3 * 2 ^ Nat.ceil (Real.logb 2 n)` for all $n \ge 2$. -/
theorem splittingDegIter_examplePoly_of_two_le {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {α : K} (hα : α ^ 2 = α + 1) :
    ∀ n : ℕ, 2 ≤ n →
      splittingDegIter K (examplePoly α) n = 3 * 2 ^ Nat.ceil (Real.logb 2 n) :=
  (companion_spec_examplePoly hcard hα).2

/-- Concrete specialization of the $\mathbb{F}_4$ example over `GaloisField 2 2`. -/
theorem example13_galoisField_two_two :
    ∃ α : GaloisField 2 2, α ^ 2 = α + 1 ∧
      IsAdditivePoly (GaloisField 2 2) (examplePoly α) ∧
      ¬ IsExceptionalAdditive (GaloisField 2 2) (examplePoly α) ∧
      splittingDegIter (GaloisField 2 2) (examplePoly α) 1 = 3 ∧
      splittingDegIter (GaloisField 2 2) (examplePoly α) 2 = 6 ∧
      plateauMax (GaloisField 2 2) (examplePoly α) 0 = 1 ∧
      exampleCompanionPoly α = X ^ 32 + C (α ^ 2) * X ^ 4 ∧
      (exampleCompanionPoly α).comp (examplePoly α) =
        frobeniusDiffPoly (GaloisField 2 2) 3 1 ∧
      ¬ IsNilpotent (additiveEvalAddEnd (GaloisField 2 2)
        (isAdditivePoly_exampleCompanionPoly (GaloisField.card 2 2 (by decide)) α) 3) ∧
      limitConstant (GaloisField 2 2) (examplePoly α) = 3 ∧
      (∀ n : ℕ, 2 ≤ n → splittingDegIter (GaloisField 2 2) (examplePoly α) n =
        3 * 2 ^ Nat.ceil (Real.logb 2 n)) := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨α, hα⟩ := exists_root_X_sq_eq_add_one_galoisField_two_two
  exact ⟨α, hα, isAdditivePoly_examplePoly hcard α,
    not_isExceptionalAdditive_examplePoly hα, splittingDegIter_examplePoly_one hcard hα,
    splittingDegIter_examplePoly_two hcard hα, plateauMax_examplePoly_zero hcard hα,
    exampleCompanionPoly_eq hcard α, exampleCompanionPoly_comp_examplePoly hcard hα,
    not_isNilpotent_exampleCompanionPoly hcard hα, limitConstant_examplePoly hcard hα,
    splittingDegIter_examplePoly_of_two_le hcard hα⟩

end F4Example

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

open Filter

/-- Joint intended-domain non-vacuity witness over `GaloisField 2 2`: with
$A(X) = X^8 + \alpha X$ ($\alpha^2 = \alpha + 1$) and $b = 1$, all hypotheses of the linear lower
bound, the main splitting-degree theorem, the average-degree theorem, and the periodic-point
asymptotic theorem are simultaneously satisfied, and all four theorems apply directly. -/
theorem joint_nonvacuity_galoisField_two_two :
    ∃ α : GaloisField 2 2,
      (1 ≤ (examplePoly α).natDegree ∧
        ¬ IsExceptionalIterPoly (GaloisField 2 2) (examplePoly α)) ∧
      (1 ≤ (examplePoly α + C 1).natDegree ∧
        ¬ IsExceptionalIterPoly (GaloisField 2 2) (examplePoly α + C 1)) ∧
      (IsAdditivePoly (GaloisField 2 2) (examplePoly α) ∧
        ¬ IsExceptionalAdditive (GaloisField 2 2) (examplePoly α)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c ≤ (splittingDegIter (GaloisField 2 2) (examplePoly α) n : ℝ) / n) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        c ≤ (splittingDegIter (GaloisField 2 2) (examplePoly α + C 1) n : ℝ) / n) ∧
      (0 < limitConstant (GaloisField 2 2) (examplePoly α) ∧
        {L : ℝ | MapClusterPt L atTop (splittingRatio (GaloisField 2 2) (examplePoly α))} =
          Set.Icc (limitConstant (GaloisField 2 2) (examplePoly α))
            ((ringChar (GaloisField 2 2) : ℝ) *
              limitConstant (GaloisField 2 2) (examplePoly α))) ∧
      (∃ α₀ β₀ : ℝ, 0 < α₀ ∧ 0 < β₀ ∧ ∀ n : ℕ, 1 ≤ n →
        avgIrredFactorDeg (GaloisField 2 2) (examplePoly α + C 1) n / n ∈ Set.Icc α₀ β₀) ∧
      (¬ ∃ L : ℝ, Tendsto (periodicPointRatio (GaloisField 2 2) (examplePoly α))
        atTop (nhds L)) := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨α, hα⟩ := exists_root_X_sq_eq_add_one_galoisField_two_two
  have hA := isAdditivePoly_examplePoly hcard α
  have hne := not_isExceptionalAdditive_examplePoly hα
  have hdegA := one_le_natDegree_of_not_exceptionalAdditive hA hne
  have hdegB : 1 ≤ (examplePoly α + C 1).natDegree := by rw [natDegree_add_C]; exact hdegA
  have hneIterA := not_isExceptionalIterPoly_of_not_exceptionalAdditive hA hne
  have hneIterB := not_isExceptionalIterPoly_of_affine hA hne 1
  obtain ⟨c₁, hc₁, hrmkA⟩ :=
    exists_irred_and_splittingDegIter_lower_of_not_exceptional hdegA hneIterA
  obtain ⟨c₂, hc₂, hrmkB⟩ :=
    exists_irred_and_splittingDegIter_lower_of_not_exceptional hdegB hneIterB
  have hthm1 := theorem_main hA hne
  have hthm2 := theorem_main2 hA hne 1
  have hthm3 := theorem_main3 (GaloisField 2 2) hA
  exact ⟨α, ⟨hdegA, hneIterA⟩, ⟨hdegB, hneIterB⟩, ⟨hA, hne⟩,
    ⟨c₁, hc₁, fun n hn ↦ (hrmkA n hn).2⟩, ⟨c₂, hc₂, fun n hn ↦ (hrmkB n hn).2⟩,
    ⟨hthm1.2.2.1.2.1, hthm1.2.2.1.2.2⟩, hthm2, mt hthm3.1.mp hne⟩

end NonVacuity

/-! ### 3. Compiling Proof-Step Counterexamples -/

section Counterexamples

/-- Base polynomial $A_0(X) = X^8 + X^4 + X^2 + X \in \mathbb{F}_2[X]$. -/
noncomputable def counterexampleOneBase : (ZMod 2)[X] := X ^ 8 + X ^ 4 + X ^ 2 + X

/-- Definitional unfolding of `counterexampleOneBase`. -/
theorem counterexampleOneBase_def : counterexampleOneBase = X ^ 8 + X ^ 4 + X ^ 2 + X := rfl

/-- Inseparable additive polynomial $A(X) = (X^8 + X^4 + X^2 + X)^{32} \in \mathbb{F}_2[X]$. -/
noncomputable def counterexampleOnePoly : (ZMod 2)[X] := counterexampleOneBase ^ 32

/-- Definitional unfolding of `counterexampleOnePoly`. -/
theorem counterexampleOnePoly_def : counterexampleOnePoly = counterexampleOneBase ^ 32 := rfl

/-- Auxiliary additive polynomial $R(X) = X^2 + X \in \mathbb{F}_2[X]$. -/
noncomputable def counterexampleOneR : (ZMod 2)[X] := X ^ 2 + X

/-- Definitional unfolding of `counterexampleOneR`. -/
theorem counterexampleOneR_def : counterexampleOneR = X ^ 2 + X := rfl

/-- Companion polynomial $A_*(X) = (X^2 + X)^2 \in \mathbb{F}_2[X]$. -/
noncomputable def counterexampleOneCompanion : (ZMod 2)[X] := counterexampleOneR ^ 2

/-- Definitional unfolding of `counterexampleOneCompanion`. -/
theorem counterexampleOneCompanion_def : counterexampleOneCompanion = counterexampleOneR ^ 2 := rfl

private lemma ringChar_zmod_two : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2

private lemma two_poly_zmod_two : (2 : (ZMod 2)[X]) = 0 := by
  rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma two_algClos_zmod_two : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) 2,
    show (2 : ZMod 2) = 0 by decide, map_zero]

private lemma X_pow_two_pow_sub_one_zmod_two (k : ℕ) :
    (X : (ZMod 2)[X]) ^ (2 ^ k) - 1 = (X + 1) ^ (2 ^ k) := by
  have h2 := two_poly_zmod_two
  rw [add_pow_two_pow_of_char_two h2 k X 1, one_pow]
  linear_combination -(1 : (ZMod 2)[X]) * h2

private lemma not_X_add_one_pow_dvd_X_pow_sub_one {m k : ℕ} (hm : 2 ^ k < m) :
    ¬ (X + 1 : (ZMod 2)[X]) ^ m ∣ X ^ (2 ^ k) - 1 := by
  intro hdvd
  have hne : (X : (ZMod 2)[X]) ^ (2 ^ k) - 1 ≠ 0 := by
    rw [X_pow_two_pow_sub_one_zmod_two k]
    exact pow_ne_zero _ (by rw [← C_1]; exact X_add_C_ne_zero 1)
  have hdeg := natDegree_le_of_dvd hdvd hne
  have h1 : ((X + 1 : (ZMod 2)[X]) ^ m).natDegree = m := by
    rw [natDegree_pow, ← C_1, natDegree_X_add_C, mul_one]
  have h2 : ((X : (ZMod 2)[X]) ^ (2 ^ k) - 1).natDegree ≤ 2 ^ k :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  omega

private lemma counterexampleOnePoly_eq_expanded :
    counterexampleOnePoly = X ^ 256 + X ^ 128 + X ^ 64 + X ^ 32 := by
  have h2 := two_poly_zmod_two
  rw [counterexampleOnePoly_def, counterexampleOneBase_def, show (32 : ℕ) = 2 ^ 5 by norm_num,
    add_pow_two_pow_of_char_two h2 5, add_pow_two_pow_of_char_two h2 5,
    add_pow_two_pow_of_char_two h2 5]
  ring

private lemma counterexampleOnePoly_eq_qLinearizedMap :
    counterexampleOnePoly =
      qLinearizedMap (ZMod 2) (Nat.card (ZMod 2)) (X ^ 5 * (X + 1) ^ 3) := by
  have h2 := two_poly_zmod_two
  have h3 : (X ^ 5 * (X + 1) ^ 3 : (ZMod 2)[X]) = X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 := by
    linear_combination (X ^ 7 + X ^ 6) * h2
  rw [counterexampleOnePoly_eq_expanded, Nat.card_zmod 2, h3, map_add, map_add, map_add,
    qLinearizedMap_X_pow, qLinearizedMap_X_pow, qLinearizedMap_X_pow, qLinearizedMap_X_pow]
  norm_num

private lemma counterexampleOneCompanion_eq_qLinearizedMap :
    counterexampleOneCompanion =
      qLinearizedMap (ZMod 2) (Nat.card (ZMod 2)) (X * (X + 1)) := by
  have hsq : ((X : (ZMod 2)[X]) ^ 2 + X) ^ 2 = X ^ 4 + X ^ 2 := by
    linear_combination X ^ 3 * two_poly_zmod_two
  rw [counterexampleOneCompanion_def, counterexampleOneR_def, hsq, Nat.card_zmod 2,
    show (X : (ZMod 2)[X]) * (X + 1) = X ^ 2 + X by ring, map_add,
    qLinearizedMap_X_pow, qLinearizedMap_X]
  norm_num

/-- `counterexampleOnePoly` is additive over $\mathbb{F}_2$. -/
theorem isAdditivePoly_counterexampleOnePoly :
    IsAdditivePoly (ZMod 2) counterexampleOnePoly := by
  rw [counterexampleOnePoly_eq_qLinearizedMap]
  exact IsAdditivePoly.of_isQLinearized_natCard (isQLinearized_qLinearizedMap _ _)

/-- `counterexampleOnePoly` is not exceptional additive over $\mathbb{F}_2$. -/
theorem not_isExceptionalAdditive_counterexampleOnePoly :
    ¬ IsExceptionalAdditive (ZMod 2) counterexampleOnePoly :=
  not_isExceptionalAdditive_of_two_coeffs (i := 32) (j := 256) (by norm_num)
    (by rw [counterexampleOnePoly_eq_expanded]; simp)
    (by rw [counterexampleOnePoly_eq_expanded]; simp)

/-- `counterexampleOneR` is additive over $\mathbb{F}_2$. -/
theorem isAdditivePoly_counterexampleOneR : IsAdditivePoly (ZMod 2) counterexampleOneR := by
  have h := (IsAdditivePoly.X_pow (ZMod 2) 1).add (IsAdditivePoly.X (ZMod 2))
  rwa [ringChar_zmod_two, pow_one] at h

private lemma counterexampleOne_splittingDegIter_dvd_iff {n j : ℕ} (hj : 1 ≤ j) :
    splittingDegIter (ZMod 2) counterexampleOnePoly n ∣ j ↔
      (X + 1 : (ZMod 2)[X]) ^ (3 * n) ∣ X ^ j - 1 := by
  have hA := isAdditivePoly_counterexampleOnePoly
  have hAdeg := one_le_natDegree_of_not_exceptionalAdditive hA
    not_isExceptionalAdditive_counterexampleOnePoly
  have hAn0 : counterexampleOnePoly.polyIterate n ≠ 0 := fun h0 ↦ by
    have hd := natDegree_polyIterate counterexampleOnePoly n
    rw [h0, natDegree_zero] at hd; exact (Nat.one_le_pow n _ hAdeg).not_gt (by omega)
  have htfae :
      ((counterexampleOnePoly.polyIterate n).map
          (algebraMap (ZMod 2) (extField (ZMod 2) j))).Splits ↔
        ∃ r : ℕ, counterexampleOnePoly.polyIterate n ∣ frobeniusDiffPoly (ZMod 2) j r :=
    (splits_extField_tfae_frobeniusDiffPoly (hA.polyIterate n) hAn0 hj).out 1 2
  rw [splittingDegIter_def, splittingDeg_dvd_iff hj, htfae]
  have hit : counterexampleOnePoly.polyIterate n =
      qLinearizedMap (ZMod 2) (Nat.card (ZMod 2)) (X ^ (5 * n) * (X + 1) ^ (3 * n)) := by
    rw [counterexampleOnePoly_eq_qLinearizedMap, polyIterate_qLinearizedMap, mul_pow,
      ← pow_mul, ← pow_mul]
  have hsub (r : ℕ) : (X : (ZMod 2)[X]) ^ (j + r) - X ^ r = X ^ r * (X ^ j - 1) := by
    rw [pow_add]; ring
  constructor
  · rintro ⟨r, hr⟩
    rw [hit, frobeniusDiffPoly_eq_qLinearizedMap, qLinearizedMap_dvd_iff, hsub] at hr
    have hcop0 : IsCoprime (X + 1 : (ZMod 2)[X]) X := ⟨1, -1, by ring⟩
    exact (IsCoprime.pow hcop0).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hr)
  · intro hdvd
    refine ⟨5 * n, ?_⟩
    rw [hit, frobeniusDiffPoly_eq_qLinearizedMap, qLinearizedMap_dvd_iff, hsub]
    exact mul_dvd_mul_left _ hdvd

private lemma counterexampleOne_splittingDegIter_eq_pow_two {n k : ℕ} (hk : 1 ≤ k)
    (hle : 3 * n ≤ 2 ^ k) (hgt : 2 ^ (k - 1) < 3 * n) :
    splittingDegIter (ZMod 2) counterexampleOnePoly n = 2 ^ k := by
  have hdvd : splittingDegIter (ZMod 2) counterexampleOnePoly n ∣ 2 ^ k := by
    rw [counterexampleOne_splittingDegIter_dvd_iff (Nat.one_le_pow k 2 (by decide)),
      X_pow_two_pow_sub_one_zmod_two k]
    exact pow_dvd_pow _ hle
  obtain ⟨m, hm, hm_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  rcases lt_or_ge m k with hlt | hge
  · exfalso
    have hdvd' : splittingDegIter (ZMod 2) counterexampleOnePoly n ∣ 2 ^ (k - 1) := by
      rw [hm_eq]; exact pow_dvd_pow 2 (by omega)
    rw [counterexampleOne_splittingDegIter_dvd_iff (Nat.one_le_pow _ 2 (by decide))] at hdvd'
    exact not_X_add_one_pow_dvd_X_pow_sub_one hgt hdvd'
  · rw [hm_eq, show m = k by omega]

/-- `splittingDegIter (ZMod 2) counterexampleOnePoly 1 = 4`. -/
theorem splittingDegIter_counterexampleOnePoly_one :
    splittingDegIter (ZMod 2) counterexampleOnePoly 1 = 4 :=
  counterexampleOne_splittingDegIter_eq_pow_two (k := 2) (by norm_num) (by norm_num) (by norm_num)

/-- `splittingDegIter (ZMod 2) counterexampleOnePoly 2 = 8`. -/
theorem splittingDegIter_counterexampleOnePoly_two :
    splittingDegIter (ZMod 2) counterexampleOnePoly 2 = 8 :=
  counterexampleOne_splittingDegIter_eq_pow_two (k := 3) (by norm_num) (by norm_num) (by norm_num)

/-- `plateauMax (ZMod 2) counterexampleOnePoly 0 = 1`. -/
theorem plateauMax_counterexampleOnePoly_zero :
    plateauMax (ZMod 2) counterexampleOnePoly 0 = 1 :=
  plateauMax_eq_of_mem_of_le Nat.zero_lt_one (by simp) fun j hj ↦ by
    have hdvd := splittingDegIter_dvd_of_le isAdditivePoly_counterexampleOnePoly.eval_zero
      (by norm_num : 1 ≤ 2) (by omega : 2 ≤ j)
    rw [splittingDegIter_counterexampleOnePoly_two] at hdvd
    intro heq
    rw [heq, splittingDegIter_counterexampleOnePoly_one, pow_zero, mul_one] at hdvd
    exact absurd hdvd (by decide)

/-- `counterexampleOnePoly` and `counterexampleOneCompanion` satisfy
$A_* \circ A^{(s_0)} = \mathcal{S}_{4, 6}$ with $A_* = R^{|\mathbb{F}_2|}$. -/
theorem counterexampleOneCompanion_comp :
    counterexampleOneCompanion = counterexampleOneR ^ Nat.card (ZMod 2) ∧
      counterexampleOneCompanion.comp
          (counterexampleOnePoly.polyIterate (plateauMax (ZMod 2) counterexampleOnePoly 0)) =
        frobeniusDiffPoly (ZMod 2) (splittingDegIter (ZMod 2) counterexampleOnePoly 1) 6 := by
  refine ⟨by rw [counterexampleOneCompanion_def, Nat.card_zmod 2], ?_⟩
  rw [plateauMax_counterexampleOnePoly_zero, polyIterate_one,
    splittingDegIter_counterexampleOnePoly_one, counterexampleOneCompanion_eq_qLinearizedMap,
    counterexampleOnePoly_eq_qLinearizedMap, qLinearizedMap_comp,
    frobeniusDiffPoly_eq_qLinearizedMap]
  congr 1
  rw [show (X : (ZMod 2)[X]) * (X + 1) * (X ^ 5 * (X + 1) ^ 3) =
    X ^ 6 * (X + 1) ^ (2 ^ 2) by ring, ← X_pow_two_pow_sub_one_zmod_two 2]
  ring

/-- The companion polynomial `counterexampleOneCompanion` fails the fixed-$i$ "only if" step at
$i = 2$: `plateauMax (ZMod 2) A 2 = 5 > 4 = plateauMax (ZMod 2) A 0 * 2 ^ 2`, yet
$A_*^{(4)}$ is not of the form $E \circ A$ (in fact $A \nmid A_*^{(4)}$). -/
theorem counterexample_fixed_plateau_only_if :
    plateauMax (ZMod 2) counterexampleOnePoly 2 = 5 ∧
      plateauMax (ZMod 2) counterexampleOnePoly 0 * 2 ^ 2 <
        plateauMax (ZMod 2) counterexampleOnePoly 2 ∧
      ¬ counterexampleOnePoly ∣ counterexampleOneCompanion.polyIterate (2 ^ 2) ∧
      ¬ ∃ E : (ZMod 2)[X], IsAdditivePoly (ZMod 2) E ∧
        counterexampleOneCompanion.polyIterate (2 ^ 2) = E.comp counterexampleOnePoly := by
  have hA := isAdditivePoly_counterexampleOnePoly
  have hA0 := ne_zero_of_not_exceptionalAdditive not_isExceptionalAdditive_counterexampleOnePoly
  have hs5 : splittingDegIter (ZMod 2) counterexampleOnePoly 5 = 16 :=
    counterexampleOne_splittingDegIter_eq_pow_two (k := 4) (by norm_num) (by norm_num) (by norm_num)
  have hp2 : plateauMax (ZMod 2) counterexampleOnePoly 2 = 5 :=
    plateauMax_eq_of_mem_of_le (by norm_num)
      (by rw [hs5, splittingDegIter_counterexampleOnePoly_one, ringChar_zmod_two]; norm_num)
      fun j hj ↦ by
        have hdvd := splittingDegIter_dvd_of_le hA.eval_zero
          (by norm_num : 1 ≤ 6) (by omega : 6 ≤ j)
        intro heq
        rw [heq, splittingDegIter_counterexampleOnePoly_one, ringChar_zmod_two,
          show 4 * 2 ^ 2 = 16 by norm_num,
          counterexampleOne_splittingDegIter_dvd_iff (by norm_num : 1 ≤ 16)] at hdvd
        exact not_X_add_one_pow_dvd_X_pow_sub_one (by norm_num : 2 ^ 4 < 3 * 6)
          (by simpa using hdvd)
  have hndvd : ¬ counterexampleOnePoly ∣ counterexampleOneCompanion.polyIterate (2 ^ 2) := by
    intro hdvd
    rw [counterexampleOnePoly_eq_qLinearizedMap, counterexampleOneCompanion_eq_qLinearizedMap,
      polyIterate_qLinearizedMap, qLinearizedMap_dvd_iff, mul_pow] at hdvd
    have hX5 : (X : (ZMod 2)[X]) ^ 5 ∣ X ^ 2 ^ 2 * (X + 1) ^ 2 ^ 2 :=
      (dvd_mul_right _ _).trans hdvd
    rw [show (2 ^ 2 : ℕ) = 4 by norm_num, show (5 : ℕ) = 4 + 1 by norm_num, pow_succ] at hX5
    have hX1 : (X : (ZMod 2)[X]) ∣ (X + 1) ^ 4 :=
      (mul_dvd_mul_iff_left (pow_ne_zero 4 X_ne_zero)).mp hX5
    have hev := eval_eq_zero_of_dvd_of_eval_eq_zero hX1 (by simp : (X : (ZMod 2)[X]).eval 0 = 0)
    simp at hev
  have hAstar : IsAdditivePoly (ZMod 2) (counterexampleOneCompanion.polyIterate (2 ^ 2)) :=
    (counterexampleOneCompanion_comp.1 ▸
      isAdditivePoly_counterexampleOneR.pow_natCard).polyIterate _
  refine ⟨hp2, by rw [hp2, plateauMax_counterexampleOnePoly_zero]; norm_num, hndvd, ?_⟩
  rintro ⟨E, hE, hEeq⟩
  exact hndvd ((additive_dvd_iff_exists_comp hA hA0 hAstar).mpr ⟨E, hE, hEeq⟩)

/-- Additive polynomial $A(X) = X^2 + X \in \mathbb{F}_2[X]$. -/
noncomputable def counterexampleTwoA : (ZMod 2)[X] := X ^ 2 + X

/-- Definitional unfolding of `counterexampleTwoA`. -/
theorem counterexampleTwoA_def : counterexampleTwoA = X ^ 2 + X := rfl

/-- Affine polynomial $B(X) = X^2 + X + 1 \in \mathbb{F}_2[X]$. -/
noncomputable def counterexampleTwoB : (ZMod 2)[X] := counterexampleTwoA + C 1

/-- Definitional unfolding of `counterexampleTwoB`. -/
theorem counterexampleTwoB_def : counterexampleTwoB = counterexampleTwoA + C 1 := rfl

/-- `counterexampleTwoA` is additive over $\mathbb{F}_2$. -/
theorem isAdditivePoly_counterexampleTwoA : IsAdditivePoly (ZMod 2) counterexampleTwoA := by
  have h := (IsAdditivePoly.X_pow (ZMod 2) 1).add (IsAdditivePoly.X (ZMod 2))
  rwa [ringChar_zmod_two, pow_one] at h

/-- `counterexampleTwoA` is not exceptional additive over $\mathbb{F}_2$. -/
theorem not_isExceptionalAdditive_counterexampleTwoA :
    ¬ IsExceptionalAdditive (ZMod 2) counterexampleTwoA :=
  not_isExceptionalAdditive_of_two_coeffs (i := 1) (j := 2) (by norm_num)
    (by simp [counterexampleTwoA_def])
    (by rw [counterexampleTwoA_def, coeff_add, coeff_X_pow, coeff_X]; simp)

/-- `splittingDegIter (ZMod 2) counterexampleTwoA 1 = 1`. -/
theorem splittingDegIter_counterexampleTwoA_one :
    splittingDegIter (ZMod 2) counterexampleTwoA 1 = 1 := by
  have h2 := two_poly_zmod_two
  have hA := isAdditivePoly_counterexampleTwoA
  have hA0 := ne_zero_of_not_exceptionalAdditive not_isExceptionalAdditive_counterexampleTwoA
  have hfrob : counterexampleTwoA = frobeniusDiffPoly (ZMod 2) 1 0 := by
    rw [counterexampleTwoA_def, frobeniusDiffPoly_def, Nat.card_zmod 2, add_zero, pow_one,
      pow_zero, pow_one]
    linear_combination X * h2
  have hhex : ∃ r : ℕ, counterexampleTwoA ∣ frobeniusDiffPoly (ZMod 2) 1 r := ⟨0, by rw [hfrob]⟩
  have hsp : (counterexampleTwoA.map (algebraMap (ZMod 2) (extField (ZMod 2) 1))).Splits :=
    ((splits_extField_tfae_frobeniusDiffPoly hA hA0 le_rfl).out 2 1).mp hhex
  exact Nat.dvd_one.mp
    (by rw [splittingDegIter_def, polyIterate_one, splittingDeg_dvd_iff le_rfl]; exact hsp)

/-- `splittingDegIter (ZMod 2) counterexampleTwoB 1 = 2`. -/
theorem splittingDegIter_counterexampleTwoB_one :
    splittingDegIter (ZMod 2) counterexampleTwoB 1 = 2 := by
  have hsp2 : (counterexampleTwoB.map (algebraMap (ZMod 2) (extField (ZMod 2) 2))).Splits := by
    have hhex : ∃ r : ℕ, frobeniusDiffPoly (ZMod 2) 2 0 ∣ frobeniusDiffPoly (ZMod 2) 2 r :=
      ⟨0, dvd_refl _⟩
    have hspF : ((frobeniusDiffPoly (ZMod 2) 2 0).map
        (algebraMap (ZMod 2) (extField (ZMod 2) 2))).Splits :=
      ((splits_extField_tfae_frobeniusDiffPoly (isAdditivePoly_frobeniusDiffPoly 2 0)
        (frobeniusDiffPoly_ne_zero (by norm_num : 1 ≤ 2) 0)
        (by norm_num : 1 ≤ 2)).out 2 1).mp hhex
    have hdvd : counterexampleTwoB ∣ frobeniusDiffPoly (ZMod 2) 2 0 := by
      refine ⟨X ^ 2 - X, ?_⟩
      rw [counterexampleTwoB_def, counterexampleTwoA_def, frobeniusDiffPoly_def, Nat.card_zmod 2,
        add_zero, pow_zero, pow_one, C_1]
      norm_num only; ring
    exact hspF.of_dvd (map_ne_zero (frobeniusDiffPoly_ne_zero (by norm_num : 1 ≤ 2) 0))
      (Polynomial.map_dvd _ hdvd)
  have hdvd2 : splittingDegIter (ZMod 2) counterexampleTwoB 1 ∣ 2 := by
    rw [splittingDegIter_def, polyIterate_one, splittingDeg_dvd_iff (by norm_num : 1 ≤ 2)]
    exact hsp2
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
  · exfalso
    have hsp1 : (counterexampleTwoB.map (algebraMap (ZMod 2) (extField (ZMod 2) 1))).Splits :=
      (splittingDeg_dvd_iff le_rfl).mp
        (by rw [← polyIterate_one counterexampleTwoB, ← splittingDegIter_def, h1])
    have hdeg1 :
        (counterexampleTwoB.map (algebraMap (ZMod 2) (extField (ZMod 2) 1))).degree ≠ 0 := by
      refine (natDegree_pos_iff_degree_pos.mp ?_).ne'
      rw [natDegree_map_eq_of_injective (algebraMap (ZMod 2) (extField (ZMod 2) 1)).injective,
        counterexampleTwoB_def, counterexampleTwoA_def, natDegree_add_C,
        natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
      norm_num
    obtain ⟨y, hy⟩ := hsp1.exists_eval_eq_zero hdeg1
    let L := AlgebraicClosure (ZMod 2)
    have h2L := two_algClos_zmod_two
    have hy2 : (y : L) ^ 2 = (y : L) := by simpa [Nat.card_zmod 2] using mem_extField.mp y.2
    have hev : aeval (y : L) counterexampleTwoB = 0 := by
      change aeval (algebraMap (extField (ZMod 2) 1) L y) counterexampleTwoB = 0
      rw [aeval_algebraMap_apply, aeval_def, eval₂_eq_eval_map, hy, map_zero]
    rw [counterexampleTwoB_def, counterexampleTwoA_def, map_add, map_add, map_pow, aeval_X,
      aeval_C, map_one, hy2] at hev
    exact one_ne_zero (by linear_combination hev - (y : L) * h2L : (1 : L) = 0)
  · exact h2

/-- Counterexample showing $\mathcal{U}_0 = \mathcal{Z}_n \cap \mathbb{F}_{2^M}$ can be empty:
for $A(X) = X^2 + X$ and $B(X) = X^2 + X + 1$ over $\mathbb{F}_2$, we have
$M = s_B(1) = 2$ and $s_A(1) = 1$, yet $(B^{(n)})^{-1}(0) \cap \mathbb{F}_{2^2} = \emptyset$
for all $n \ge 2$ (and $(B^{(n)})^{-1}(0) \cap \mathbb{F}_2 = \emptyset$ for all $n \ge 1$). -/
theorem counterexample_initial_affine_space_empty :
    IsAdditivePoly (ZMod 2) counterexampleTwoA ∧
      ¬ IsExceptionalAdditive (ZMod 2) counterexampleTwoA ∧
      splittingDegIter (ZMod 2) counterexampleTwoA 1 = 1 ∧
      splittingDegIter (ZMod 2) counterexampleTwoB 1 = 2 ∧
      (∀ n : ℕ, 2 ≤ n →
        (counterexampleTwoB.polyIterate n).rootSet (AlgebraicClosure (ZMod 2)) ∩
          (extField (ZMod 2) (splittingDegIter (ZMod 2) counterexampleTwoB 1) :
            Set (AlgebraicClosure (ZMod 2))) = ∅) ∧
      (∀ n : ℕ, 1 ≤ n →
        (counterexampleTwoB.polyIterate n).rootSet (AlgebraicClosure (ZMod 2)) ∩
          (extField (ZMod 2) (splittingDegIter (ZMod 2) counterexampleTwoA 1) :
            Set (AlgebraicClosure (ZMod 2))) = ∅) := by
  let L := AlgebraicClosure (ZMod 2)
  have h2L := two_algClos_zmod_two
  have hstep1 : ∀ z : L, aeval z counterexampleTwoB = z ^ 2 + z + 1 := fun z ↦ by
    rw [counterexampleTwoB_def, counterexampleTwoA_def, map_add, map_add, map_pow, aeval_X,
      aeval_C, map_one]
  have h1_fix : aeval (1 : L) counterexampleTwoB = 1 := by
    rw [hstep1, one_pow]; linear_combination h2L
  have h_pow_one : ∀ m : ℕ, aeval (1 : L) (counterexampleTwoB.polyIterate m) = 1 := by
    intro m; induction m with
    | zero => simp [polyIterate_zero]
    | succ m ih => rw [polyIterate_succ, aeval_comp, ih, h1_fix]
  refine ⟨isAdditivePoly_counterexampleTwoA, not_isExceptionalAdditive_counterexampleTwoA,
    splittingDegIter_counterexampleTwoA_one, splittingDegIter_counterexampleTwoB_one, ?_, ?_⟩
  · intro n hn
    rw [splittingDegIter_counterexampleTwoB_one, Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hy_rt, hy_ext⟩
    have hy4 : y ^ 4 = y := by simpa [Nat.card_zmod 2] using mem_extField.mp hy_ext
    have hy2_eval : aeval y (counterexampleTwoB.polyIterate 2) = 1 := by
      rw [polyIterate_two, aeval_comp, hstep1, hstep1]
      linear_combination hy4 + (y ^ 3 + 2 * y ^ 2 + 2 * y + 1) * h2L
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hev : aeval y (counterexampleTwoB.polyIterate (k + 2)) = 1 := by
      rw [polyIterate_add, aeval_comp, hy2_eval, h_pow_one]
    exact one_ne_zero (hev.symm.trans (mem_rootSet.mp hy_rt).2)
  · intro n hn
    rw [splittingDegIter_counterexampleTwoA_one, Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hy_rt, hy_ext⟩
    have hy2 : y ^ 2 = y := by simpa [Nat.card_zmod 2] using mem_extField.mp hy_ext
    have hy1_eval : aeval y counterexampleTwoB = 1 := by
      rw [hstep1, hy2]; linear_combination y * h2L
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hev : aeval y (counterexampleTwoB.polyIterate (k + 1)) = 1 := by
      rw [polyIterate_add, aeval_comp, polyIterate_one, hy1_eval, h_pow_one]
    exact one_ne_zero (hev.symm.trans (mem_rootSet.mp hy_rt).2)

end Counterexamples

end Papers.arxiv_2502_19141
