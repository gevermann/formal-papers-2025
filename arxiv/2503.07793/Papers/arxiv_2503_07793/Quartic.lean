module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2503_07793.Defs

import Mathlib.Algebra.Group.Irreducible.Lemmas
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07793.QuarticCaseOne
import Papers.arxiv_2503_07793.QuarticCaseTwo

/-!
# Section 3.3: Reducible Quartic Polynomials in $\mathcal{P}$

This module formalizes Section 3.3 of Cung and Duong Hong (`arXiv:2503.07793v1`), proving under
standard Lean axioms that every quartic integer polynomial $P(x) \in \mathbb{Z}[x]$ that is
reducible over $\mathbb{Q}$ belongs to $\mathcal{P}$ and satisfies $P^+(|P(n)|) < n$ for
infinitely many $n \ge 1$.

Via Gauss's lemma on `P.primPart`, reducibility over $\mathbb{Q}$ yields a nontrivial
factorization $P = A B$ in $\mathbb{Z}[x]$. Up to sign normalization and a simultaneous shift
$x \mapsto x + y$ preserving `HasPositiveCoeffs`, two degree cases arise and are handled in
`Papers.arxiv_2503_07793.QuarticCaseOne` (`deg A = 3`, `deg B = 1`) and
`Papers.arxiv_2503_07793.QuarticCaseTwo` (`deg A = 2`, `deg B = 2`).

## Main declarations

- `Papers.arxiv_2503_07793.reducible_quartic_int_inFactorialSet`: any `P = A * B` of degree
  `4` with `1 ≤ A.natDegree` and `1 ≤ B.natDegree` belongs to `InFactorialSet`.
- `Papers.arxiv_2503_07793.reducible_quartic_inFactorialSet`: Theorem 3.6, every quartic
  `P : ℤ[X]` reducible over `ℚ` belongs to `InFactorialSet`.
- `Papers.arxiv_2503_07793.reducible_quartic_maxPrimeFac_lt`: infinitely many `n ≥ 1` satisfy
  `P.eval (n : ℤ) ≠ 0 ∧ Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n`.

## Source correspondence

- `main.tex`, Section 3.3 (lines 219–284):
  `reducible_quartic_inFactorialSet`, `reducible_quartic_maxPrimeFac_lt`.

## Formalization notes

- See `README.md#formalization-notes` (Section 4) and `QuarticCaseOne.lean` /
  `QuarticCaseTwo.lean` for the Case 1 modulus fix and the repaired Case 2 identities.
-/

open scoped BigOperators Polynomial
open Polynomial Finset

namespace Papers.arxiv_2503_07793

/-! ### 1. Simultaneous Positive-Coefficient Shift Preservation -/

private lemma sum_coeff_quartic {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot _ => simp [Finset.sum_insert hnot]

private lemma coeff_X_add_nat_pow_nonneg (y j i : ℕ) :
    0 ≤ ((X + C (y : ℤ)) ^ j).coeff i := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, mul_add, coeff_add]
    have hX : 0 ≤ ((X + C (y : ℤ)) ^ j * X).coeff i := by
      rcases i with _ | i
      · simp
      · rw [coeff_mul_X]; exact ih i
    have hC : 0 ≤ ((X + C (y : ℤ)) ^ j * C (y : ℤ)).coeff i := by
      rw [coeff_mul_C]
      exact mul_nonneg (ih i) (Nat.cast_nonneg y)
    exact add_nonneg hX hC

private lemma HasPositiveCoeffs.comp_X_add_nat {P : ℤ[X]} (hP : HasPositiveCoeffs P)
    (y : ℕ) : HasPositiveCoeffs (P.comp (X + C (y : ℤ))) := by
  have hdeg : (P.comp (X + C (y : ℤ))).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hpos : ∀ i ≤ P.natDegree, 0 < (P.comp (X + C (y : ℤ))).coeff i := by
    intro i hi
    have hsum : P.comp (X + C (y : ℤ)) =
        ∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j) * (X + C (y : ℤ)) ^ j := by
      conv_lhs => rw [as_sum_range P]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    rw [hsum]
    have hcoeff_sum : (∑ j ∈ Finset.range (P.natDegree + 1),
        C (P.coeff j) * (X + C (y : ℤ)) ^ j).coeff i =
        ∑ j ∈ Finset.range (P.natDegree + 1),
          P.coeff j * ((X + C (y : ℤ)) ^ j).coeff i := by
      rw [sum_coeff_quartic]
      refine Finset.sum_congr rfl fun j _ ↦ coeff_C_mul _
    rw [hcoeff_sum]
    have hnonneg : ∀ j ∈ Finset.range (P.natDegree + 1),
        0 ≤ P.coeff j * ((X + C (y : ℤ)) ^ j).coeff i := by
      intro j hj
      have hj_le : j ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact mul_nonneg (hP.2 j hj_le).le (coeff_X_add_nat_pow_nonneg y j i)
    have hsingle := Finset.single_le_sum hnonneg (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    have hmonic : ((X + C (y : ℤ)) ^ i).Monic := (monic_X_add_C (y : ℤ)).pow i
    have hdeg_i : ((X + C (y : ℤ)) ^ i).natDegree = i := by
      rw [natDegree_pow, natDegree_X_add_C, mul_one]
    have htop : ((X + C (y : ℤ)) ^ i).coeff i = 1 := by
      have hlc := hmonic.leadingCoeff
      rwa [leadingCoeff, hdeg_i] at hlc
    rw [htop, mul_one] at hsingle
    exact lt_of_lt_of_le (hP.2 i hi) hsingle
  have hne : P.comp (X + C (y : ℤ)) ≠ 0 := by
    intro h0
    have h := hpos P.natDegree le_rfl
    rw [h0, coeff_zero] at h
    exact lt_irrefl 0 h
  exact ⟨hne, fun i hi ↦ hpos i (hdeg ▸ hi)⟩

/-! ### 2. Sign/Shift Reduction, Gauss's Lemma Bridge, and Main Quartic Theorems -/

private lemma reducible_quartic_int_witnesses {P A B : ℤ[X]} (hP : P = A * B)
    (hA : 1 ≤ A.natDegree) (hB : 1 ≤ B.natDegree) (hdeg : P.natDegree = 4) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      P.eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hA0 : A ≠ 0 := fun h0 ↦ hP0 (by simp [hP, h0])
  have hB0 : B ≠ 0 := fun h0 ↦ hP0 (by simp [hP, h0])
  have hdeg_sum : A.natDegree + B.natDegree = 4 := by
    rw [← natDegree_mul hA0 hB0, ← hP, hdeg]
  set sA : ℤ := if 0 < A.leadingCoeff then 1 else -1
  set sB : ℤ := if 0 < B.leadingCoeff then 1 else -1
  have hsA_unit : sA * sA = 1 := by simp only [sA]; split_ifs <;> norm_num
  have hsB_unit : sB * sB = 1 := by simp only [sB]; split_ifs <;> norm_num
  have hsA_ne : sA ≠ 0 := by simp only [sA]; split_ifs <;> norm_num
  have hsB_ne : sB ≠ 0 := by simp only [sB]; split_ifs <;> norm_num
  set A₁ : ℤ[X] := C sA * A
  set B₁ : ℤ[X] := C sB * B
  have hA₁_lead : 0 < A₁.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    have hne : A.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hA0
    simp only [sA]; split_ifs <;> omega
  have hB₁_lead : 0 < B₁.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    have hne : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
    simp only [sB]; split_ifs <;> omega
  have hA₁_deg : A₁.natDegree = A.natDegree := natDegree_C_mul hsA_ne
  have hB₁_deg : B₁.natDegree = B.natDegree := natDegree_C_mul hsB_ne
  obtain ⟨y₁, hy₁⟩ := exists_shift_hasPositiveCoeffs hA₁_lead
  have hB₁_shift_lead : 0 < (B₁.comp (X + C (y₁ : ℤ))).leadingCoeff := by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
      leadingCoeff_X_add_C, one_pow, mul_one]
    exact hB₁_lead
  obtain ⟨y₂, hy₂⟩ := exists_shift_hasPositiveCoeffs hB₁_shift_lead
  set y : ℕ := y₁ + y₂
  set A₂ : ℤ[X] := A₁.comp (X + C (y : ℤ))
  set B₂ : ℤ[X] := B₁.comp (X + C (y : ℤ))
  have hA₂_pos : HasPositiveCoeffs A₂ := by
    have hcomp : A₂ = (A₁.comp (X + C (y₁ : ℤ))).comp (X + C (y₂ : ℤ)) := by
      rw [comp_assoc]
      dsimp only [A₂, y]
      refine congrArg A₁.comp ?_
      rw [add_comp, X_comp, C_comp, Nat.cast_add, C_add]
      ring
    rw [hcomp]
    exact hy₁.comp_X_add_nat y₂
  have hB₂_pos : HasPositiveCoeffs B₂ := by
    have hcomp : B₂ = (B₁.comp (X + C (y₁ : ℤ))).comp (X + C (y₂ : ℤ)) := by
      rw [comp_assoc]
      dsimp only [B₂, y]
      refine congrArg B₁.comp ?_
      rw [add_comp, X_comp, C_comp, Nat.cast_add, C_add]
      ring
    rw [hcomp]
    exact hy₂
  have hA₂_deg : A₂.natDegree = A.natDegree := by
    rw [← hA₁_deg]; dsimp only [A₂]; rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hB₂_deg : B₂.natDegree = B.natDegree := by
    rw [← hB₁_deg]; dsimp only [B₂]; rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have h_core : ∀ N : ℕ, ∃ m ≥ N, 1 ≤ m ∧ (A₂ * B₂).eval (m : ℤ) ≠ 0 ∧
      (A₂ * B₂).eval (m : ℤ) ∣ (m.factorial : ℤ) ∧
      Nat.maxPrimeFac ((A₂ * B₂).eval (m : ℤ)).natAbs < m := by
    rcases (by omega :
        (A.natDegree = 3 ∧ B.natDegree = 1) ∨
        (A.natDegree = 1 ∧ B.natDegree = 3) ∨
        (A.natDegree = 2 ∧ B.natDegree = 2)) with ⟨hA3, hB1⟩ | ⟨hA1, hB3⟩ | ⟨hA2, hB2⟩
    · exact quartic_cubic_linear_posCoeffs_witnesses
        (hA₂_deg.trans hA3) (hB₂_deg.trans hB1) hA₂_pos hB₂_pos
    · intro N
      obtain ⟨m, hmN, hm1, hm_ne, hm_dvd, hm_lt⟩ :=
        quartic_cubic_linear_posCoeffs_witnesses
          (hB₂_deg.trans hB3) (hA₂_deg.trans hA1) hB₂_pos hA₂_pos N
      rw [mul_comm B₂ A₂] at hm_ne hm_dvd hm_lt
      exact ⟨m, hmN, hm1, hm_ne, hm_dvd, hm_lt⟩
    · exact quartic_quad_pair_posCoeffs_witnesses
        (hA₂_deg.trans hA2) (hB₂_deg.trans hB2) hA₂_pos hB₂_pos
  intro N
  obtain ⟨m, hmN, hm1, hm_ne, hm_dvd, hm_lt⟩ := h_core N
  have hP_eval_eq : P.eval ((m + y : ℕ) : ℤ) = (sA * sB) * (A₂ * B₂).eval (m : ℤ) := by
    have hAB_eq : P = C (sA * sB) * (A₁ * B₁) := by
      calc P = A * B := hP
        _ = (C (sA * sA) * A) * (C (sB * sB) * B) := by rw [hsA_unit, hsB_unit]; simp
        _ = C (sA * sB) * (A₁ * B₁) := by
          simp only [A₁, B₁, map_mul]; ring
    rw [hAB_eq, eval_mul, eval_C]
    simp only [A₂, B₂, eval_mul, eval_comp, eval_add, eval_X, eval_C, Nat.cast_add]
  have hsAB_abs : (sA * sB).natAbs = 1 := by simp only [sA, sB]; split_ifs <;> decide
  have hP_ne : P.eval ((m + y : ℕ) : ℤ) ≠ 0 := by
    rw [hP_eval_eq]
    exact mul_ne_zero (mul_ne_zero hsA_ne hsB_ne) hm_ne
  have hP_dvd : P.eval ((m + y : ℕ) : ℤ) ∣ ((m + y).factorial : ℤ) := by
    rw [hP_eval_eq]
    have hs_dvd : (sA * sB) * (A₂ * B₂).eval (m : ℤ) ∣ (A₂ * B₂).eval (m : ℤ) := by
      refine ⟨sA * sB, ?_⟩
      calc (A₂ * B₂).eval (m : ℤ) = (sA * sA) * (sB * sB) * (A₂ * B₂).eval (m : ℤ) := by
            rw [hsA_unit, hsB_unit]; simp
        _ = ((sA * sB) * (A₂ * B₂).eval (m : ℤ)) * (sA * sB) := by ring
    exact dvd_trans (dvd_trans hs_dvd hm_dvd)
      (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial (by omega)))
  have hP_max : Nat.maxPrimeFac (P.eval ((m + y : ℕ) : ℤ)).natAbs < m + y := by
    rw [hP_eval_eq, Int.natAbs_mul, hsAB_abs, one_mul]
    exact lt_of_lt_of_le hm_lt (Nat.le_add_right m y)
  exact ⟨m + y, by omega, by omega, hP_ne, hP_dvd, hP_max⟩

private lemma exists_int_mul_of_not_irreducible_map_rat {P : ℤ[X]} (hdeg : P.natDegree = 4)
    (hred : ¬ Irreducible (P.map (Int.castRingHom ℚ))) :
    ∃ A B : ℤ[X], P = A * B ∧ 1 ≤ A.natDegree ∧ 1 ≤ B.natDegree := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  set c : ℤ := P.content
  set P₀ : ℤ[X] := P.primPart
  have hc0 : c ≠ 0 := mt content_eq_zero_iff.mp hP0
  have hP_eq : P = C c * P₀ := P.eq_C_content_mul_primPart
  have hprim : P₀.IsPrimitive := P.isPrimitive_primPart
  have hP₀_deg : P₀.natDegree = 4 := by
    have h1 : (C c * P₀).natDegree = P₀.natDegree := natDegree_C_mul hc0
    rw [← hP_eq, hdeg] at h1
    exact h1.symm
  have hP₀_rat_nrirr : ¬ Irreducible (P₀.map (Int.castRingHom ℚ)) := by
    intro hirr
    have hc_unit : IsUnit (C (c : ℚ)) :=
      isUnit_C.mpr (Ne.isUnit (Int.cast_ne_zero.mpr hc0))
    have hmap : P.map (Int.castRingHom ℚ) = C (c : ℚ) * P₀.map (Int.castRingHom ℚ) := by
      rw [hP_eq, Polynomial.map_mul, map_C, Int.coe_castRingHom]
    exact hred (hmap ▸ (irreducible_isUnit_mul hc_unit).mpr hirr)
  have hP₀_nrirr : ¬ Irreducible P₀ := by
    rw [IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
    exact hP₀_rat_nrirr
  have hP₀_nunit : ¬ IsUnit P₀ := fun hu ↦ by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hP₀_nrirr
  push Not at hP₀_nrirr
  obtain ⟨A₀, B₀, hP₀_mul, hA₀_nunit, hB₀_nunit⟩ := hP₀_nrirr hP₀_nunit
  have hA₀_deg : 1 ≤ A₀.natDegree := by
    by_contra hlt
    have h0 : A₀.natDegree = 0 := by omega
    have hA₀_C : A₀ = C (A₀.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hCdvd : C (A₀.coeff 0) ∣ P₀ := ⟨B₀, by rw [← hA₀_C, hP₀_mul]⟩
    exact hA₀_nunit (hA₀_C ▸ isUnit_C.mpr (hprim (A₀.coeff 0) hCdvd))
  have hB₀_deg : 1 ≤ B₀.natDegree := by
    by_contra hlt
    have h0 : B₀.natDegree = 0 := by omega
    have hB₀_C : B₀ = C (B₀.coeff 0) := eq_C_of_natDegree_eq_zero h0
    have hCdvd : C (B₀.coeff 0) ∣ P₀ := ⟨A₀, by rw [← hB₀_C, mul_comm, hP₀_mul]⟩
    exact hB₀_nunit (hB₀_C ▸ isUnit_C.mpr (hprim (B₀.coeff 0) hCdvd))
  refine ⟨C c * A₀, B₀, ?_, ?_, hB₀_deg⟩
  · rw [hP_eq, hP₀_mul, mul_assoc]
  · rwa [natDegree_C_mul hc0]

public section

/-- If `P = A * B` in `ℤ[X]` has degree `4` with `1 ≤ A.natDegree` and `1 ≤ B.natDegree`, then
`P ∈ 𝒫`. -/
theorem reducible_quartic_int_inFactorialSet {P A B : ℤ[X]} (hP : P = A * B)
    (hA : 1 ≤ A.natDegree) (hB : 1 ≤ B.natDegree) (hdeg : P.natDegree = 4) :
    InFactorialSet P := by
  rw [inFactorialSet_iff_forall_exists]
  intro N
  obtain ⟨n, hnN, _, _, hdvd, _⟩ := reducible_quartic_int_witnesses hP hA hB hdeg N
  exact ⟨n, hnN, hdvd⟩

/-- **Theorem 3.6**: every quartic polynomial `P : ℤ[X]` that is reducible over `ℚ` belongs to
`𝒫`. -/
theorem reducible_quartic_inFactorialSet {P : ℤ[X]} (hdeg : P.natDegree = 4)
    (hred : ¬ Irreducible (P.map (Int.castRingHom ℚ))) : InFactorialSet P := by
  obtain ⟨A, B, hP, hA, hB⟩ := exists_int_mul_of_not_irreducible_map_rat hdeg hred
  exact reducible_quartic_int_inFactorialSet hP hA hB hdeg

/-- Every reducible quartic polynomial `P : ℤ[X]` satisfies
`Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n` for infinitely many positive integers `n ≥ 1`. -/
theorem reducible_quartic_maxPrimeFac_lt {P : ℤ[X]} (hdeg : P.natDegree = 4)
    (hred : ¬ Irreducible (P.map (Int.castRingHom ℚ))) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n} := by
  obtain ⟨A, B, hP, hA, hB⟩ := exists_int_mul_of_not_irreducible_map_rat hdeg hred
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, hn1, hne, _, hlt⟩ := reducible_quartic_int_witnesses hP hA hB hdeg (N + 1)
  exact ⟨n, ⟨hn1, hne, hlt⟩, by omega⟩

end

end Papers.arxiv_2503_07793
