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

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.Dynamics.Polynomial.IterateTaylorCongruence
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.FieldTheory.SplittingField.IsSplittingField

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.SepClosedSubfield

/-!
# Additive Polynomials, Extension Towers, and Splitting Degrees Over Finite Fields

Foundations for iterating additive and affine polynomials over a finite field $K$ of
characteristic $p = \mathrm{ringChar}(K)$ and cardinality $q = |K|$, under standard Lean axioms.

## Main declarations

* `IsAdditivePoly`, `isAdditivePoly_iff_bivariate`, `IsAffinePoly`, `IsExceptionalAdditive`,
  `IsExceptionalIterPoly`, `exists_separable_additive_pow_char_pow`,
  `exists_separable_affine_polyIterate`, `exists_separable_additive_polyIterate`.
* `extField`, `splittingDeg`, `splittingDegIter`, `splittingDeg_dvd_iff`,
  `splittingDegIter_dvd_of_le`, `splittingDegIter_dvd_of_le_general`.
* `additive_dvd_iff_exists_comp`, `comp_comm_of_qLinearized_primeField`,
  `iterate_comp_comm_of_qLinearized_primeField`, `qLinearizedMap_add`, `qLinearizedMap_mul`,
  `polyIterate_qLinearizedMap`, `qLinearizedMap_C`, `frobeniusDiffPoly`,
  `polyIterate_frobeniusDiffPoly_pow_char`, `splits_extField_tfae_frobeniusDiffPoly`.

## Source correspondence

* Section 1: `IsAdditivePoly`, `isAdditivePoly_iff_bivariate`, `IsAffinePoly`,
  `IsExceptionalAdditive`, `IsExceptionalIterPoly`, `splittingDeg`, `splittingDegIter`.
* Section 2 (`\label{lem:lin}`, `\label{lem:ass}`): `additive_dvd_iff_exists_comp`,
  `comp_comm_of_qLinearized_primeField`, `iterate_comp_comm_of_qLinearized_primeField`,
  `qLinearizedMap_add`, `qLinearizedMap_mul`, `polyIterate_qLinearizedMap`, `qLinearizedMap_C`.
* Section 3 (`\label{eq:crit}`, `\label{key}`): `frobeniusDiffPoly`,
  `polyIterate_frobeniusDiffPoly_pow_char`, `splits_extField_tfae_frobeniusDiffPoly`.
* Section 4.2–4.3: `exists_separable_additive_pow_char_pow`, `exists_separable_affine_polyIterate`,
  `exists_separable_additive_polyIterate`.
-/

@[expose] public section

namespace Papers.arxiv_2502_19141

open Polynomial

/-! ### 1. Additive, Affine, and Exceptional Polynomials -/

section AdditiveAndAffine

/-- $A \in K[X]$ is additive if all nonzero terms have degree $\mathrm{ringChar}(K)^i$. -/
def IsAdditivePoly (K : Type*) [Field K] (A : K[X]) : Prop := A.IsQLinearized (ringChar K)

/-- Definitional unfolding of `IsAdditivePoly`. -/
theorem isAdditivePoly_def (K : Type*) [Field K] (A : K[X]) :
    IsAdditivePoly K A = A.IsQLinearized (ringChar K) := rfl

/-- Characterization of `IsAdditivePoly` via `Polynomial.IsQLinearized`. -/
@[simp, grind =] theorem isAdditivePoly_iff {K : Type*} [Field K] {A : K[X]} :
    IsAdditivePoly K A ↔ A.IsQLinearized (ringChar K) := Iff.rfl

namespace IsAdditivePoly

/-- The zero polynomial is additive. -/
theorem zero (K : Type*) [Field K] : IsAdditivePoly K (0 : K[X]) := IsQLinearized.zero _
/-- The indeterminate `X` is additive. -/
theorem X (K : Type*) [Field K] : IsAdditivePoly K (Polynomial.X : K[X]) := IsQLinearized.X _
/-- Every pure power $X^{\mathrm{ringChar}(K)^i}$ is additive. -/
theorem X_pow (K : Type*) [Field K] (i : ℕ) :
    IsAdditivePoly K ((Polynomial.X : K[X]) ^ ringChar K ^ i) := IsQLinearized.X_pow _ i
/-- Every linearized monomial $C\,c \cdot X^{\mathrm{ringChar}(K)^i}$ is additive. -/
theorem C_mul_X_pow (K : Type*) [Field K] (c : K) (i : ℕ) :
    IsAdditivePoly K (C c * Polynomial.X ^ ringChar K ^ i) := IsQLinearized.C_mul_X_pow _ i c
/-- Sums of additive polynomials are additive. -/
theorem add {K : Type*} [Field K] {A B : K[X]} (hA : IsAdditivePoly K A)
    (hB : IsAdditivePoly K B) : IsAdditivePoly K (A + B) := IsQLinearized.add hA hB
/-- Negatives of additive polynomials are additive. -/
theorem neg {K : Type*} [Field K] {A : K[X]} (hA : IsAdditivePoly K A) :
    IsAdditivePoly K (-A) := IsQLinearized.neg hA
/-- Differences of additive polynomials are additive. -/
theorem sub {K : Type*} [Field K] {A B : K[X]} (hA : IsAdditivePoly K A)
    (hB : IsAdditivePoly K B) : IsAdditivePoly K (A - B) := IsQLinearized.sub hA hB
/-- Left multiplication by a constant preserves additivity. -/
theorem C_mul {K : Type*} [Field K] {A : K[X]} (hA : IsAdditivePoly K A) (c : K) :
    IsAdditivePoly K (C c * A) := IsQLinearized.C_mul hA c
/-- Scalar multiplication in any $K$-module preserves additivity. -/
theorem smul {M K : Type*} [Semiring M] [Field K] [Module M K] {A : K[X]}
    (hA : IsAdditivePoly K A) (c : M) : IsAdditivePoly K (c • A) := IsQLinearized.smul hA c

/-- Any nonzero additive polynomial over a field has degree $\mathrm{ringChar}(K)^d$. -/
theorem natDegree_eq_char_pow {K : Type*} [Field K] {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) : ∃ d : ℕ, A.natDegree = ringChar K ^ d :=
  hA A.natDegree (leadingCoeff_ne_zero.mpr hA0)

/-- Mapping an additive polynomial along a field homomorphism preserves additivity. -/
theorem map {K L : Type*} [Field K] [Field L] (φ : K →+* L) {A : K[X]}
    (hA : IsAdditivePoly K A) : IsAdditivePoly L (A.map φ) := by
  have hchar : ringChar L = ringChar K := ringChar.eq_iff.mpr
    ⟨fun x ↦ by rw [← map_natCast φ, ← map_zero φ, φ.injective.eq_iff, ringChar.spec K]⟩
  rw [isAdditivePoly_iff, hchar]; exact IsQLinearized.map φ hA

/-- Every $|K|$-linearized polynomial over a finite field $K$ is additive. -/
theorem of_isQLinearized_natCard {K : Type*} [Field K] [Finite K] {P : K[X]}
    (hP : P.IsQLinearized (Nat.card K)) : IsAdditivePoly K P := by
  let _ := Fintype.ofFinite K
  obtain ⟨r, _, hcard⟩ := FiniteField.card K (ringChar K)
  rw [← Nat.card_eq_fintype_card] at hcard
  intro m hm; obtain ⟨i, hi⟩ := hP m hm; exact ⟨(r : ℕ) * i, by rw [hi, hcard, pow_mul]⟩

section FiniteFieldProps

variable {K : Type*} [Field K] [Finite K]

private lemma add_pow_ringChar_algebra {L : Type*} [CommSemiring L] [Algebra K L] (x y : L) :
    (x + y) ^ ringChar K = x ^ ringChar K + y ^ ringChar K := by
  cases subsingleton_or_nontrivial L
  · exact Subsingleton.elim _ _
  · have _ : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
    have _ : CharP L (ringChar K) :=
      charP_of_injective_algebraMap (algebraMap K L).injective (ringChar K)
    exact add_pow_char x y (ringChar K)

private lemma add_pow_ringChar_pow_algebra {L : Type*} [CommSemiring L] [Algebra K L]
    (i : ℕ) (x y : L) : (x + y) ^ ringChar K ^ i = x ^ ringChar K ^ i + y ^ ringChar K ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_ringChar_algebra]

omit [Finite K] in
private lemma comp_eq_aeval (A P : K[X]) : A.comp P = aeval P A := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, map_add, hp, hq]
  | monomial n a => rw [monomial_comp, aeval_monomial, Polynomial.algebraMap_eq]

/-- Over a finite field $K$, the constant term of any additive polynomial vanishes. -/
theorem coeff_zero_eq_zero {A : K[X]} (hA : IsAdditivePoly K A) : A.coeff 0 = 0 :=
  IsQLinearized.coeff_zero (CharP.prime_ringChar K).one_lt hA

/-- Over a finite field $K$, every additive polynomial vanishes at $0$. -/
theorem eval_zero {A : K[X]} (hA : IsAdditivePoly K A) : A.eval 0 = 0 :=
  IsQLinearized.eval_zero (CharP.prime_ringChar K).one_lt hA

/-- Over a finite field $K$, `Polynomial.aeval` of an additive polynomial is additive. -/
theorem aeval_add {L : Type*} [CommSemiring L] [Algebra K L] {A : K[X]}
    (hA : IsAdditivePoly K A) (x y : L) : aeval (x + y) A = aeval x A + aeval y A := by
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap
    (CharP.prime_ringChar K).one_lt).mp hA; clear hA
  induction f using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, map_add, map_add, map_add, hp, hr]; ring
  | monomial i a =>
    rw [qLinearizedMap_monomial, ← C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, aeval_C, aeval_X, add_pow_ringChar_pow_algebra, mul_add]

/-- Over a finite field $K$, `eval` of an additive polynomial is additive. -/
theorem eval_add {A : K[X]} (hA : IsAdditivePoly K A) (x y : K) :
    A.eval (x + y) = A.eval x + A.eval y := by
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hA.aeval_add x y

/-- Evaluating an additive polynomial commutes with natural-number scalar multiplication. -/
theorem eval_nsmul {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) (x : K) :
    A.eval (n • x) = n • A.eval x := by
  induction n with
  | zero => simp [hA.eval_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, hA.eval_add, ih]

/-- Evaluating an additive polynomial over $K$ commutes with negation. -/
theorem eval_neg {A : K[X]} (hA : IsAdditivePoly K A) (x : K) :
    A.eval (-x) = -A.eval x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hA.eval_add, neg_add_cancel, hA.eval_zero]

/-- Evaluating an additive polynomial over $K$ preserves subtraction. -/
theorem eval_sub {A : K[X]} (hA : IsAdditivePoly K A) (x y : K) :
    A.eval (x - y) = A.eval x - A.eval y := by
  rw [sub_eq_add_neg, hA.eval_add, hA.eval_neg, ← sub_eq_add_neg]

/-- Evaluating an additive polynomial commutes with integer scalar multiplication. -/
theorem eval_zsmul {A : K[X]} (hA : IsAdditivePoly K A) (k : ℤ) (x : K) :
    A.eval (k • x) = k • A.eval x := by
  induction k using Int.induction_on with
  | zero => simp [hA.eval_zero]
  | succ k ih => rw [add_zsmul, one_zsmul, add_zsmul, one_zsmul, hA.eval_add, ih]
  | pred k ih => rw [sub_zsmul, one_zsmul, sub_zsmul, one_zsmul, hA.eval_add, hA.eval_neg, ih]

/-- Precomposing an additive polynomial distributes over finite sums. -/
theorem comp_sum {ι : Type*} {A : K[X]} (hA : IsAdditivePoly K A) (s : Finset ι) (f : ι → K[X]) :
    A.comp (∑ i ∈ s, f i) = ∑ i ∈ s, A.comp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [comp_zero, hA.eval_zero]
  | @insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, ← ih,
      comp_eq_aeval, hA.aeval_add, ← comp_eq_aeval, ← comp_eq_aeval]

/-- Raising an additive polynomial to the $\mathrm{ringChar}(K)$-th power preserves additivity. -/
theorem pow_char {A : K[X]} (hA : IsAdditivePoly K A) : IsAdditivePoly K (A ^ ringChar K) := by
  have _ : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap
    (CharP.prime_ringChar K).one_lt).mp hA; clear hA
  induction f using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, add_pow_char]; exact IsAdditivePoly.add hp hr
  | monomial i a =>
    rw [qLinearizedMap_monomial, ← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow, ← pow_mul, ← pow_succ]
    exact C_mul_X_pow K (a ^ ringChar K) (i + 1)

/-- Raising an additive polynomial to a $\mathrm{ringChar}(K)^h$-th power preserves additivity. -/
theorem pow_char_pow {A : K[X]} (hA : IsAdditivePoly K A) (h : ℕ) :
    IsAdditivePoly K (A ^ ringChar K ^ h) := by
  induction h with | zero => simpa using hA | succ h ih => rw [pow_succ, pow_mul]; exact ih.pow_char

/-- Raising an additive polynomial to the $|K|$-th power preserves additivity. -/
theorem pow_natCard {A : K[X]} (hA : IsAdditivePoly K A) : IsAdditivePoly K (A ^ Nat.card K) := by
  let _ := Fintype.ofFinite K
  obtain ⟨r, _, hcard⟩ := FiniteField.card K (ringChar K)
  rw [← Nat.card_eq_fintype_card] at hcard; exact hcard ▸ hA.pow_char_pow r

/-- Compositions of additive polynomials over a finite field are additive. -/
theorem comp {A B : K[X]} (hA : IsAdditivePoly K A) (hB : IsAdditivePoly K B) :
    IsAdditivePoly K (A.comp B) := by
  obtain ⟨f, rfl⟩ := (isQLinearized_iff_mem_range_qLinearizedMap
    (CharP.prime_ringChar K).one_lt).mp hA; clear hA
  induction f using Polynomial.induction_on' with
  | add p r hp hr => rw [map_add, add_comp]; exact IsAdditivePoly.add hp hr
  | monomial i a =>
    rw [qLinearizedMap_monomial, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    exact (hB.pow_char_pow i).C_mul a

/-- Every polynomial iterate $A^{(n)}$ of an additive polynomial $A$ is additive. -/
theorem polyIterate {A : K[X]} (hA : IsAdditivePoly K A) (n : ℕ) :
    IsAdditivePoly K (A.polyIterate n) := by
  induction n with
  | zero => simpa only [polyIterate_zero] using X K
  | succ n ih => rw [polyIterate_succ]; exact hA.comp ih

/-- Any nonzero additive polynomial over a finite field has positive natural degree. -/
theorem natDegree_pos {A : K[X]} (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) : 0 < A.natDegree := by
  obtain ⟨d, hd⟩ := hA.natDegree_eq_char_pow hA0
  exact hd ▸ pow_pos (CharP.prime_ringChar K).pos d

omit [Finite K] in
/-- The formal derivative of an additive polynomial is `C (A.coeff 1)`. -/
theorem derivative_eq_C {A : K[X]} (hA : IsAdditivePoly K A) : A.derivative = C (A.coeff 1) := by
  ext m; rw [coeff_derivative, coeff_C]
  rcases m with _ | m
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hc : A.coeff (m + 2) = 0
    · simp [hc]
    · obtain ⟨i, hi⟩ := hA (m + 2) hc
      rcases i with _ | i
      · rw [pow_zero] at hi; omega
      · have hcast : ((m + 2 : ℕ) : K) = 0 :=
          (ringChar.spec K _).mpr (by rw [hi, pow_succ']; exact dvd_mul_right _ _)
        have hcast' : ((m + 1 : ℕ) : K) + 1 = 0 := by push_cast at hcast ⊢; linear_combination hcast
        rw [mul_comm, hcast', zero_mul]

/-- An additive polynomial over a finite field is separable iff `A.coeff 1 ≠ 0`. -/
theorem separable_iff_coeff_one_ne_zero {A : K[X]} (hA : IsAdditivePoly K A) :
    A.Separable ↔ A.coeff 1 ≠ 0 := by
  rw [Polynomial.separable_def, hA.derivative_eq_C]
  refine ⟨fun h hc ↦ ?_, fun hc ↦ ⟨0, C (A.coeff 1)⁻¹, ?_⟩⟩
  · rw [hc, C_0, isCoprime_zero_right] at h
    have hz : A = 0 := by
      rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit h), hA.coeff_zero_eq_zero, C_0]
    exact not_isUnit_zero (hz ▸ h)
  · rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hc, C_1]

end FiniteFieldProps

end IsAdditivePoly

private lemma hasseDeriv_map_C {R : Type*} [Semiring R] (k : ℕ) (p : R[X]) :
    hasseDeriv k (p.map C) = (hasseDeriv k p).map C := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.map_add, map_add, hf, hg]
  | monomial i a => simp [hasseDeriv_monomial]

private lemma eval₂_C_comp_eq_map_comp {R : Type*} [CommSemiring R] (p : R[X]) (g : R[X][X]) :
    p.eval₂ (C.comp C) g = (p.map C).comp g := by
  induction p using Polynomial.induction_on' with
  | add f h hf hh => rw [eval₂_add, Polynomial.map_add, add_comp, hf, hh]
  | monomial i a => simp

/-- Over a finite field $K$, $A \in K[X]$ is additive iff
$A(X_0 + X_1) = A(X_0) + A(X_1)$ in $K[X_0, X_1]$. -/
theorem isAdditivePoly_iff_bivariate {K : Type*} [Field K] [Finite K] {A : K[X]} :
    IsAdditivePoly K A ↔
      Polynomial.aeval (MvPolynomial.X (R := K) (0 : Fin 2) + MvPolynomial.X 1) A =
        Polynomial.aeval (MvPolynomial.X (R := K) (0 : Fin 2)) A +
          Polynomial.aeval (MvPolynomial.X (R := K) (1 : Fin 2)) A := by
  refine ⟨fun hA ↦ hA.aeval_add _ _, fun hadd ↦ ?_⟩
  have hp : Nat.Prime (ringChar K) := CharP.prime_ringChar K
  have hconst : A.coeff 0 = 0 := by
    have hev := congrArg (MvPolynomial.aeval (fun _ : Fin 2 ↦ (0 : K))) hadd
    simp only [map_add, MvPolynomial.aeval_X, add_zero, ← aeval_algHom_apply] at hev
    have h0 : A.eval 0 = A.eval 0 + A.eval 0 := by
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hev
    exact left_eq_add.mp (coeff_zero_eq_eval_zero A ▸ h0)
  let φ : MvPolynomial (Fin 2) K →+* (K[X])[X] := MvPolynomial.eval₂Hom (C.comp C) ![C X, X]
  have hφ (x : MvPolynomial (Fin 2) K) : φ (Polynomial.aeval x A) = A.eval₂ (C.comp C) (φ x) := by
    rw [aeval_def, Polynomial.hom_eval₂]; congr 1; ext a; simp [φ, MvPolynomial.algebraMap_eq]
  have htay : Polynomial.taylor X (A.map C) = C A + A.map C := by
    have h1 := congrArg φ hadd
    rwa [map_add, hφ, hφ, hφ, map_add, show φ (MvPolynomial.X (R := K) 0) = C X by simp [φ],
      show φ (MvPolynomial.X (R := K) 1) = X by simp [φ],
      show A.eval₂ (C.comp C) (C X) = C A by rw [← Polynomial.hom_eval₂, eval₂_C_X],
      eval₂_C_comp_eq_map_comp, add_comm (C X) X, ← taylor_apply,
      eval₂_C_comp_eq_map_comp, comp_X] at h1
  intro m hm; rcases eq_or_ne m 0 with rfl | hm0
  · exact False.elim (hm hconst)
  · set i := m.factorization (ringChar K); set r := m / ringChar K ^ i
    have hm_eq : ringChar K ^ i * r = m := Nat.ordProj_mul_ordCompl_eq_self m (ringChar K)
    have hr_pos : 0 < r := Nat.ordCompl_pos (ringChar K) hm0
    have hr_ndvd : ¬ ringChar K ∣ r := Nat.not_dvd_ordCompl hp hm0
    by_cases hr1 : r = 1
    · exact ⟨i, by rw [← hm_eq, hr1, mul_one]⟩
    · exfalso
      have hr_gt : 1 < r := by omega
      have hhd : hasseDeriv (ringChar K ^ i) A = C (A.coeff (ringChar K ^ i)) := by
        have hc := congrArg (fun P : (K[X])[X] ↦ P.coeff (ringChar K ^ i)) htay
        rwa [taylor_coeff, hasseDeriv_map_C, eval_map, eval₂_C_X, coeff_add, coeff_C,
          ite_eq_right (fun h ↦ absurd h (pow_pos hp.pos i).ne'), zero_add, coeff_map] at hc
      have hc0 : (m.choose (ringChar K ^ i) : K) * A.coeff m = 0 := by
        have hc := congrArg (fun P : K[X] ↦ P.coeff (m - ringChar K ^ i)) hhd
        have hlt : ringChar K ^ i < m := hm_eq ▸ lt_mul_of_one_lt_right (pow_pos hp.pos i) hr_gt
        rwa [hasseDeriv_coeff, Nat.sub_add_cancel hlt.le, coeff_C,
          ite_eq_right (fun h ↦ by omega)] at hc
      have hchoose : (m.choose (ringChar K ^ i) : K) = (r : K) := by
        have hlhs : ((X + (1 : K[X])) ^ m).coeff (ringChar K ^ i) =
            (m.choose (ringChar K ^ i) : K) := by
          rw [← C_1, coeff_X_add_C_pow, one_pow, one_mul]
        have hrhs : ((X + (1 : K[X])) ^ m).coeff (ringChar K ^ i) = (r : K) := by
          rw [← hm_eq, pow_mul, IsAdditivePoly.add_pow_ringChar_pow_algebra (K := K) i X 1,
            one_pow, add_pow, finsetSum_coeff, Finset.sum_eq_single 1]
          · simp [coeff_X_pow]
          · intro j _ hj1
            rw [one_pow, mul_one, ← pow_mul, ← C_eq_natCast, mul_comm, coeff_C_mul, coeff_X_pow]
            have hjne : ringChar K ^ i ≠ ringChar K ^ i * j := fun heq ↦ hj1
              (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) (by simpa [mul_one] using heq.symm))
            rw [ite_eq_right hjne, mul_zero]
          · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))
        exact hlhs.symm.trans hrhs
      exact hr_ndvd ((ringChar.spec K r).mp ((mul_eq_zero.mp (hchoose ▸ hc0)).resolve_right hm))

/-- A polynomial $B \in K[X]$ is affine if $B = A + C\,b$ for additive $A$ and $b \in K$. -/
def IsAffinePoly (K : Type*) [Field K] (B : K[X]) : Prop :=
  ∃ A : K[X], ∃ b : K, IsAdditivePoly K A ∧ B = A + C b
/-- Definitional unfolding of `IsAffinePoly`. -/
theorem isAffinePoly_def (K : Type*) [Field K] (B : K[X]) :
    IsAffinePoly K B = ∃ A : K[X], ∃ b : K, IsAdditivePoly K A ∧ B = A + C b := rfl
/-- Characterization of `IsAffinePoly`. -/
theorem isAffinePoly_iff {K : Type*} [Field K] {B : K[X]} :
    IsAffinePoly K B ↔ ∃ A : K[X], ∃ b : K, IsAdditivePoly K A ∧ B = A + C b := Iff.rfl
/-- Every additive polynomial is affine. -/
theorem IsAffinePoly.of_isAdditivePoly {K : Type*} [Field K] {A : K[X]}
    (hA : IsAdditivePoly K A) : IsAffinePoly K A := ⟨A, 0, hA, by simp⟩
/-- Adding a constant to an additive polynomial produces an affine polynomial. -/
theorem IsAffinePoly.add_C {K : Type*} [Field K] {A : K[X]}
    (hA : IsAdditivePoly K A) (b : K) : IsAffinePoly K (A + C b) := ⟨A, b, hA, rfl⟩

/-- The formal derivative of an affine polynomial is `C (B.coeff 1)`. -/
theorem IsAffinePoly.derivative_eq_C {K : Type*} [Field K] {B : K[X]}
    (hB : IsAffinePoly K B) : B.derivative = C (B.coeff 1) := by
  obtain ⟨A, b, hA, rfl⟩ := hB
  rw [derivative_add, derivative_C, add_zero, hA.derivative_eq_C, coeff_add, coeff_C]; simp

/-- A nonconstant affine polynomial is separable iff `B.coeff 1 ≠ 0`. -/
theorem IsAffinePoly.separable_iff_coeff_one_ne_zero {K : Type*} [Field K] {B : K[X]}
    (hB : IsAffinePoly K B) (hdeg : 1 ≤ B.natDegree) : B.Separable ↔ B.coeff 1 ≠ 0 := by
  rw [Polynomial.separable_def, hB.derivative_eq_C]
  refine ⟨fun h hc ↦ ?_, fun hc ↦ ⟨0, C (B.coeff 1)⁻¹, ?_⟩⟩
  · rw [hc, C_0, isCoprime_zero_right] at h
    have hz : B.natDegree = 0 := natDegree_eq_zero_of_isUnit h; omega
  · rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ hc, C_1]

private lemma comp_add_C {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (P : K[X]) (c : K) :
    A.comp (P + C c) = A.comp P + C (A.eval c) := by
  rw [IsAdditivePoly.comp_eq_aeval, hA.aeval_add, ← IsAdditivePoly.comp_eq_aeval,
    ← IsAdditivePoly.comp_eq_aeval, comp_C]

/-- Iterating `A + C b` gives `A.polyIterate n + C (((A + C b).polyIterate n).eval 0)`. -/
theorem polyIterate_add_C_eq {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (b : K) (n : ℕ) :
    (A + C b).polyIterate n = A.polyIterate n + C (((A + C b).polyIterate n).eval 0) := by
  induction n with
  | zero => simp [polyIterate_zero]
  | succ n ih =>
    rw [polyIterate_succ, ih, add_comp, C_comp, comp_add_C hA,
      ← polyIterate_succ, add_assoc, ← C_add]
    congr 2; rw [eval_add, (hA.polyIterate (n + 1)).eval_zero, zero_add, eval_C]

/-- Every polynomial iterate of an affine polynomial is affine. -/
theorem polyIterate_isAffinePoly {K : Type*} [Field K] [Finite K] {B : K[X]}
    (hB : IsAffinePoly K B) (n : ℕ) : IsAffinePoly K (B.polyIterate n) := by
  obtain ⟨A, b, hA, rfl⟩ := hB; rw [polyIterate_add_C_eq hA b n]
  exact IsAffinePoly.add_C (hA.polyIterate n) _

/-- Iterating `A + C b` produces `A.polyIterate n + C (β n)` for a sequence `β : ℕ → K`. -/
theorem exists_polyIterate_eq_add_C {K : Type*} [Field K] [Finite K] {A : K[X]}
    (hA : IsAdditivePoly K A) (b : K) :
    ∃ β : ℕ → K, ∀ n : ℕ, (A + C b).polyIterate n = A.polyIterate n + C (β n) :=
  ⟨fun n ↦ ((A + C b).polyIterate n).eval 0, fun n ↦ polyIterate_add_C_eq hA b n⟩

/-- An additive polynomial is exceptional if it has the form
$C\,a \cdot X^{\mathrm{ringChar}(K)^h}$. -/
def IsExceptionalAdditive (K : Type*) [Field K] (A : K[X]) : Prop :=
  ∃ a : K, ∃ h : ℕ, A = C a * X ^ (ringChar K ^ h)
/-- Definitional unfolding of `IsExceptionalAdditive`. -/
theorem isExceptionalAdditive_def (K : Type*) [Field K] (A : K[X]) :
    IsExceptionalAdditive K A = ∃ a : K, ∃ h : ℕ, A = C a * X ^ (ringChar K ^ h) := rfl
/-- Characterization of `IsExceptionalAdditive`. -/
theorem isExceptionalAdditive_iff {K : Type*} [Field K] {A : K[X]} :
    IsExceptionalAdditive K A ↔ ∃ a : K, ∃ h : ℕ, A = C a * X ^ (ringChar K ^ h) := Iff.rfl

/-- $F \in K[X]$ is exceptional for iteration if $F = C\,a \cdot X^s + C\,b$ with $a \ne 0$ and
either $b = 0$ or $s = \mathrm{ringChar}(K)^h$. -/
def IsExceptionalIterPoly (K : Type*) [Field K] (F : K[X]) : Prop :=
  ∃ a : K, a ≠ 0 ∧ ∃ s : ℕ, ∃ b : K,
    F = C a * X ^ s + C b ∧ (b = 0 ∨ ∃ h : ℕ, s = ringChar K ^ h)
/-- Definitional unfolding of `IsExceptionalIterPoly`. -/
theorem isExceptionalIterPoly_def (K : Type*) [Field K] (F : K[X]) :
    IsExceptionalIterPoly K F = ∃ a : K, a ≠ 0 ∧ ∃ s : ℕ, ∃ b : K,
      F = C a * X ^ s + C b ∧ (b = 0 ∨ ∃ h : ℕ, s = ringChar K ^ h) := rfl
/-- Characterization of `IsExceptionalIterPoly`. -/
theorem isExceptionalIterPoly_iff {K : Type*} [Field K] {F : K[X]} :
    IsExceptionalIterPoly K F ↔ ∃ a : K, a ≠ 0 ∧ ∃ s : ℕ, ∃ b : K,
      F = C a * X ^ s + C b ∧ (b = 0 ∨ ∃ h : ℕ, s = ringChar K ^ h) := Iff.rfl

/-- If $A$ is additive and not exceptional, then $A + C\,b$ is not exceptional for iteration. -/
theorem not_isExceptionalIterPoly_of_affine {K : Type*} [Field K] [Finite K]
    {A : K[X]} (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K) :
    ¬ IsExceptionalIterPoly K (A + C b) := by
  rintro ⟨a, ha, s, b', hF, _⟩
  rcases s with _ | s
  · have hsub : A = C (a + b' - b) := by
      rw [pow_zero, mul_one, ← C_add] at hF
      rw [C_sub, C_add, eq_sub_iff_add_eq]; simpa [C_add] using hF
    have h0 : a + b' - b = 0 := by
      simpa only [hA.coeff_zero_eq_zero, coeff_C_zero] using
        (congrArg (fun P : K[X] ↦ P.coeff 0) hsub).symm
    exact hne ⟨0, 0, by simp [hsub, h0]⟩
  · have heval := congrArg (fun P : K[X] ↦ P.eval 0) hF
    simp only [eval_add, eval_C, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero s),
      mul_zero, zero_add, hA.eval_zero, eval_mul] at heval
    subst heval
    have hAs : A = C a * X ^ (s + 1) := by linear_combination hF
    obtain ⟨h, hh⟩ := hA (s + 1) (by rw [hAs]; simpa using ha)
    exact hne ⟨a, h, hh ▸ hAs⟩

end AdditiveAndAffine

/-! ### 2. Separable $p$-Power Decomposition of Additive and Affine Iterates -/

section SeparableDecomposition

variable {K : Type*} [Field K] [Finite K]

private lemma exists_additive_pow_char_eq_of_coeff_one_zero {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (hc1 : A.coeff 1 = 0) :
    ∃ A₁ : K[X], IsAdditivePoly K A₁ ∧ A₁ ≠ 0 ∧ A₁ ^ ringChar K = A ∧
      A₁.natDegree < A.natDegree := by
  have hp : (ringChar K).Prime := CharP.prime_ringChar K
  have _ : Fact (ringChar K).Prime := ⟨hp⟩
  let A₁ := (contract (ringChar K) A).map ((frobeniusEquiv K (ringChar K)).symm : K →+* K)
  have hpow : A₁ ^ ringChar K = A := by
    rw [← polynomial_expand_eq (R := K) (ringChar K) (contract (ringChar K) A),
      expand_contract (ringChar K) (by rw [hA.derivative_eq_C, hc1, C_0]) hp.ne_zero]
  have hA₁0 : A₁ ≠ 0 := fun h0 ↦ hA0 (by rw [← hpow, h0, zero_pow hp.ne_zero])
  have hA₁ : IsAdditivePoly K A₁ := by
    intro m hm
    simp only [A₁, coeff_map, ne_eq, RingHom.coe_coe, EmbeddingLike.map_eq_zero_iff,
      coeff_contract hp.ne_zero] at hm
    obtain ⟨i, hi⟩ := hA (m * ringChar K) hm
    rcases i with _ | i
    · rw [pow_zero] at hi
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hi
      · have := Nat.le_mul_of_pos_left (ringChar K) (Nat.pos_of_ne_zero hm0)
        have := hp.one_lt; omega
    · rw [pow_succ] at hi; exact ⟨i, mul_right_cancel₀ hp.ne_zero hi⟩
  refine ⟨A₁, hA₁, hA₁0, hpow, ?_⟩
  rw [show A.natDegree = ringChar K * A₁.natDegree by rw [← hpow, natDegree_pow]]
  exact lt_mul_of_one_lt_left (hA₁.natDegree_pos hA₁0) hp.one_lt

/-- Every nonzero additive $A \in K[X]$ factors as $A_0^{\mathrm{ringChar}(K)^h}$ with $A_0$
separable additive. -/
theorem exists_separable_additive_pow_char_pow {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) :
    ∃ A₀ : K[X], ∃ h : ℕ, IsAdditivePoly K A₀ ∧ A₀.Separable ∧ A = A₀ ^ (ringChar K ^ h) := by
  suffices h : ∀ (n : ℕ) (B : K[X]), B.natDegree = n → IsAdditivePoly K B → B ≠ 0 →
      ∃ A₀ : K[X], ∃ k : ℕ, IsAdditivePoly K A₀ ∧ A₀.Separable ∧ B = A₀ ^ (ringChar K ^ k) from
    h A.natDegree A rfl hA hA0
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B hn hB hB0
    by_cases hsep : B.Separable
    · exact ⟨B, 0, hB, hsep, by simp⟩
    · have hc1 : B.coeff 1 = 0 := by
        contrapose! hsep; exact hB.separable_iff_coeff_one_ne_zero.mpr hsep
      obtain ⟨B₁, hB₁, hB₁0, hpow, hdeg⟩ := exists_additive_pow_char_eq_of_coeff_one_zero hB hB0 hc1
      obtain ⟨A₀, k, hA₀, hsep₀, hB₁eq⟩ := ih B₁.natDegree (hn ▸ hdeg) B₁ rfl hB₁ hB₁0
      exact ⟨A₀, k + 1, hA₀, hsep₀, by rw [← hpow, hB₁eq, ← pow_mul, ← pow_succ]⟩

private lemma comp_pow_char_pow (m : ℕ) (F P : K[X]) :
    let p := ringChar K
    let _ : Fact p.Prime := ⟨CharP.prime_ringChar K⟩
    F.comp (P ^ p ^ m) = ((F.map (iterateFrobeniusEquiv K p m).symm).comp P) ^ p ^ m := by
  intro p _
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp, hf, hg, Polynomial.map_add, add_comp, add_pow_char_pow]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← pow_mul, mul_comm (p ^ m) k, pow_mul]
    simp only [RingHom.coe_coe, ← iterateFrobeniusEquiv_def (R := K) p m,
      RingEquiv.apply_symm_apply]

/-- For non-exceptional additive $A$ and $b \in K$,
$(A + C\,b)^{(n)} = B_n^{\mathrm{ringChar}(K)^{hn}}$ with $B_n$ affine separable of degree
$\mathrm{ringChar}(K)^{dn}$ ($d \ge 1$). -/
theorem exists_separable_affine_polyIterate {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) (b : K) :
    ∃ (h d : ℕ), 1 ≤ d ∧
      ∀ n : ℕ, ∃ Bₙ : K[X], IsAffinePoly K Bₙ ∧ Bₙ.Separable ∧
        Bₙ.natDegree = ringChar K ^ (d * n) ∧
        (A + C b).polyIterate n = Bₙ ^ (ringChar K ^ (h * n)) := by
  have hp : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  obtain ⟨A₀, h, hA₀, hsep₀, hAeq⟩ :=
    exists_separable_additive_pow_char_pow hA (fun h0 ↦ hne ⟨0, 0, by simp [h0]⟩)
  obtain ⟨d, hd⟩ := hA₀.natDegree_eq_char_pow hsep₀.ne_zero
  have hd_pos : 1 ≤ d := by
    by_contra hd0; have hd0' : d = 0 := by omega
    rw [hd0', pow_zero] at hd
    have hA₀_eq : A₀ = C (A₀.coeff 1) * X := by
      ext m; rcases m with _ | _ | m
      · simp [hA₀.coeff_zero_eq_zero]
      · simp
      · simp [coeff_eq_zero_of_natDegree_lt (by omega : A₀.natDegree < m + 2)]
    apply hne; refine ⟨A₀.coeff 1 ^ ringChar K ^ h, h, ?_⟩
    conv_lhs => rw [hAeq, hA₀_eq, mul_pow, ← C_pow]
  let b₀ : K := (iterateFrobeniusEquiv K (ringChar K) h).symm b
  let B₀ : K[X] := A₀ + C b₀
  have hB₀_aff : IsAffinePoly K B₀ := IsAffinePoly.add_C hA₀ b₀
  have hB₀_deg : B₀.natDegree = ringChar K ^ d := by
    have hlt : (C b₀ : K[X]).natDegree < A₀.natDegree := by
      rw [natDegree_C, hd]; exact pow_pos hp.out.pos d
    dsimp only [B₀]; rw [natDegree_add_eq_left_of_natDegree_lt hlt, hd]
  have hB₀_sep : B₀.Separable := by
    rw [hB₀_aff.separable_iff_coeff_one_ne_zero
      (by rw [hB₀_deg]; exact Nat.one_le_pow d _ hp.out.pos),
      show B₀.coeff 1 = A₀.coeff 1 by simp [B₀]]
    exact hA₀.separable_iff_coeff_one_ne_zero.mp hsep₀
  have hB_pow : A + C b = B₀ ^ ringChar K ^ h := by
    have hb0 : b₀ ^ ringChar K ^ h = b := by
      dsimp only [b₀]
      rw [← iterateFrobeniusEquiv_def (R := K) (ringChar K) h, RingEquiv.apply_symm_apply]
    dsimp only [B₀]; rw [add_pow_char_pow, ← hAeq, ← C_pow, hb0]
  refine ⟨h, d, hd_pos, fun n ↦ ?_⟩
  induction n with
  | zero => exact ⟨X, IsAffinePoly.of_isAdditivePoly (IsAdditivePoly.X K), separable_X,
      by simp, by simp [polyIterate_zero]⟩
  | succ n ih =>
    obtain ⟨Bₙ, hBₙ_aff, hBₙ_sep, hBₙ_deg, hBₙ_it⟩ := ih
    let σ := (iterateFrobeniusEquiv K (ringChar K) (h * n)).symm
    let B' := (B₀.map σ).comp Bₙ
    have hBₙ_copy := hBₙ_aff; obtain ⟨Aₙ, bₙ, hAₙ, hBₙeq⟩ := hBₙ_copy
    have hB'_aff : IsAffinePoly K B' := by
      dsimp only [B', B₀]
      rw [Polynomial.map_add, Polynomial.map_C, add_comp, C_comp, hBₙeq,
        comp_add_C (hA₀.map (σ : K →+* K)), add_assoc, ← C_add]
      exact IsAffinePoly.add_C ((hA₀.map (σ : K →+* K)).comp hAₙ) _
    have hB'_deg : B'.natDegree = ringChar K ^ (d * (n + 1)) := by
      dsimp only [B']
      rw [natDegree_comp, natDegree_map_eq_of_injective σ.injective, hB₀_deg, hBₙ_deg, ← pow_add,
        mul_add, mul_one, add_comm d (d * n)]
    have hB'_sep : B'.Separable := by
      rw [hB'_aff.separable_iff_coeff_one_ne_zero
        (by rw [hB'_deg]; exact Nat.one_le_pow _ _ hp.out.pos)]
      have hderiv2 : B'.derivative = C (σ (B₀.coeff 1) * Bₙ.coeff 1) := by
        dsimp only [B']; rw [derivative_comp, derivative_map, hB₀_aff.derivative_eq_C,
          Polynomial.map_C, C_comp, hBₙ_aff.derivative_eq_C, ← C_mul, mul_comm]; rfl
      have hceq := congrArg (fun P : K[X] ↦ P.coeff 0)
        (hB'_aff.derivative_eq_C.symm.trans hderiv2)
      simp only [coeff_C_zero] at hceq; rw [hceq]
      have h1 : B₀.coeff 1 ≠ 0 := (hB₀_aff.separable_iff_coeff_one_ne_zero
        (by rw [hB₀_deg]; exact Nat.one_le_pow d _ hp.out.pos)).mp hB₀_sep
      have h2 : Bₙ.coeff 1 ≠ 0 := (hBₙ_aff.separable_iff_coeff_one_ne_zero
        (by rw [hBₙ_deg]; exact Nat.one_le_pow _ _ hp.out.pos)).mp hBₙ_sep
      exact mul_ne_zero (σ.map_ne_zero_iff.mpr h1) h2
    refine ⟨B', hB'_aff, hB'_sep, hB'_deg, ?_⟩
    rw [polyIterate_succ, hBₙ_it, hB_pow, pow_comp, comp_pow_char_pow, ← pow_mul, ← pow_add,
      mul_add, mul_one, add_comm (h * n) h]

/-- For non-exceptional additive $A$, $A^{(n)} = A_n^{\mathrm{ringChar}(K)^{hn}}$ with $A_n$
additive separable of degree $\mathrm{ringChar}(K)^{dn}$ ($d \ge 1$). -/
theorem exists_separable_additive_polyIterate {A : K[X]}
    (hA : IsAdditivePoly K A) (hne : ¬ IsExceptionalAdditive K A) :
    ∃ (h d : ℕ), 1 ≤ d ∧
      ∀ n : ℕ, ∃ Aₙ : K[X], IsAdditivePoly K Aₙ ∧ Aₙ.Separable ∧
        Aₙ.natDegree = ringChar K ^ (d * n) ∧ A.polyIterate n = Aₙ ^ (ringChar K ^ (h * n)) := by
  have _ : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  obtain ⟨h, d, hd, haff⟩ := exists_separable_affine_polyIterate hA hne 0
  have hit : ∀ m : ℕ, (fun y ↦ A.eval y)^[m] 0 = 0 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hA.eval_zero]
  refine ⟨h, d, hd, fun n ↦ ?_⟩
  obtain ⟨Bₙ, hBₙ_aff, hBₙ_sep, hBₙ_deg, hBₙ_it⟩ := haff n
  rw [C_0, add_zero] at hBₙ_it
  obtain ⟨Aₙ, bₙ, hAₙ, rfl⟩ := hBₙ_aff
  have hb0 : bₙ = 0 := by
    have hev := congrArg (fun P : K[X] ↦ P.eval 0) hBₙ_it
    rw [eval_pow, eval_add, hAₙ.eval_zero, zero_add, eval_C, eval_polyIterate, hit n] at hev
    exact eq_zero_of_pow_eq_zero hev.symm
  exact ⟨Aₙ, hAₙ, by simpa [hb0] using hBₙ_sep, by simpa [hb0] using hBₙ_deg,
    by simpa [hb0] using hBₙ_it⟩

end SeparableDecomposition

/-! ### 3. Extension Tower and Splitting Degrees -/

section ExtensionTower

variable (K : Type*) [Field K] [Finite K]

/-- The degree-$n$ extension of $K$ inside `AlgebraicClosure K`. -/
noncomputable abbrev extField (n : ℕ) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.frobeniusPow K (AlgebraicClosure K) n

/-- Definitional unfolding of `extField`. -/
theorem extField_def (n : ℕ) :
    extField K n = IntermediateField.frobeniusPow K (AlgebraicClosure K) n := rfl

variable {K} in
/-- Membership in `extField K n` holds iff $x^{|K|^n} = x$. -/
@[grind =] theorem mem_extField {n : ℕ} {x : AlgebraicClosure K} :
    x ∈ extField K n ↔ x ^ Nat.card K ^ n = x := IntermediateField.mem_frobeniusPow

/-- For $1 \le n$, `extField K n` is a finite field. -/
theorem finite_extField {n : ℕ} (hn : 1 ≤ n) : Finite (extField K n) := by
  let _ := Fintype.ofFinite K
  have _ : Finite (TauCeti.FiniteField.frobeniusFixedSubalgebra K (AlgebraicClosure K) n) :=
    TauCeti.FiniteField.finite_frobeniusFixedSubalgebra (Nat.ne_of_gt hn)
  exact Finite.of_equiv (↥(TauCeti.FiniteField.frobeniusFixedSubalgebra K (AlgebraicClosure K) n))
    (Equiv.subtypeEquivRight fun _ ↦ by
      rw [mem_extField, TauCeti.FiniteField.mem_frobeniusFixedSubalgebra])

/-- For $1 \le n$, the cardinality of `extField K n` is $|K|^n$. -/
theorem natCard_extField {n : ℕ} (hn : 1 ≤ n) : Nat.card (extField K n) = Nat.card K ^ n := by
  let _ := Fintype.ofFinite K
  have hcard := TauCeti.natCard_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow
    K (AlgebraicClosure K) (r := n) (Nat.ne_of_gt hn)
  have heq : extField K n ≃ ↥(IntermediateField.fixedField
      (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic K (AlgebraicClosure K) ^ n))) :=
    Equiv.subtypeEquivRight fun x ↦ by
      rw [mem_extField, IntermediateField.mem_fixedField_zpowers_iff, AlgEquiv.coe_pow,
        FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, Nat.card_eq_fintype_card]
  rw [Nat.card_congr heq, hcard, Nat.card_eq_fintype_card]

/-- For $1 \le n$, the degree $[K_n : K]$ of `extField K n` over $K$ equals $n$. -/
theorem finrank_extField {n : ℕ} (hn : 1 ≤ n) : Module.finrank K (extField K n) = n := by
  have _ : Finite (extField K n) := finite_extField K hn
  have hcard := Module.natCard_eq_pow_finrank (K := K) (V := extField K n)
  rw [natCard_extField K hn] at hcard
  exact (Nat.pow_right_injective Finite.one_lt_card hcard).symm

variable {K}

/-- For $1 \le m, n$, `extField K m ≤ extField K n` iff $m \mid n$. -/
theorem extField_le_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    extField K m ≤ extField K n ↔ m ∣ n := by
  refine ⟨fun h ↦ ?_, IntermediateField.frobeniusPow_le_of_dvd⟩
  have _ : Finite (extField K n) := finite_extField K hn
  have hdvd := FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨IntermediateField.inclusion h⟩
  rwa [finrank_extField K hm, finrank_extField K hn] at hdvd

/-- For $1 \le m, n$, `extField K m ⊓ extField K n = extField K (Nat.gcd m n)`. -/
theorem extField_inf {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    extField K m ⊓ extField K n = extField K (Nat.gcd m n) := by
  refine le_antisymm ?_ (le_inf (IntermediateField.frobeniusPow_le_of_dvd (Nat.gcd_dvd_left m n))
    (IntermediateField.frobeniusPow_le_of_dvd (Nat.gcd_dvd_right m n)))
  let E : IntermediateField K (AlgebraicClosure K) := extField K m ⊓ extField K n
  have _ : Finite (extField K m) := finite_extField K hm
  have _ : Finite E :=
    Finite.of_injective _ (IntermediateField.inclusion (inf_le_left : E ≤ extField K m)).injective
  have hdvd (d : ℕ) (hd : 1 ≤ d) (hle : E ≤ extField K d) : Module.finrank K E ∣ d := by
    have _ : Finite (extField K d) := finite_extField K hd
    simpa [finrank_extField K hd] using
      FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨IntermediateField.inclusion hle⟩
  intro x hx
  have hpow : (⟨x, hx⟩ : E) ^ Nat.card E = ⟨x, hx⟩ := by
    let _ := Fintype.ofFinite E; rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card _
  have hpow' : x ^ Nat.card K ^ Module.finrank K E = x := by
    simpa only [SubmonoidClass.coe_pow, Module.natCard_eq_pow_finrank (K := K) (V := E)] using
      congrArg Subtype.val hpow
  exact IntermediateField.frobeniusPow_le_of_dvd
    (Nat.dvd_gcd (hdvd m hm inf_le_left) (hdvd n hn inf_le_right)) (mem_extField.mpr hpow')

/-- Any finite field extension $L / K$ of degree $n \ge 1$ is isomorphic to `extField K n`. -/
theorem algEquiv_extField_of_finrank_eq {L : Type*} [Field L] [Algebra K L] {n : ℕ}
    (hn : 1 ≤ n) (hdeg : Module.finrank K L = n) : Nonempty (L ≃ₐ[K] extField K n) := by
  have _ : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have _ : Finite L := Module.finite_of_finite K
  have _ : Finite (extField K n) := finite_extField K hn
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (by rw [hdeg, finrank_extField K hn] : Module.finrank K L ∣ Module.finrank K (extField K n))
  let _ := Fintype.ofFinite L; let _ := Fintype.ofFinite (extField K n)
  have hcard : Fintype.card L = Fintype.card (extField K n) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := K), natCard_extField K hn, hdeg]
  exact ⟨AlgEquiv.ofBijective φ
    ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, hcard⟩)⟩

variable (K) in
/-- The splitting degree $s_F$ of $F \in K[X]$: the least $s \ge 1$ such that $F$ splits over
`extField K s`. -/
noncomputable def splittingDeg (F : K[X]) : ℕ :=
  sInf {s : ℕ | 0 < s ∧ (F.map (algebraMap K (extField K s))).Splits}

variable (K) in
/-- Definitional unfolding of `splittingDeg`. -/
theorem splittingDeg_def (F : K[X]) :
    splittingDeg K F = sInf {s : ℕ | 0 < s ∧ (F.map (algebraMap K (extField K s))).Splits} := rfl

variable (K) in
/-- The splitting degree $s_F(n)$ of the $n$-th iterate $F^{(n)}$ over $K$. -/
noncomputable abbrev splittingDegIter (F : K[X]) (n : ℕ) : ℕ := splittingDeg K (F.polyIterate n)

variable (K) in
/-- Definitional unfolding of `splittingDegIter`. -/
theorem splittingDegIter_def (F : K[X]) (n : ℕ) :
    splittingDegIter K F n = splittingDeg K (F.polyIterate n) := rfl

private lemma intermediateField_eq_extField_finrank
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    E = extField K (Module.finrank K E) := by
  have _ : Finite E := Module.finite_of_finite K
  have hpos : 1 ≤ Module.finrank K E := Module.finrank_pos
  have _ : Finite (extField K (Module.finrank K E)) := finite_extField K hpos
  have hle : E ≤ extField K (Module.finrank K E) := by
    intro x hx; rw [mem_extField]
    have hpow : (⟨x, hx⟩ : E) ^ Nat.card E = ⟨x, hx⟩ := by
      let _ := Fintype.ofFinite E; rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card _
    simpa only [SubmonoidClass.coe_pow, Module.natCard_eq_pow_finrank (K := K) (V := E)] using
      congrArg Subtype.val hpow
  let _ := Fintype.ofFinite E; let _ := Fintype.ofFinite (extField K (Module.finrank K E))
  have hcard : Fintype.card E = Fintype.card (extField K (Module.finrank K E)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := K) (V := E), natCard_extField K hpos]
  have hbij := (Fintype.bijective_iff_injective_and_card (IntermediateField.inclusion hle)).mpr
    ⟨(IntermediateField.inclusion hle).injective, hcard⟩
  ext x; refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
  obtain ⟨⟨y, hy⟩, hyx⟩ := hbij.2 ⟨x, hx⟩
  have hyeq : y = x := congrArg Subtype.val hyx; exact hyeq ▸ hy

private lemma splittingDeg_eq_finrank_adjoin_aux (F : K[X]) :
    let E := IntermediateField.adjoin K (F.rootSet (AlgebraicClosure K))
    1 ≤ Module.finrank K E ∧ (F.map (algebraMap K E)).Splits ∧
      E = extField K (Module.finrank K E) ∧ splittingDeg K F = Module.finrank K E := by
  intro E
  have hsplit_alg : (F.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
  have hsplit_E : (F.map (algebraMap K E)).Splits := IntermediateField.splits_of_splits hsplit_alg
    fun _ hx ↦ IntermediateField.subset_adjoin K (F.rootSet (AlgebraicClosure K)) hx
  have _ : F.IsSplittingField K E := IntermediateField.adjoin_rootSet_isSplittingField hsplit_alg
  have _ : FiniteDimensional K E := Polynomial.IsSplittingField.finiteDimensional E F
  have hpos : 1 ≤ Module.finrank K E := Module.finrank_pos
  have hE : E = extField K (Module.finrank K E) := intermediateField_eq_extField_finrank E
  set m := Module.finrank K E
  have hmem : m ∈ {s : ℕ | 0 < s ∧ (F.map (algebraMap K (extField K s))).Splits} :=
    ⟨hpos, hE ▸ hsplit_E⟩
  have hm_eq : splittingDeg K F = m := by
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨m, hmem⟩ fun s ⟨hs, hsp⟩ ↦ ?_)
    have hsub : E ≤ extField K s := by
      rw [IntermediateField.adjoin_le_iff]
      exact (IntermediateField.splits_iff_mem hsplit_alg).mp hsp
    rw [hE] at hsub; exact Nat.le_of_dvd hs ((extField_le_iff hpos hs).mp hsub)
  exact ⟨hpos, hsplit_E, hE, hm_eq⟩

variable (K) in
/-- The splitting degree `splittingDeg K F` is always positive. -/
theorem splittingDeg_pos (F : K[X]) : 0 < splittingDeg K F := by
  obtain ⟨hpos, _, _, hm_eq⟩ := splittingDeg_eq_finrank_adjoin_aux F; exact hm_eq ▸ hpos

variable (K) in
/-- Any polynomial $F \in K[X]$ splits completely over `extField K (splittingDeg K F)`. -/
theorem splits_extField_splittingDeg (F : K[X]) :
    (F.map (algebraMap K (extField K (splittingDeg K F)))).Splits := by
  obtain ⟨_, hsplit, hE, hm_eq⟩ := splittingDeg_eq_finrank_adjoin_aux F; exact hm_eq ▸ hE ▸ hsplit

/-- For $1 \le s$, `splittingDeg K F ∣ s` iff $F$ splits completely over `extField K s`. -/
theorem splittingDeg_dvd_iff {F : K[X]} {s : ℕ} (hs : 1 ≤ s) :
    splittingDeg K F ∣ s ↔ (F.map (algebraMap K (extField K s))).Splits := by
  refine ⟨fun hdvd ↦ (splits_extField_splittingDeg K F).of_algHom
    (IntermediateField.inclusion ((extField_le_iff (splittingDeg_pos K F) hs).mpr hdvd)),
    fun hsp ↦ ?_⟩
  obtain ⟨hpos, _, hE, hm_eq⟩ := splittingDeg_eq_finrank_adjoin_aux F
  have hsub : IntermediateField.adjoin K (F.rootSet (AlgebraicClosure K)) ≤ extField K s := by
    rw [IntermediateField.adjoin_le_iff]
    exact (IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).mp hsp
  rw [hE] at hsub; rw [hm_eq]; exact (extField_le_iff hpos hs).mp hsub

variable (K) in
/-- `splittingDeg K F` equals the degree over $K$ of `IntermediateField.adjoin K (F.rootSet _)`. -/
theorem splittingDeg_eq_finrank_adjoin (F : K[X]) :
    splittingDeg K F =
      Module.finrank K ↥(IntermediateField.adjoin K (F.rootSet (AlgebraicClosure K))) :=
  (splittingDeg_eq_finrank_adjoin_aux F).2.2.2

/-- For any field extension $L / K$ of degree $s \ge 1$, `splittingDeg K F ∣ s` iff $F$ splits
over $L$. -/
theorem splittingDeg_dvd_iff_splits_of_finrank_eq {L : Type*} [Field L] [Algebra K L]
    {F : K[X]} {s : ℕ} (hs : 1 ≤ s) (hdeg : Module.finrank K L = s) :
    splittingDeg K F ∣ s ↔ (F.map (algebraMap K L)).Splits := by
  obtain ⟨e⟩ := algEquiv_extField_of_finrank_eq hs hdeg
  rw [splittingDeg_dvd_iff hs]
  exact ⟨fun h ↦ h.of_algHom e.symm.toAlgHom, fun h ↦ h.of_algHom e.toAlgHom⟩

variable (K) in
/-- The splitting degree of the $0$-th iterate $F^{(0)} = X$ is $1$. -/
@[simp] theorem splittingDegIter_zero (F : K[X]) : splittingDegIter K F 0 = 1 := by
  rw [splittingDegIter_def, polyIterate_zero]
  exact Nat.dvd_one.mp ((splittingDeg_dvd_iff (le_refl 1)).mpr (by simp))

omit [Finite K] in
private lemma polyIterate_dvd_of_eval_zero {F : K[X]} (h0 : F.eval 0 = 0) {j n : ℕ}
    (hjn : j ≤ n) : F.polyIterate j ∣ F.polyIterate n := by
  obtain ⟨Q, hQ⟩ : X ∣ F := by simpa using dvd_iff_isRoot.mpr h0
  have hstep : ∀ k : ℕ, F.polyIterate k ∣ F.polyIterate (k + 1) := fun k ↦
    ⟨Q.comp (F.polyIterate k), by rw [polyIterate_succ]; nth_rw 1 [hQ]; simp⟩
  induction hjn with | refl => exact dvd_refl _ | @step m _ ih => exact dvd_trans ih (hstep m)

/-- If $F(0) = 0$ and $1 \le j \le n$, then `splittingDegIter K F j ∣ splittingDegIter K F n`. -/
theorem splittingDegIter_dvd_of_le {F : K[X]} (h0 : F.eval 0 = 0) {j n : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) : splittingDegIter K F j ∣ splittingDegIter K F n := by
  rcases eq_or_ne F 0 with rfl | hF0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans hj hjn)
    rw [splittingDegIter_def, splittingDegIter_def, polyIterate_succ, polyIterate_succ,
      zero_comp, zero_comp]
  · have hdeg1 : 1 ≤ F.natDegree := by
      simpa using natDegree_le_of_dvd (by simpa using dvd_iff_isRoot.mpr h0 : X ∣ F) hF0
    have hFn0 : F.polyIterate n ≠ 0 := fun hz ↦ by
      have hdeg := natDegree_polyIterate F n
      rw [hz, natDegree_zero] at hdeg; exact (pow_pos hdeg1 n).ne' hdeg.symm
    rw [splittingDegIter_def, splittingDeg_dvd_iff (splittingDeg_pos K (F.polyIterate n))]
    exact (splits_extField_splittingDeg K (F.polyIterate n)).of_dvd
      (map_ne_zero hFn0) (Polynomial.map_dvd _ (polyIterate_dvd_of_eval_zero h0 hjn))

/-- For any polynomial $F \in K[X]$ and $1 \le j \le n$,
`splittingDegIter K F j ∣ splittingDegIter K F n`. -/
theorem splittingDegIter_dvd_of_le_general (F : K[X]) {j n : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) : splittingDegIter K F j ∣ splittingDegIter K F n := by
  rcases Nat.eq_zero_or_pos F.natDegree with hdeg0 | hdeg_pos
  · obtain ⟨b, rfl⟩ := natDegree_eq_zero.mp hdeg0
    have hconst : ∀ m : ℕ, 1 ≤ m → (C b).polyIterate m = C b := fun m hm ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; rw [polyIterate_succ, C_comp]
    rw [splittingDegIter_def, splittingDegIter_def, hconst j hj, hconst n (le_trans hj hjn)]
  · set s := splittingDegIter K F n
    rw [splittingDegIter_def, splittingDeg_dvd_iff (splittingDeg_pos K (F.polyIterate n))]
    have hsplit_n := splits_extField_splittingDeg K (F.polyIterate n)
    refine IntermediateField.splits_of_splits (IsAlgClosed.splits _) fun α hα ↦ ?_
    have hdeg_sub : ((F.polyIterate (n - j)).map (algebraMap K (AlgebraicClosure K)) -
        C α).degree ≠ 0 := by
      refine ne_of_gt (natDegree_pos_iff_degree_pos.mp ?_)
      rw [natDegree_sub_C, natDegree_map, natDegree_polyIterate]; exact Nat.one_le_pow _ _ hdeg_pos
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg_sub
    have hz' : aeval z (F.polyIterate (n - j)) = α := by
      simpa only [IsRoot.def, eval_sub, eval_map_algebraMap, eval_C, sub_eq_zero] using hz
    have hzn : aeval z (F.polyIterate n) = 0 := by
      rw [← Nat.add_sub_of_le hjn, polyIterate_add, aeval_comp, hz', (mem_rootSet'.mp hα).2]
    have hFn0 : F.polyIterate n ≠ 0 := fun h0 ↦ by
      have hdeg_n := natDegree_polyIterate F n
      rw [h0, natDegree_zero] at hdeg_n; exact (pow_pos hdeg_pos n).ne' hdeg_n.symm
    have hz_E : z ∈ extField K s :=
      (IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).mp hsplit_n z
        (mem_rootSet.mpr ⟨hFn0, hzn⟩)
    have hsub : z = algebraMap (extField K s) (AlgebraicClosure K) ⟨z, hz_E⟩ := rfl
    have hα_eq : α = algebraMap (extField K s) (AlgebraicClosure K)
        (aeval (⟨z, hz_E⟩ : extField K s) (F.polyIterate (n - j))) := by
      conv_lhs => rw [← hz', hsub, aeval_algebraMap_apply]
    rw [hα_eq]; exact SetLike.coe_mem _

/-- For an affine $B \in K[X]$ and $1 \le j \le n$,
`splittingDegIter K B j ∣ splittingDegIter K B n`. -/
theorem splittingDegIter_dvd_of_le_affine {B : K[X]} (hB : IsAffinePoly K B) {j n : ℕ}
    (hj : 1 ≤ j) (hjn : j ≤ n) : splittingDegIter K B j ∣ splittingDegIter K B n := by
  obtain ⟨A, b, _, rfl⟩ := hB; exact splittingDegIter_dvd_of_le_general (A + C b) hj hjn

/-- Composition compatibility:
`splittingDegIter K (F.polyIterate k) n = splittingDegIter K F (k * n)`. -/
theorem splittingDegIter_polyIterate (F : K[X]) (k n : ℕ) :
    splittingDegIter K (F.polyIterate k) n = splittingDegIter K F (k * n) := by
  rw [splittingDegIter_def, splittingDegIter_def, ← polyIterate_mul]

end ExtensionTower

/-! ### 4. Additive Divisibility, Commutation, $q$-Linearized Associates, and $\mathcal{S}_{s,r}$ -/

section LinearizedTools

variable {K : Type*} [Field K] [Finite K]

/-- For additive $A, B \in K[X]$ with $A \ne 0$, $A \mid B$ iff $B = C \circ A$ for additive $C$. -/
theorem additive_dvd_iff_exists_comp {A B : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (hB : IsAdditivePoly K B) :
    A ∣ B ↔ ∃ C : K[X], IsAdditivePoly K C ∧ B = C.comp A := by
  constructor
  · intro hdvd
    suffices h : ∀ (n : ℕ) (P : K[X]), P.natDegree = n → IsAdditivePoly K P → A ∣ P →
        ∃ C : K[X], IsAdditivePoly K C ∧ P = C.comp A from h B.natDegree B rfl hB hdvd
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P hn hP hAP
      by_cases hP0 : P = 0
      · exact ⟨0, IsAdditivePoly.zero K, by simp [hP0]⟩
      · obtain ⟨a, ha⟩ := hA.natDegree_eq_char_pow hA0
        obtain ⟨b, hb⟩ := hP.natDegree_eq_char_pow hP0
        have hab : a ≤ b := (Nat.pow_le_pow_iff_right (CharP.prime_ringChar K).one_lt).mp
          (by rw [← ha, ← hb]; exact natDegree_le_of_dvd hAP hP0)
        set d := b - a; set c : K := P.leadingCoeff * (A.leadingCoeff⁻¹) ^ (ringChar K ^ d)
        set T : K[X] := Polynomial.C c * X ^ (ringChar K ^ d)
        have hT : IsAdditivePoly K T := IsAdditivePoly.C_mul_X_pow K c d
        have hc0 : c ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hP0)
          (pow_ne_zero _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hA0)))
        have hTA_eq : T.comp A = Polynomial.C c * A ^ (ringChar K ^ d) := by
          simp [T, mul_comp, C_comp, pow_comp, X_comp]
        have hTA_deg : (T.comp A).natDegree = P.natDegree := by
          rw [hTA_eq, natDegree_C_mul hc0, natDegree_pow, ha, ← pow_add,
            Nat.sub_add_cancel hab, ← hb]
        have hTA_lc : (T.comp A).leadingCoeff = P.leadingCoeff := by
          rw [hTA_eq, leadingCoeff_C_mul_of_isUnit hc0.isUnit, leadingCoeff_pow]
          dsimp only [c]
          rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hA0)),
            mul_one]
        set P' := P - T.comp A
        by_cases hP'0 : P' = 0
        · exact ⟨T, hT, sub_eq_zero.mp hP'0⟩
        · have hP'_deg : P'.natDegree < n := by
            have hTA0 : T.comp A ≠ 0 :=
              hTA_eq ▸ mul_ne_zero (C_ne_zero.mpr hc0) (pow_ne_zero _ hA0)
            have hdeg_eq : P.degree = (T.comp A).degree := by
              rw [degree_eq_natDegree hP0, degree_eq_natDegree hTA0, hTA_deg]
            exact hn ▸ natDegree_lt_natDegree hP'0 (degree_sub_lt_left hdeg_eq hP0 hTA_lc.symm)
          have hP'_dvd : A ∣ P' := dvd_sub hAP (hTA_eq ▸ dvd_mul_of_dvd_right
            (dvd_pow_self A (pow_pos (CharP.prime_ringChar K).pos d).ne') _)
          obtain ⟨C', hC', hP'eq⟩ := ih P'.natDegree hP'_deg P' rfl (hP.sub (hT.comp hA)) hP'_dvd
          exact ⟨C' + T, hC'.add hT, by rw [add_comp, ← hP'eq]; dsimp only [P']; ring⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨Q, hQ⟩ : X ∣ C := by simpa using dvd_iff_isRoot.mpr hC.eval_zero
    exact ⟨Q.comp A, by rw [hQ, mul_comp, X_comp]⟩

omit [Finite K] in
private lemma comp_right_cancel {A P Q : K[X]} (hAdeg : 1 ≤ A.natDegree)
    (h : P.comp A = Q.comp A) : P = Q := by
  have hsub : (P - Q).comp A = 0 := by rw [sub_comp, h, sub_self]
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  rcases Nat.eq_zero_or_pos (P - Q).natDegree with h0 | hpos
  · obtain ⟨r, hr⟩ := natDegree_eq_zero.mp h0
    have hr0 : r ≠ 0 := fun hrz ↦ hdiff (hr.symm.trans (hrz ▸ C_0))
    rw [← hr, C_comp] at hsub; exact hr0 (C_eq_zero.mp hsub)
  · have hdeg := (natDegree_comp (p := P - Q) (q := A)).symm.trans (by rw [hsub, natDegree_zero])
    have := Nat.mul_pos hpos hAdeg; omega

private lemma intCast_pow_ringChar (r : ℤ) : (r : K) ^ ringChar K = (r : K) := by
  have hp : (ringChar K).Prime := CharP.prime_ringChar K
  have _ : Fact (ringChar K).Prime := ⟨hp⟩
  have _ : CharP K (ringChar K) := ringChar.charP K
  have hnat : ∀ k : ℕ, (k : K) ^ ringChar K = (k : K) := fun k ↦ by
    induction k with
    | zero => simp [hp.ne_zero]
    | succ k ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
  induction r using Int.induction_on with
  | zero => simp [hp.ne_zero]
  | succ k _ => exact_mod_cast hnat (k + 1)
  | pred k ih => rw [Int.cast_sub, Int.cast_one, sub_pow_char, one_pow, ih]

private lemma intCast_pow_ringChar_pow (r : ℤ) (i : ℕ) :
    (r : K) ^ ringChar K ^ i = (r : K) := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_mul, ih, intCast_pow_ringChar]

private lemma comm_of_qLinearized_primeField {A B : K[X]}
    (hA : IsAdditivePoly K A) (hB : B.IsQLinearized (Nat.card K))
    (hB_pf : ∀ i : ℕ, B.coeff i ∈ Set.range ((↑) : ℤ → K)) :
    A.comp B = B.comp A := by
  have _ : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  have hB_add : IsAdditivePoly K B := IsAdditivePoly.of_isQLinearized_natCard hB
  conv_lhs => rw [A.as_sum_support_C_mul_X_pow, B.as_sum_support_C_mul_X_pow]
  conv_rhs => rw [B.as_sum_support_C_mul_X_pow, A.as_sum_support_C_mul_X_pow]
  rw [sum_comp, sum_comp]
  have hsum {P Q : K[X]} (hP : IsAdditivePoly K P) :
      (∑ u ∈ P.support, (Polynomial.C (P.coeff u) * X ^ u).comp
        (∑ v ∈ Q.support, Polynomial.C (Q.coeff v) * X ^ v)) =
      ∑ u ∈ P.support, ∑ v ∈ Q.support,
        (Polynomial.C (P.coeff u) * X ^ u).comp (Polynomial.C (Q.coeff v) * X ^ v) :=
    Finset.sum_congr rfl fun u hu ↦ by
      obtain ⟨i, hi⟩ := hP u (mem_support_iff.mp hu)
      have hu_add : IsAdditivePoly K (Polynomial.C (P.coeff u) * X ^ u) := by
        nth_rw 2 [hi]; exact IsAdditivePoly.C_mul_X_pow K (P.coeff u) i
      exact hu_add.comp_sum _ _
  rw [hsum hA, hsum hB_add, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, hi⟩ := hA n (mem_support_iff.mp hn)
  obtain ⟨j, hj⟩ := hB m (mem_support_iff.mp hm)
  obtain ⟨r, hr⟩ := hB_pf m
  have hbm : B.coeff m ^ n = B.coeff m := by
    rw [hi, ← hr, intCast_pow_ringChar_pow]
  have han : A.coeff n ^ m = A.coeff n := by
    let _ := Fintype.ofFinite K; rw [hj, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_pow j (A.coeff n)
  rw [mul_comp, C_comp, pow_comp, X_comp, mul_comp, C_comp, pow_comp, X_comp,
    mul_pow, ← C_pow, ← pow_mul, mul_pow, ← C_pow, ← pow_mul, hbm, han,
    ← mul_assoc (Polynomial.C (A.coeff n)), ← C_mul,
    ← mul_assoc (Polynomial.C (B.coeff m)), ← C_mul,
    mul_comm (A.coeff n) (B.coeff m), mul_comm m n]

/-- If $B = C \circ A$ with $A$ nonzero additive, $B$ $|K|$-linearized, and coefficients of $B$ in
$\mathbb{F}_p$, then $A \circ C = B$. -/
theorem comp_comm_of_qLinearized_primeField {A B C : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) (hB : B.IsQLinearized (Nat.card K))
    (hB_pf : ∀ i : ℕ, B.coeff i ∈ Set.range ((↑) : ℤ → K))
    (hBC : B = C.comp A) : A.comp C = B := by
  have hAB := comm_of_qLinearized_primeField hA hB hB_pf
  apply comp_right_cancel (hA.natDegree_pos hA0); rw [comp_assoc, ← hBC, hAB, hBC]

/-- If additionally $A = A_0^{(k)}$ for $k \ge 1$ and $A_0$ additive, then
$A_0 \circ C = C \circ A_0$. -/
theorem iterate_comp_comm_of_qLinearized_primeField
    {A A₀ B C : K[X]} (hA₀ : IsAdditivePoly K A₀) {k : ℕ} (hk : 1 ≤ k)
    (hAA₀ : A = A₀.polyIterate k) (hA0 : A ≠ 0) (hB : B.IsQLinearized (Nat.card K))
    (hB_pf : ∀ i : ℕ, B.coeff i ∈ Set.range ((↑) : ℤ → K))
    (hBC : B = C.comp A) : A₀.comp C = C.comp A₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hA : IsAdditivePoly K A := hAA₀ ▸ hA₀.polyIterate (m + 1)
  have hA₀B := comm_of_qLinearized_primeField hA₀ hB hB_pf
  have hcommA : A.comp A₀ = A₀.comp A := by
    rw [hAA₀, ← polyIterate_succ_right, polyIterate_succ]
  have hcomp : (A₀.comp C).comp A = (C.comp A₀).comp A := by
    rw [comp_assoc, ← hBC, hA₀B, hBC, comp_assoc, hcommA, ← comp_assoc]
  exact comp_right_cancel (hA.natDegree_pos hA0) hcomp

/-- Additivity of Ore's $q$-linearized lift $\mathcal{L}_q$. -/
theorem qLinearizedMap_add {R : Type*} [Semiring R] (q : ℕ) (f g : R[X]) :
    qLinearizedMap R q (f + g) = qLinearizedMap R q f + qLinearizedMap R q g :=
  map_add (qLinearizedMap R q) f g

/-- Multiplicativity: $\mathcal{L}_{|K|}(f g) = \mathcal{L}_{|K|}(f) \circ \mathcal{L}_{|K|}(g)$. -/
theorem qLinearizedMap_mul (f g : K[X]) :
    qLinearizedMap K (Nat.card K) (f * g) =
      (qLinearizedMap K (Nat.card K) f).comp (qLinearizedMap K (Nat.card K) g) :=
  (qLinearizedMap_comp f g).symm

/-- Iteration corresponds to exponentiation:
$(\mathcal{L}_{|K|}(f))^{(n)} = \mathcal{L}_{|K|}(f^n)$. -/
theorem polyIterate_qLinearizedMap (f : K[X]) (n : ℕ) :
    (qLinearizedMap K (Nat.card K) f).polyIterate n = qLinearizedMap K (Nat.card K) (f ^ n) := by
  induction n with
  | zero => simp [polyIterate_zero]
  | succ n ih => rw [polyIterate_succ, ih, qLinearizedMap_comp, pow_succ']

/-- Evaluation of Ore's $q$-linearized lift on a constant polynomial `C c`. -/
theorem qLinearizedMap_C {R : Type*} [Semiring R] (q : ℕ) (c : R) :
    qLinearizedMap R q (Polynomial.C c) = Polynomial.C c * X := Polynomial.qLinearizedMap_C q c

variable (K) in
/-- The Frobenius difference polynomial $\mathcal{S}_{s, r}(X) = X^{|K|^{s+r}} - X^{|K|^r}$. -/
noncomputable def frobeniusDiffPoly (s r : ℕ) : K[X] :=
  X ^ (Nat.card K ^ (s + r)) - X ^ (Nat.card K ^ r)

omit [Finite K] in
/-- Definitional unfolding of `frobeniusDiffPoly`. -/
theorem frobeniusDiffPoly_def (s r : ℕ) :
    frobeniusDiffPoly K s r = X ^ (Nat.card K ^ (s + r)) - X ^ (Nat.card K ^ r) := rfl

/-- `frobeniusDiffPoly K s r` equals `(frobeniusDiffPoly K s 0) ^ (Nat.card K ^ r)`. -/
theorem frobeniusDiffPoly_eq_pow (s r : ℕ) :
    frobeniusDiffPoly K s r = (frobeniusDiffPoly K s 0) ^ (Nat.card K ^ r) := by
  have _ : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  let _ := Fintype.ofFinite K
  obtain ⟨e, _, hcard⟩ := FiniteField.card K (ringChar K)
  rw [← Nat.card_eq_fintype_card] at hcard
  have hqr : Nat.card K ^ r = ringChar K ^ ((e : ℕ) * r) := by rw [hcard, ← pow_mul]
  rw [frobeniusDiffPoly_def, frobeniusDiffPoly_def, add_zero, pow_zero, pow_one, hqr,
    sub_pow_char_pow, ← pow_mul, ← hqr, ← pow_add]

/-- For $1 \le s$, `frobeniusDiffPoly K s r` is nonzero. -/
theorem frobeniusDiffPoly_ne_zero {s : ℕ} (hs : 1 ≤ s) (r : ℕ) : frobeniusDiffPoly K s r ≠ 0 := by
  intro h0
  have hlt : Nat.card K ^ r < Nat.card K ^ (s + r) :=
    Nat.pow_lt_pow_right Finite.one_lt_card (by omega)
  have hc := congrArg (fun P : K[X] ↦ P.coeff (Nat.card K ^ (s + r))) h0
  simp [frobeniusDiffPoly_def, hlt.ne'] at hc

omit [Finite K] in
/-- Expressing $\mathcal{S}_{s, r}$ as the $|K|$-linearized associate of $X^{s+r} - X^r$. -/
theorem frobeniusDiffPoly_eq_qLinearizedMap (s r : ℕ) :
    frobeniusDiffPoly K s r = qLinearizedMap K (Nat.card K) (X ^ (s + r) - X ^ r) := by
  rw [frobeniusDiffPoly_def, map_sub, qLinearizedMap_X_pow, qLinearizedMap_X_pow]

omit [Finite K] in
/-- `frobeniusDiffPoly K s r` is $|K|$-linearized. -/
theorem isQLinearized_frobeniusDiffPoly (s r : ℕ) :
    (frobeniusDiffPoly K s r).IsQLinearized (Nat.card K) := by
  rw [frobeniusDiffPoly_eq_qLinearizedMap]; exact isQLinearized_qLinearizedMap _ _

/-- `frobeniusDiffPoly K s r` is additive. -/
theorem isAdditivePoly_frobeniusDiffPoly (s r : ℕ) :
    IsAdditivePoly K (frobeniusDiffPoly K s r) :=
  IsAdditivePoly.of_isQLinearized_natCard (isQLinearized_frobeniusDiffPoly s r)

omit [Finite K] in
/-- All coefficients of `frobeniusDiffPoly K s r` lie in the prime subfield $\mathbb{F}_p$. -/
theorem coeff_frobeniusDiffPoly_mem_primeField (s r i : ℕ) :
    (frobeniusDiffPoly K s r).coeff i ∈ Set.range ((↑) : ℤ → K) := by
  rw [frobeniusDiffPoly_def, coeff_sub, coeff_X_pow, coeff_X_pow]
  split_ifs <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨-1, by simp⟩; exact ⟨0, by simp⟩]

/-- Iterating $\mathcal{S}_{s, r}$ by $\mathrm{ringChar}(K)^i$ yields
$\mathcal{S}_{s \cdot \mathrm{ringChar}(K)^i, r \cdot \mathrm{ringChar}(K)^i}$. -/
theorem polyIterate_frobeniusDiffPoly_pow_char (s r i : ℕ) :
    (frobeniusDiffPoly K s r).polyIterate (ringChar K ^ i) =
      frobeniusDiffPoly K (s * ringChar K ^ i) (r * ringChar K ^ i) := by
  have _ : Fact (ringChar K).Prime := ⟨CharP.prime_ringChar K⟩
  rw [frobeniusDiffPoly_eq_qLinearizedMap, polyIterate_qLinearizedMap, sub_pow_char_pow,
    ← pow_mul, ← pow_mul, add_mul, ← frobeniusDiffPoly_eq_qLinearizedMap]

private lemma splits_frobeniusDiffPoly_zero {j : ℕ} (hj : 1 ≤ j) :
    ((frobeniusDiffPoly K j 0).map (algebraMap K (extField K j))).Splits := by
  have _ : Finite (extField K j) := finite_extField K hj
  let _ := Fintype.ofFinite (extField K j)
  have hcard : Fintype.card (extField K j) = Nat.card K ^ j := by
    rw [← Nat.card_eq_fintype_card, natCard_extField K hj]
  rw [frobeniusDiffPoly_def, add_zero, pow_zero, pow_one, ← hcard]
  exact (FiniteField.isSplittingField_sub (extField K j) K).splits

private lemma additive_dvd_frobeniusDiffPoly_of_separable {A : K[X]}
    (hsep : A.Separable) {j : ℕ} (hj : 1 ≤ j)
    (hsp : (A.map (algebraMap K (extField K j))).Splits) :
    A ∣ frobeniusDiffPoly K j 0 := by
  classical
  let φ := algebraMap K (extField K j)
  rw [← Polynomial.map_dvd_map' φ,
    hsp.dvd_iff_roots_le_roots (map_ne_zero hsep.ne_zero)
      (map_ne_zero (frobeniusDiffPoly_ne_zero hj 0)),
    Multiset.le_iff_subset (nodup_roots hsep.map)]
  intro x _
  have hxpow : x ^ Nat.card K ^ j = x :=
    Subtype.ext (by simpa [SubmonoidClass.coe_pow] using mem_extField.mp x.2)
  rw [mem_roots (map_ne_zero (frobeniusDiffPoly_ne_zero hj 0)), IsRoot.def, eval_map_algebraMap]
  simp [frobeniusDiffPoly_def, hxpow]

/-- **Splitting equivalence for additive polynomials**: for nonzero additive $A$ and $j \ge 1$,
splitting over `extField K j`, dividing some $\mathcal{S}_{j,r}$, and
$B \circ A = \mathcal{S}_{j,r}$ for additive $B$ are equivalent. -/
theorem splits_extField_tfae_frobeniusDiffPoly {A : K[X]}
    (hA : IsAdditivePoly K A) (hA0 : A ≠ 0) {j : ℕ} (hj : 1 ≤ j) :
    List.TFAE
      [ (A.map (algebraMap K (extField K j))).Splits,
        ∃ r : ℕ, A ∣ frobeniusDiffPoly K j r,
        ∃ (r : ℕ) (B : K[X]), IsAdditivePoly K B ∧ B.comp A = frobeniusDiffPoly K j r ] := by
  tfae_have 1 → 2 := by
    intro hsp
    obtain ⟨A₀, h, _, hsep₀, hAeq⟩ := exists_separable_additive_pow_char_pow hA hA0
    have hpow_ne : ringChar K ^ h ≠ 0 := (pow_pos (CharP.prime_ringChar K).pos h).ne'
    have hsp₀ :=
      hsp.of_dvd (map_ne_zero hA0) (Polynomial.map_dvd _ (hAeq ▸ dvd_pow_self A₀ hpow_ne))
    have hA₀_dvd := additive_dvd_frobeniusDiffPoly_of_separable hsep₀ hj hsp₀
    let _ := Fintype.ofFinite K
    obtain ⟨e, _, hcard⟩ := FiniteField.card K (ringChar K)
    rw [← Nat.card_eq_fintype_card] at hcard
    have hle_pow : ringChar K ^ h ≤ Nat.card K ^ h := by
      rw [hcard, ← pow_mul]
      exact Nat.pow_le_pow_right (CharP.prime_ringChar K).pos (Nat.le_mul_of_pos_left h e.pos)
    refine ⟨h, ?_⟩; rw [hAeq, frobeniusDiffPoly_eq_pow]
    exact dvd_trans (pow_dvd_pow A₀ hle_pow) (pow_dvd_pow_of_dvd hA₀_dvd _)
  tfae_have 2 → 3 := by
    rintro ⟨r, hr⟩
    obtain ⟨B, hB, hBeq⟩ :=
      (additive_dvd_iff_exists_comp hA hA0 (isAdditivePoly_frobeniusDiffPoly j r)).mp hr
    exact ⟨r, B, hB, hBeq.symm⟩
  tfae_have 3 → 1 := by
    rintro ⟨r, B, hB, hBeq⟩
    have hdvd := (additive_dvd_iff_exists_comp hA hA0 (hB.comp hA)).mpr ⟨B, hB, rfl⟩
    rw [hBeq] at hdvd
    have hsp_r : ((frobeniusDiffPoly K j r).map (algebraMap K (extField K j))).Splits := by
      rw [frobeniusDiffPoly_eq_pow, Polynomial.map_pow]
      exact (splits_frobeniusDiffPoly_zero hj).pow _
    exact hsp_r.of_dvd (map_ne_zero (frobeniusDiffPoly_ne_zero hj r)) (Polynomial.map_dvd _ hdvd)
  tfae_finish

/-- If a separable additive $A \in K[X]$ splits over `extField K j` ($j \ge 1$), then
$A \mid \mathcal{S}_{j, 0}$. -/
theorem separable_additive_dvd_frobeniusDiffPoly_zero {A : K[X]}
    (hA : IsAdditivePoly K A) (hsep : A.Separable) {j : ℕ} (hj : 1 ≤ j)
    (hsp : (A.map (algebraMap K (extField K j))).Splits) : A ∣ frobeniusDiffPoly K j 0 := by
  obtain ⟨r, hr⟩ := ((splits_extField_tfae_frobeniusDiffPoly hA hsep.ne_zero hj).out 1 2).mp hsp
  rw [frobeniusDiffPoly_eq_pow] at hr
  exact (hsep.squarefree.dvd_pow_iff_dvd (pow_ne_zero r Finite.card_pos.ne')).mp hr

/-- If a separable additive $A \in K[X]$ splits over `extField K j` ($j \ge 1$), then
there exists an additive $B \in K[X]$ with $B \circ A = \mathcal{S}_{j, 0}$. -/
theorem exists_additive_comp_eq_frobeniusDiffPoly_zero_of_separable {A : K[X]}
    (hA : IsAdditivePoly K A) (hsep : A.Separable) {j : ℕ} (hj : 1 ≤ j)
    (hsp : (A.map (algebraMap K (extField K j))).Splits) :
    ∃ B : K[X], IsAdditivePoly K B ∧ B.comp A = frobeniusDiffPoly K j 0 := by
  obtain ⟨B, hB, hBeq⟩ :=
    (additive_dvd_iff_exists_comp hA hsep.ne_zero (isAdditivePoly_frobeniusDiffPoly j 0)).mp
      (separable_additive_dvd_frobeniusDiffPoly_zero hA hsep hj hsp)
  exact ⟨B, hB, hBeq.symm⟩

end LinearizedTools

end Papers.arxiv_2502_19141
