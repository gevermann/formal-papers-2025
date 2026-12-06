module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaresh Mahato, Sampad Das, and Manasi
   Mandal, "A Study of S-primary Ideals in Commutative Semirings", arXiv:2512.24800v1,
   https://arxiv.org/abs/2512.24800v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semimodule.Boolean
public import PaperLib.Algebra.Semiring.BourneQuotient
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Order.Irreducible
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.IsPrimary
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.RingTheory.Ideal.NatInt

/-!
# Core Definitions and Foundational Properties of `S`-Primary Ideals in Semirings

Foundational definitions, definitional/equivalence characterizations, positive/negative witnesses,
and structural propositions for `S`-prime, `S`-`k`-prime, `S`-primary, `S`-`k`-primary,
`S`-`k`-irreducible, `S`-finite, `S`-Noetherian, `S`-stationary, and `S`-(`k`-)maximal ideals in
semirings, formalized from `main.tex` (`arXiv:2512.24800v1`).

## Main declarations

* `IsZerosumfree` (alias for canonical `PaperLib` `IsZeroSumFree`), `isZerosumfree_def`,
  `not_isZerosumfree_int`.
* `IsYoked`, `instIsYokedNat`, `instIsYokedOfRing`, `not_isYoked_polynomial_nat`,
  `isSubtractive_span_singleton_of_isYoked`, `not_isSubtractive_span_one_add_X_polynomial_nat`.
* `IsSPrime`, `IsSKPrime`, `isSPrime_bot_iff_isPrime`, `Ideal.IsPrime.isSPrime`,
  `isSPrime_iff_isPrime_of_isUnit`.
* `IsSPrimary`, `IsSKPrimary`, `IsSPPrimary`, `IsSKPPrimary`,
  `isSPrimary_bot_iff_isPrimary`, `Ideal.IsPrimary.isSPrimary`,
  `isSPrimary_iff_isPrimary_of_isUnit`, `IsSPrime.isSPrimary`, `IsSPPrimary.isSPrime`.
* `IsSKPPrimary.inf`, `isSKPPrimary_finsetInf`, `isSKPPrimary_finsetInf_id`,
  `isSKPPrimary_inf_witness_int`.
* `isSubtractive_radical`, `IsSKPrimary.isSKPrime_radical`.
* `isSubtractive_colon_singleton`, `isSPrimary_iff_exists_colon_isPrimary`,
  `isSKPrimary_iff_exists_colon_isPrimary`.
* `IsSKIrreducible`, `isPrincipal_of_isSubtractive_nat`,
  `not_infIrred_span_twelve_nat`, `isSKIrreducible_powers_two_span_twelve_nat`.
* `IsSFinite`, `IsSNoetherian`, `IsNoetherianRing.to_isSNoetherian`,
  `IsSStationary`, `IsSMaximalIn`, `IsSMaximal`, `IsSKMaximal`.

## Source correspondence

* `arXiv:2512.24800v1` (`main.tex`):
  - Section 1 (lines 57–76): `IsZerosumfree`, `IsYoked`,
    `isSubtractive_span_singleton_of_isYoked`, `not_isSubtractive_span_one_add_X_polynomial_nat`,
    `IsSPrime`, `isSPrime_iff_isPrime_of_isUnit` (line 59), `IsSKPrime`, `IsSPrimary`,
    `isSPrimary_iff_isPrimary_of_isUnit`, `IsSKPrimary`.
  - Section 1.1, Proposition 1.1 (lines 90–107): `IsSPPrimary`, `IsSKPPrimary`,
    `IsSPPrimary.isSPrime`, `IsSKPPrimary.inf`, `isSKPPrimary_finsetInf`,
    `isSKPPrimary_finsetInf_id`.
  - Definition 1.2 & Example 1.3 (lines 108–124): `IsSKIrreducible`,
    `isPrincipal_of_isSubtractive_nat`, `not_infIrred_span_twelve_nat`,
    `isSKIrreducible_powers_two_span_twelve_nat`.
  - Definition 1.4 & Definition 1.7 (lines 134–140, 236–238): `IsSFinite`, `IsSNoetherian`,
    `IsNoetherianRing.to_isSNoetherian`, `IsSStationary`, `IsSMaximalIn`,
    `IsSMaximal`, `IsSKMaximal`.
  - Remark 1.10 (lines 279–281, positive resolution): `isSubtractive_radical`,
    `IsSKPrimary.isSKPrime_radical`.
  - Proposition 3.2 (lines 541–547): `isSubtractive_colon_singleton`,
    `isSPrimary_iff_exists_colon_isPrimary`,
    `isSKPrimary_iff_exists_colon_isPrimary`.

## Formalization notes

* Remark 1.10 (lines 279–281) states that the radical of an `S`-`k`-primary ideal in a commutative
  semiring need not be `S`-`k`-prime; `isSubtractive_radical` and
  `IsSKPrimary.isSKPrime_radical` prove that in any `[CommSemiring R]`, the radical of
  every subtractive ideal is subtractive, so the radical of every `S`-`k`-primary ideal is
  `S`-`k`-prime.
-/

public section

namespace Papers.arxiv_2512_24800

/-! ### Zerosumfree additive monoids -/

section Zerosumfree

/-- Paper spelling `IsZerosumfree` aliased to the canonical `PaperLib` class `IsZeroSumFree`. -/
abbrev IsZerosumfree (R : Type*) [AddZeroClass R] : Prop := _root_.IsZeroSumFree R

/-- Definitional characterization of `IsZerosumfree`. -/
theorem isZerosumfree_def (R : Type*) [AddZeroClass R] :
    IsZerosumfree R ↔ ∀ ⦃a b : R⦄, a + b = 0 → a = 0 ∧ b = 0 :=
  isZeroSumFree_iff R

/-- Negative witness: the integers `ℤ` are not zerosumfree (`1 + (-1) = 0`). -/
theorem not_isZerosumfree_int : ¬ IsZerosumfree ℤ := int_not_isZeroSumFree

end Zerosumfree

/-! ### Yoked additive structures -/

section Yoked

/-- An additive magma `R` is yoked if for any `a, b : R`, there exists `c : R` with either
`a + c = b` or `b + c = a`. -/
class IsYoked (R : Type*) [Add R] : Prop where
  /-- For all `a, b : R`, either `a + c = b` or `b + c = a` for some `c : R`. -/
  add_yoked : ∀ a b : R, (∃ c : R, a + c = b) ∨ (∃ c : R, b + c = a)

/-- Definitional characterization of `IsYoked`. -/
theorem isYoked_def (R : Type*) [Add R] :
    IsYoked R ↔ ∀ a b : R, (∃ c : R, a + c = b) ∨ (∃ c : R, b + c = a) :=
  ⟨fun h ↦ h.add_yoked, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `IsYoked`. -/
theorem isYoked_iff {R : Type*} [Add R] :
    IsYoked R ↔ ∀ a b : R, (∃ c : R, a + c = b) ∨ (∃ c : R, b + c = a) := isYoked_def R

/-- The natural numbers `ℕ` form a yoked additive magma. -/
instance instIsYokedNat : IsYoked ℕ where
  add_yoked a b := by
    rcases le_total a b with hab | hba
    · exact Or.inl ⟨b - a, Nat.add_sub_cancel' hab⟩
    · exact Or.inr ⟨a - b, Nat.add_sub_cancel' hba⟩

/-- Every additive group (in particular every ring) is yoked. -/
instance instIsYokedOfRing (R : Type*) [AddGroup R] : IsYoked R where
  add_yoked a b := Or.inl ⟨-a + b, add_neg_cancel_left a b⟩

/-- Negative witness: `Polynomial ℕ` is not yoked (`X` and `1` are incomparable). -/
theorem not_isYoked_polynomial_nat : ¬ IsYoked (Polynomial ℕ) := by
  intro h
  rcases h.add_yoked Polynomial.X 1 with ⟨c, hc⟩ | ⟨c, hc⟩
  · have h1 := congrArg (fun p : Polynomial ℕ ↦ p.coeff 1) hc
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_one] at h1
    split_ifs at h1 <;> omega
  · have h0 := congrArg (fun p : Polynomial ℕ ↦ p.coeff 0) hc
    simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_zero] at h0
    omega

/-- In an additively cancellative, yoked, zerosumfree commutative semiring, every principal
ideal `Ideal.span {a}` is a `k`-ideal (`IsSubtractive`). -/
theorem isSubtractive_span_singleton_of_isYoked {R : Type*} [CommSemiring R] [IsCancelAdd R]
    [IsZeroSumFree R] [IsYoked R] (a : R) :
    (Ideal.span ({a} : Set R)).IsSubtractive := by
  refine Ideal.isSubtractive_iff.mpr fun x y hxy hy ↦ ?_
  obtain ⟨r₁, hr₁⟩ := Ideal.mem_span_singleton.mp hxy
  obtain ⟨r₂, rfl⟩ := Ideal.mem_span_singleton.mp hy
  rw [Ideal.mem_span_singleton]
  rcases IsYoked.add_yoked r₁ r₂ with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · have hsum : (x + a * c) + a * r₁ = 0 + a * r₁ := by
      calc (x + a * c) + a * r₁ = x + a * (r₁ + c) := by ring
        _ = a * r₁ := hr₁
        _ = 0 + a * r₁ := (zero_add _).symm
    have hx0 : x = 0 := (IsZeroSumFree.eq_zero_of_add_eq_zero (add_right_cancel hsum)).1
    exact ⟨0, by simp [hx0]⟩
  · have hsum : x + a * r₂ = a * c + a * r₂ := by
      calc x + a * r₂ = a * (r₂ + c) := hr₁
        _ = a * c + a * r₂ := by ring
    exact ⟨c, add_right_cancel hsum⟩

/-- Golan's example (`main.tex:67–69`): in `Polynomial ℕ`, the principal ideal
`Ideal.span {1 + Polynomial.X}` is not a `k`-ideal (`IsSubtractive`), since
`(1 + X)^3 = (X^3 + 1) + 3 * X * (1 + X) ∈ ⟨1 + X⟩` and `3 * X * (1 + X) ∈ ⟨1 + X⟩`,
whereas `X^3 + 1 ∉ ⟨1 + X⟩`. -/
theorem not_isSubtractive_span_one_add_X_polynomial_nat :
    ¬ (Ideal.span ({1 + Polynomial.X} : Set (Polynomial ℕ))).IsSubtractive := by
  intro hsub
  have hmem3 : (1 + Polynomial.X : Polynomial ℕ) ^ 3 ∈
      Ideal.span ({1 + Polynomial.X} : Set (Polynomial ℕ)) := by
    rw [pow_succ]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hmem_rem : (3 * Polynomial.X) * (1 + Polynomial.X) ∈
      Ideal.span ({1 + Polynomial.X} : Set (Polynomial ℕ)) :=
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hsplit : (Polynomial.X ^ 3 + 1) + (3 * Polynomial.X) * (1 + Polynomial.X) =
      (1 + Polynomial.X : Polynomial ℕ) ^ 3 := by ring
  have hx3 : (Polynomial.X ^ 3 + 1 : Polynomial ℕ) ∈
      Ideal.span ({1 + Polynomial.X} : Set (Polynomial ℕ)) :=
    hsub.mem_of_add_mem (hsplit ▸ hmem3) hmem_rem
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hx3
  have h0 := congrArg (fun p : Polynomial ℕ ↦ p.coeff 0) hq
  have h1 := congrArg (fun p : Polynomial ℕ ↦ p.coeff 1) hq
  simp only [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one] at h0 h1
  split_ifs at h0 h1 <;> omega

end Yoked

open _root_.Ideal

private lemma disjoint_bot_iff_one_notMem {R : Type*} [Semiring R] {I : Ideal R} :
    Disjoint (I : Set R) (⊥ : Submonoid R) ↔ (1 : R) ∉ I := by
  refine ⟨fun h h1 ↦ Set.disjoint_left.mp h h1 (Submonoid.one_mem ⊥), fun h1 ↦ ?_⟩
  refine Set.disjoint_right.mpr fun x hx ↦ ?_
  rw [SetLike.mem_coe, Submonoid.mem_bot] at hx
  exact hx ▸ h1

/-! ### `S`-prime and `S`-`k`-prime ideals -/

section SPrime

variable {R : Type*} [Semiring R]

/-- An ideal `P` of a semiring `R` is `S`-prime (with respect to `S : Submonoid R`) if `P` is
disjoint from `S` and there exists `s ∈ S` such that `a * b ∈ P → s * a ∈ P ∨ s * b ∈ P`. -/
@[expose] def IsSPrime (P : Ideal R) (S : Submonoid R) : Prop :=
  Disjoint (P : Set R) S ∧ ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P
/-- Definitional expansion of `IsSPrime`. -/
theorem isSPrime_def (P : Ideal R) (S : Submonoid R) : IsSPrime P S =
    (Disjoint (P : Set R) S ∧ ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P) := rfl
/-- Equivalence characterization of `IsSPrime`. -/
@[grind =] theorem isSPrime_iff {P : Ideal R} {S : Submonoid R} : IsSPrime P S ↔
    Disjoint (P : Set R) S ∧ ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ P → s * a ∈ P ∨ s * b ∈ P := Iff.rfl
/-- An `S`-prime ideal is disjoint from `S`. -/
theorem IsSPrime.disjoint {P : Ideal R} {S : Submonoid R} (hP : IsSPrime P S) :
    Disjoint (P : Set R) S := hP.1
/-- Every `S`-prime ideal is proper (`P ≠ ⊤`). -/
theorem IsSPrime.ne_top {P : Ideal R} {S : Submonoid R} (hP : IsSPrime P S) : P ≠ ⊤ :=
  fun h ↦ Set.disjoint_left.mp hP.disjoint (h ▸ Submodule.mem_top) S.one_mem

/-- For `⊥ = {1}`, `S`-primality coincides with ordinary primality. -/
theorem isSPrime_bot_iff_isPrime {P : Ideal R} : IsSPrime P ⊥ ↔ P.IsPrime := by
  rw [isSPrime_iff, isPrime_iff, disjoint_bot_iff_one_notMem, ne_eq, eq_top_iff_one]
  simp only [Submonoid.mem_bot, exists_eq_left, one_mul]
/-- Every prime ideal disjoint from `S` is `S`-prime. -/
theorem IsPrime.isSPrime {P : Ideal R} (hP : P.IsPrime) {S : Submonoid R}
    (hS : Disjoint (P : Set R) S) : IsSPrime P S :=
  ⟨hS, 1, S.one_mem, fun _ _ hab ↦ by simpa only [one_mul] using hP.mem_or_mem hab⟩
/-- When `S` consists solely of units, `S`-primality coincides with ordinary primality. -/
theorem isSPrime_iff_isPrime_of_isUnit {P : Ideal R} {S : Submonoid R} (hS : ∀ s ∈ S, IsUnit s) :
    IsSPrime P S ↔ P.IsPrime := by
  refine ⟨fun hP ↦ isPrime_iff.mpr ⟨hP.ne_top, fun {a b} hab ↦ ?_⟩,
    fun hP ↦ IsPrime.isSPrime hP ?_⟩
  · obtain ⟨_, s, hsS, hmul⟩ := isSPrime_iff.mp hP
    have hsu : IsUnit s := hS s hsS
    rcases hmul hab with hsa | hsb
    · exact Or.inl ((P.unit_mul_mem_iff_mem hsu).mp hsa)
    · exact Or.inr ((P.unit_mul_mem_iff_mem hsu).mp hsb)
  · exact Set.disjoint_left.mpr fun s hsP hsS ↦
      hP.ne_top (P.eq_top_of_isUnit_mem hsP (hS s hsS))
/-- An ideal `P` of a semiring `R` is `S`-`k`-prime if it is subtractive and `S`-prime. -/
@[expose] def IsSKPrime (P : Ideal R) (S : Submonoid R) : Prop := P.IsSubtractive ∧ IsSPrime P S
/-- Definitional expansion of `IsSKPrime`. -/
theorem isSKPrime_def (P : Ideal R) (S : Submonoid R) :
    IsSKPrime P S = (P.IsSubtractive ∧ IsSPrime P S) := rfl
/-- Equivalence characterization of `IsSKPrime`. -/
@[grind =] theorem isSKPrime_iff {P : Ideal R} {S : Submonoid R} :
    IsSKPrime P S ↔ P.IsSubtractive ∧ IsSPrime P S := Iff.rfl
/-- Every `S`-`k`-prime ideal is subtractive. -/
theorem IsSKPrime.isSubtractive {P : Ideal R} {S : Submonoid R} (hP : IsSKPrime P S) :
    P.IsSubtractive := hP.1
/-- Every `S`-`k`-prime ideal is `S`-prime. -/
theorem IsSKPrime.isSPrime {P : Ideal R} {S : Submonoid R} (hP : IsSKPrime P S) :
    IsSPrime P S := hP.2
/-- Every `S`-`k`-prime ideal is disjoint from `S`. -/
theorem IsSKPrime.disjoint {P : Ideal R} {S : Submonoid R} (hP : IsSKPrime P S) :
    Disjoint (P : Set R) S := hP.2.disjoint
end SPrime

section SPrimeRing
variable {R : Type*} [Ring R]
/-- Over a ring, every ideal is subtractive, so `S`-`k`-primality reduces to `S`-primality. -/
theorem isSKPrime_iff_isSPrime {P : Ideal R} {S : Submonoid R} : IsSKPrime P S ↔ IsSPrime P S :=
  ⟨IsSKPrime.isSPrime, fun h ↦ ⟨inferInstance, h⟩⟩
end SPrimeRing

/-! ### `S`-primary, `S`-`k`-primary, and `S`-(`k`-)`P`-primary ideals -/

section SPrimary

variable {R : Type*} [CommSemiring R]

/-- An ideal `A` of a commutative semiring `R` is `S`-primary if `A` is disjoint from `S` and
there exists `s ∈ S` such that `a * b ∈ A → s * a ∈ A ∨ s * b ∈ A.radical`. -/
@[expose] def IsSPrimary (A : Ideal R) (S : Submonoid R) : Prop :=
  Disjoint (A : Set R) S ∧ ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ A → s * a ∈ A ∨ s * b ∈ A.radical
/-- Definitional expansion of `IsSPrimary`. -/
theorem isSPrimary_def (A : Ideal R) (S : Submonoid R) : IsSPrimary A S =
    (Disjoint (A : Set R) S ∧
      ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ A → s * a ∈ A ∨ s * b ∈ A.radical) := rfl
/-- Equivalence characterization of `IsSPrimary`. -/
@[grind =] theorem isSPrimary_iff {A : Ideal R} {S : Submonoid R} : IsSPrimary A S ↔
    Disjoint (A : Set R) S ∧
      ∃ s ∈ S, ∀ ⦃a b : R⦄, a * b ∈ A → s * a ∈ A ∨ s * b ∈ A.radical := Iff.rfl
/-- An `S`-primary ideal is disjoint from `S`. -/
theorem IsSPrimary.disjoint {A : Ideal R} {S : Submonoid R} (hA : IsSPrimary A S) :
    Disjoint (A : Set R) S := hA.1
/-- Every `S`-primary ideal is proper (`A ≠ ⊤`). -/
theorem IsSPrimary.ne_top {A : Ideal R} {S : Submonoid R} (hA : IsSPrimary A S) : A ≠ ⊤ :=
  fun h ↦ Set.disjoint_left.mp hA.disjoint (h ▸ Submodule.mem_top) S.one_mem
/-- For `⊥ = {1}`, `S`-primarity coincides with ordinary primarity. -/
theorem isSPrimary_bot_iff_isPrimary {A : Ideal R} : IsSPrimary A ⊥ ↔ A.IsPrimary := by
  rw [isSPrimary_iff, Ideal.isPrimary_iff, disjoint_bot_iff_one_notMem, ne_eq, eq_top_iff_one]
  simp only [Submonoid.mem_bot, exists_eq_left, one_mul]

/-- Every primary ideal disjoint from `S` is `S`-primary. -/
theorem IsPrimary.isSPrimary {A : Ideal R} (hA : A.IsPrimary) {S : Submonoid R}
    (hS : Disjoint (A : Set R) S) : IsSPrimary A S :=
  ⟨hS, 1, S.one_mem, fun _ _ hab ↦ by
    simpa only [one_mul] using (Ideal.isPrimary_iff.mp hA).2 hab⟩

/-- When `S` consists solely of units, `S`-primarity coincides with ordinary primarity. -/
theorem isSPrimary_iff_isPrimary_of_isUnit {A : Ideal R} {S : Submonoid R}
    (hS : ∀ s ∈ S, IsUnit s) : IsSPrimary A S ↔ A.IsPrimary := by
  refine ⟨fun hA ↦ Ideal.isPrimary_iff.mpr ⟨hA.ne_top, fun {a b} hab ↦ ?_⟩,
    fun hA ↦ IsPrimary.isSPrimary hA ?_⟩
  · obtain ⟨_, s, hsS, hmul⟩ := isSPrimary_iff.mp hA
    have hsu : IsUnit s := hS s hsS
    rcases hmul hab with hsa | hsb
    · exact Or.inl ((A.unit_mul_mem_iff_mem hsu).mp hsa)
    · exact Or.inr ((Ideal.unit_mul_mem_iff_mem A.radical hsu).mp hsb)
  · exact Set.disjoint_left.mpr fun s hsA hsS ↦
      hA.ne_top (A.eq_top_of_isUnit_mem hsA (hS s hsS))

/-- Every `S`-prime ideal of a commutative semiring is `S`-primary. -/
theorem IsSPrime.isSPrimary {P : Ideal R} {S : Submonoid R} (hP : IsSPrime P S) :
    IsSPrimary P S :=
  ⟨hP.1, hP.2.choose, hP.2.choose_spec.1,
    fun _ _ hab ↦ (hP.2.choose_spec.2 hab).imp id fun hb ↦ le_radical hb⟩

/-- An ideal `A` of a commutative semiring `R` is `S`-`k`-primary if it is subtractive and
`S`-primary. -/
@[expose] def IsSKPrimary (A : Ideal R) (S : Submonoid R) : Prop := A.IsSubtractive ∧ IsSPrimary A S
/-- Definitional expansion of `IsSKPrimary`. -/
theorem isSKPrimary_def (A : Ideal R) (S : Submonoid R) :
    IsSKPrimary A S = (A.IsSubtractive ∧ IsSPrimary A S) := rfl
/-- Equivalence characterization of `IsSKPrimary`. -/
@[grind =] theorem isSKPrimary_iff {A : Ideal R} {S : Submonoid R} :
    IsSKPrimary A S ↔ A.IsSubtractive ∧ IsSPrimary A S := Iff.rfl
/-- Every `S`-`k`-primary ideal is subtractive. -/
theorem IsSKPrimary.isSubtractive {A : Ideal R} {S : Submonoid R} (hA : IsSKPrimary A S) :
    A.IsSubtractive := hA.1
/-- Every `S`-`k`-primary ideal is `S`-primary. -/
theorem IsSKPrimary.isSPrimary {A : Ideal R} {S : Submonoid R} (hA : IsSKPrimary A S) :
    IsSPrimary A S := hA.2
/-- Every `S`-`k`-primary ideal is disjoint from `S`. -/
theorem IsSKPrimary.disjoint {A : Ideal R} {S : Submonoid R} (hA : IsSKPrimary A S) :
    Disjoint (A : Set R) S := hA.2.disjoint
/-- Every `S`-`k`-prime ideal of a commutative semiring is `S`-`k`-primary. -/
theorem IsSKPrime.isSKPrimary {P : Ideal R} {S : Submonoid R} (hP : IsSKPrime P S) :
    IsSKPrimary P S := ⟨hP.isSubtractive, hP.isSPrime.isSPrimary⟩

/-- An ideal `A` is `S`-`P`-primary when `A` is `S`-primary and `A.radical = P`. -/
@[expose] def IsSPPrimary (A : Ideal R) (S : Submonoid R) (P : Ideal R) : Prop :=
  IsSPrimary A S ∧ A.radical = P
/-- Definitional expansion of `IsSPPrimary`. -/
theorem isSPPrimary_def (A : Ideal R) (S : Submonoid R) (P : Ideal R) :
    IsSPPrimary A S P = (IsSPrimary A S ∧ A.radical = P) := rfl
/-- Equivalence characterization of `IsSPPrimary`. -/
@[grind =] theorem isSPPrimary_iff {A : Ideal R} {S : Submonoid R} {P : Ideal R} :
    IsSPPrimary A S P ↔ IsSPrimary A S ∧ A.radical = P := Iff.rfl
/-- Every `S`-`P`-primary ideal is `S`-primary. -/
theorem IsSPPrimary.isSPrimary {A : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h : IsSPPrimary A S P) : IsSPrimary A S := h.1
/-- The radical of an `S`-`P`-primary ideal equals `P`. -/
theorem IsSPPrimary.radical_eq {A : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h : IsSPPrimary A S P) : A.radical = P := h.2

private lemma pow_mem_pos_of_disjoint {A : Ideal R} {S : Submonoid R}
    (hdisj : Disjoint (A : Set R) S) {r : R} {n : ℕ} (hr : r ^ n ∈ A) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact False.elim (Set.disjoint_left.mp hdisj (pow_zero r ▸ hr) S.one_mem)
  · exact hn

private lemma mul_pow_mem_of_s_mul_pow {A : Ideal R} {s b : R} {n : ℕ} (hn : 0 < n)
    (hb : s * b ^ n ∈ A) : (s * b) ^ n ∈ A := by
  have hpow : (s * b) ^ n = s ^ (n - 1) * (s * b ^ n) := by
    rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  exact hpow ▸ A.mul_mem_left _ hb

/-- If `A` is `S`-`P`-primary, then `P` is `S`-prime. -/
theorem IsSPPrimary.isSPrime {A : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h : IsSPPrimary A S P) : IsSPrime P S := by
  rcases h with ⟨⟨hdisj, s, hs, hmul⟩, rfl⟩
  refine ⟨?_, s, hs, fun a b hab ↦ ?_⟩
  · refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    obtain ⟨n, hxn⟩ := mem_radical_iff.mp hx
    exact Set.disjoint_left.mp hdisj hxn (S.pow_mem hxS n)
  · obtain ⟨n, hn⟩ := mem_radical_iff.mp hab
    have hn_pos : 0 < n := pow_mem_pos_of_disjoint hdisj hn
    rw [mul_pow] at hn
    rcases hmul hn with ha | hb
    · exact Or.inl (mem_radical_iff.mpr ⟨n, mul_pow_mem_of_s_mul_pow hn_pos ha⟩)
    · obtain ⟨m, hm⟩ := mem_radical_iff.mp hb
      have hm_pos : 0 < m := pow_mem_pos_of_disjoint hdisj hm
      refine Or.inr (mem_radical_iff.mpr ⟨n * m, ?_⟩)
      have hpow : (s * b) ^ (n * m) = s ^ (n * m - m) * (s * b ^ n) ^ m := by
        rw [mul_pow, mul_pow, ← mul_assoc, ← pow_add, ← pow_mul,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left m hn_pos)]
      exact hpow ▸ A.mul_mem_left _ hm

/-- Every `S`-primary ideal `A` is `S`-`A.radical`-primary. -/
theorem IsSPrimary.isSPPrimary_radical {A : Ideal R} {S : Submonoid R} (hA : IsSPrimary A S) :
    IsSPPrimary A S A.radical := ⟨hA, rfl⟩
/-- The radical of any `S`-primary ideal is `S`-prime. -/
theorem IsSPrimary.isSPrime_radical {A : Ideal R} {S : Submonoid R} (hA : IsSPrimary A S) :
    IsSPrime A.radical S := hA.isSPPrimary_radical.isSPrime

/-- An ideal `A` is `S`-`k`-`P`-primary when `A` is `S`-`k`-primary and `A.radical = P`. -/
@[expose] def IsSKPPrimary (A : Ideal R) (S : Submonoid R) (P : Ideal R) : Prop :=
  IsSKPrimary A S ∧ A.radical = P
/-- Definitional expansion of `IsSKPPrimary`. -/
theorem isSKPPrimary_def (A : Ideal R) (S : Submonoid R) (P : Ideal R) :
    IsSKPPrimary A S P = (IsSKPrimary A S ∧ A.radical = P) := rfl
/-- Equivalence characterization of `IsSKPPrimary`. -/
@[grind =] theorem isSKPPrimary_iff {A : Ideal R} {S : Submonoid R} {P : Ideal R} :
    IsSKPPrimary A S P ↔ IsSKPrimary A S ∧ A.radical = P := Iff.rfl
/-- Every `S`-`k`-`P`-primary ideal is `S`-`k`-primary. -/
theorem IsSKPPrimary.isSKPrimary {A : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h : IsSKPPrimary A S P) : IsSKPrimary A S := h.1
/-- Every `S`-`k`-`P`-primary ideal is `S`-`P`-primary. -/
theorem IsSKPPrimary.isSPPrimary {A : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h : IsSKPPrimary A S P) : IsSPPrimary A S P := ⟨h.1.isSPrimary, h.2⟩
/-- Every `S`-`k`-`P`-primary ideal is subtractive. -/
theorem IsSKPPrimary.isSubtractive {A : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h : IsSKPPrimary A S P) : A.IsSubtractive := h.1.isSubtractive
/-- Every `S`-`k`-`P`-primary ideal is `S`-primary. -/
theorem IsSKPPrimary.isSPrimary {A : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h : IsSKPPrimary A S P) : IsSPrimary A S := h.1.isSPrimary
/-- The radical of an `S`-`k`-`P`-primary ideal equals `P`. -/
theorem IsSKPPrimary.radical_eq {A : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h : IsSKPPrimary A S P) : A.radical = P := h.2
/-- If `A` is `S`-`k`-`P`-primary, then `P` is `S`-prime. -/
theorem IsSKPPrimary.isSPrime {A : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h : IsSKPPrimary A S P) : IsSPrime P S := h.isSPPrimary.isSPrime

/-- The intersection of two `S`-`P`-primary ideals is `S`-`P`-primary. -/
theorem IsSPPrimary.inf {A₁ A₂ : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h₁ : IsSPPrimary A₁ S P) (h₂ : IsSPPrimary A₂ S P) : IsSPPrimary (A₁ ⊓ A₂) S P := by
  obtain ⟨⟨hdisj₁, s₁, hs₁, hmul₁⟩, hrad₁⟩ := h₁
  obtain ⟨⟨_, s₂, hs₂, hmul₂⟩, hrad₂⟩ := h₂
  have hrad : (A₁ ⊓ A₂).radical = P := by rw [radical_inf, hrad₁, hrad₂, inf_idem]
  refine ⟨⟨hdisj₁.mono_left (inf_le_left : A₁ ⊓ A₂ ≤ A₁), s₁ * s₂, S.mul_mem hs₁ hs₂, ?_⟩, hrad⟩
  intro a b hab; rw [hrad]
  rcases hmul₁ hab.1 with ha₁ | hb₁
  · rcases hmul₂ hab.2 with ha₂ | hb₂
    · exact Or.inl ⟨(show s₁ * s₂ * a = s₂ * (s₁ * a) by ring) ▸ A₁.mul_mem_left s₂ ha₁,
        (show s₁ * s₂ * a = s₁ * (s₂ * a) by ring) ▸ A₂.mul_mem_left s₁ ha₂⟩
    · rw [hrad₂] at hb₂
      exact Or.inr ((show s₁ * s₂ * b = s₁ * (s₂ * b) by ring) ▸ P.mul_mem_left s₁ hb₂)
  · rw [hrad₁] at hb₁
    exact Or.inr ((show s₁ * s₂ * b = s₂ * (s₁ * b) by ring) ▸ P.mul_mem_left s₂ hb₁)

/-- The intersection of two `S`-`k`-`P`-primary ideals is `S`-`k`-`P`-primary. -/
theorem IsSKPPrimary.inf {A₁ A₂ : Ideal R} {S : Submonoid R} {P : Ideal R}
    (h₁ : IsSKPPrimary A₁ S P) (h₂ : IsSKPPrimary A₂ S P) : IsSKPPrimary (A₁ ⊓ A₂) S P :=
  ⟨⟨@instIsSubtractiveInf R _ A₁ A₂ h₁.isSubtractive h₂.isSubtractive,
    (h₁.isSPPrimary.inf h₂.isSPPrimary).1⟩, (h₁.isSPPrimary.inf h₂.isSPPrimary).2⟩

/-- The `Finset.inf` of any nonempty finite family of `S`-`k`-`P`-primary ideals is
`S`-`k`-`P`-primary. -/
theorem isSKPPrimary_finsetInf {ι : Type*} {s : Finset ι} {f : ι → Ideal R} {S : Submonoid R}
    {P : Ideal R} (hs : s.Nonempty) (hf : ∀ i ∈ s, IsSKPPrimary (f i) S P) :
    IsSKPPrimary (s.inf f) S P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simpa using hf i (Finset.mem_singleton_self i)
    · rw [Finset.inf_insert]
      exact (hf i (Finset.mem_insert_self i s)).inf
        (ih hne fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The `Finset.inf` of any nonempty finite set `t : Finset (Ideal R)` of `S`-`k`-`P`-primary
ideals is `S`-`k`-`P`-primary. -/
theorem isSKPPrimary_finsetInf_id {t : Finset (Ideal R)} {S : Submonoid R} {P : Ideal R}
    (ht : t.Nonempty) (hP : ∀ Q ∈ t, IsSKPPrimary Q S P) :
    IsSKPPrimary (t.inf id) S P :=
  isSKPPrimary_finsetInf ht hP

/-! ### Subtractiveness of radicals and colon characterization -/

/-- In any commutative semiring `R`, the radical `I.radical` of a subtractive ideal `I` is again
subtractive. -/
theorem isSubtractive_radical {I : Ideal R} (hI : I.IsSubtractive) : I.radical.IsSubtractive := by
  refine isSubtractive_iff.mpr fun a b hab hb ↦ ?_
  let mk : R →+* I.BourneQuotient := Ideal.BourneQuotient.mk I
  have hker : RingHom.ker mk = I := Ideal.BourneQuotient.ker_mk_eq_self_iff.mpr hI
  have hmem (x : R) : x ∈ I.radical ↔ ∃ k : ℕ, mk x ^ k = 0 := by
    simp only [mem_radical_iff, ← hker, RingHom.mem_ker, map_pow]
  obtain ⟨m, hm⟩ := (hmem (a + b)).mp hab
  obtain ⟨n, hn⟩ := (hmem b).mp hb
  refine (hmem a).mpr ?_
  rw [map_add] at hm
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨1, by rw [pow_zero] at hm; rw [pow_one, ← mul_one (mk a), hm, mul_zero]⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    let u : I.BourneQuotient := mk a ^ (k + 1)
    let v : I.BourneQuotient :=
      ∑ i ∈ Finset.range (k + 1), mk a ^ i * mk b ^ (k + 1 - i) * ↑((k + 1).choose i)
    have huv : u + v = 0 := by
      have hbin := add_pow (mk a) (mk b) (k + 1)
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
        Nat.cast_one, mul_one, add_comm _ (mk a ^ (k + 1))] at hbin
      exact hbin.symm.trans hm
    have hv_pow : v ^ n = 0 := by
      have hfactor : ∃ q : I.BourneQuotient, v = mk b * q := by
        refine ⟨∑ i ∈ Finset.range (k + 1),
          mk a ^ i * mk b ^ (k - i) * ↑((k + 1).choose i), ?_⟩
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ']; ring
      obtain ⟨q, hq⟩ := hfactor; rw [hq, mul_pow, hn, zero_mul]
    have huv_sq : u ^ 2 = v ^ 2 := calc
      u ^ 2 = u ^ 2 + (u + v) * v := by rw [huv, zero_mul, add_zero]
      _ = u * (u + v) + v ^ 2 := by ring
      _ = v ^ 2 := by rw [huv, mul_zero, zero_add]
    refine ⟨(k + 1) * (2 * n), ?_⟩
    rw [pow_mul]; change u ^ (2 * n) = 0
    rw [pow_mul, huv_sq, ← pow_mul, mul_comm 2 n, pow_mul, hv_pow, zero_pow two_ne_zero]

/-- Typeclass instance propagating subtractiveness from `I` to `I.radical`. -/
scoped instance instIsSubtractiveRadical {I : Ideal R} [hI : I.IsSubtractive] :
    I.radical.IsSubtractive := isSubtractive_radical hI

/-- Over any commutative semiring, the radical of every `S`-`k`-primary ideal is `S`-`k`-prime. -/
theorem IsSKPrimary.isSKPrime_radical {A : Ideal R} {S : Submonoid R} (hA : IsSKPrimary A S) :
    IsSKPrime A.radical S :=
  ⟨isSubtractive_radical hA.isSubtractive, hA.isSPrimary.isSPrime_radical⟩

/-- Over any commutative semiring, if `A` is `S`-`k`-`P`-primary, then `P` is `S`-`k`-prime. -/
theorem IsSKPPrimary.isSKPrime {A P : Ideal R} {S : Submonoid R} (hA : IsSKPPrimary A S P) :
    IsSKPrime P S := hA.radical_eq ▸ hA.isSKPrimary.isSKPrime_radical

end SPrimary

section ColonChar

/-- Dividing a subtractive ideal `I` by a singleton `{s}` produces a subtractive ideal. -/
theorem isSubtractive_colon_singleton {R : Type*} [Semiring R] {I : Ideal R}
    (hI : I.IsSubtractive) (s : R) : (I.colon {s}).IsSubtractive := by
  refine isSubtractive_iff.mpr fun x y hxy hy ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hxy hy ⊢
  exact hI.mem_of_add_mem (add_mul x y s ▸ hxy) hy

variable {R : Type*} [CommSemiring R]

private lemma not_mem_radical_of_disjoint {A : Ideal R} {S : Submonoid R}
    (hdisj : Disjoint (A : Set R) S) {s : R} (hs : s ∈ S) : s ∉ A.radical := fun hrad ↦ by
  obtain ⟨n, hn⟩ := mem_radical_iff.mp hrad
  exact Set.disjoint_left.mp hdisj hn (S.pow_mem hs n)

/-- Over any commutative semiring, an ideal `A` disjoint from `S` is `S`-primary if and only if
there exists `s ∈ S` such that `A.colon {s}` is primary. -/
theorem isSPrimary_iff_exists_colon_isPrimary {A : Ideal R} {S : Submonoid R}
    (hdisj : Disjoint (A : Set R) S) :
    IsSPrimary A S ↔ ∃ s ∈ S, (A.colon {s}).IsPrimary := by
  constructor
  · rintro ⟨_, s, hs, hmul⟩
    refine ⟨s, hs, Ideal.isPrimary_iff.mpr ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩⟩
    · have h1 : (1 : R) ∈ A.colon {s} := htop ▸ Submodule.mem_top
      rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
      exact Set.disjoint_left.mp hdisj h1 hs
    · rw [Submodule.mem_colon_singleton, smul_eq_mul] at hab ⊢
      rcases hmul ((show (s * a) * b = (a * b) * s by ring) ▸ hab) with hsa | hsb
      · exact Or.inl ((show a * s = s * a by ring) ▸
          (hmul ((show a * (s * s) = s * (s * a) by ring) ▸ hsa)).resolve_right
            (not_mem_radical_of_disjoint hdisj (S.mul_mem hs (S.mul_mem hs hs))))
      · obtain ⟨n, hn⟩ := mem_radical_iff.mp hsb
        refine Or.inr (mem_radical_iff.mpr ⟨n, ?_⟩)
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
        exact (hmul ((show b ^ n * s ^ n = (s * b) ^ n by ring) ▸ hn)).resolve_right
          (not_mem_radical_of_disjoint hdisj (S.mul_mem hs (S.pow_mem hs n)))
  · rintro ⟨s, hs, hcol⟩
    refine ⟨hdisj, s, hs, fun a b hab ↦ ?_⟩
    have hab' : a * b ∈ A.colon {s} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact A.mul_mem_left s hab
    rcases (Ideal.isPrimary_iff.mp hcol).2 hab' with ha | hb
    · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at ha; exact Or.inl ha
    · obtain ⟨n, hn⟩ := mem_radical_iff.mp hb
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hn
      have hn_pos : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact False.elim (Set.disjoint_left.mp hdisj (by simpa using hn) hs)
        · exact hpos
      exact Or.inr (mem_radical_iff.mpr ⟨n, mul_pow_mem_of_s_mul_pow hn_pos hn⟩)

/-- Over any commutative semiring, a subtractive ideal `A` disjoint from `S` is `S`-`k`-primary
if and only if there exists `s ∈ S` such that `A.colon {s}` is both primary and subtractive. -/
theorem isSKPrimary_iff_exists_colon_isPrimary {A : Ideal R} {S : Submonoid R}
    (hA : A.IsSubtractive) (hdisj : Disjoint (A : Set R) S) :
    IsSKPrimary A S ↔ ∃ s ∈ S, (A.colon {s}).IsPrimary ∧ (A.colon {s}).IsSubtractive := by
  rw [isSKPrimary_iff, and_iff_right hA, isSPrimary_iff_exists_colon_isPrimary hdisj]
  exact ⟨fun ⟨s, hs, hcol⟩ ↦ ⟨s, hs, hcol, isSubtractive_colon_singleton hA s⟩,
    fun ⟨s, hs, hcol, _⟩ ↦ ⟨s, hs, hcol⟩⟩

end ColonChar

/-! ### `ℤ` witnesses for `S`-prime and `S`-primary ideals -/

section IntWitnesses

private lemma not_dvd_pow_of_isCoprime {a b : ℤ} (hcop : IsCoprime a b) (ha : ¬ IsUnit a)
    (n : ℕ) : ¬ a ∣ b ^ n := fun hdvd ↦
  ha (isUnit_of_dvd_one ((hcop.pow_right (n := n)).dvd_of_dvd_mul_right
    (by simpa only [one_mul] using hdvd)))

private lemma disjoint_span_powers_int {a b : ℤ} (d : ℤ) (hda : d ∣ a) (hd : ¬ IsUnit d)
    (hcop : IsCoprime d b) : Disjoint (span {a} : Set ℤ) (Submonoid.powers b) := by
  refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
  rw [SetLike.mem_coe, mem_span_singleton] at hx
  rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS; obtain ⟨n, rfl⟩ := hxS
  exact not_dvd_pow_of_isCoprime hcop hd n (hda.trans hx)

private lemma not_five_pow_mul_mem_six {n : ℕ}
    (h : (5 : ℤ) ^ n * 2 ∈ span {(6 : ℤ)} ∨ (5 : ℤ) ^ n * 3 ∈ span {(6 : ℤ)}) : False := by
  rcases h with h2 | h3
  · have hcop : IsCoprime (3 : ℤ) 5 := ⟨2, -1, by norm_num⟩
    have := (hcop.pow_right (n := n)).dvd_of_dvd_mul_left
      (dvd_trans ⟨2, by norm_num⟩ (mem_span_singleton.mp h2)); omega
  · have hcop : IsCoprime (2 : ℤ) 5 := ⟨-2, 1, by norm_num⟩
    have := (hcop.pow_right (n := n)).dvd_of_dvd_mul_left
      (dvd_trans ⟨3, by norm_num⟩ (mem_span_singleton.mp h3)); omega

/-- Positive witness: in `ℤ`, `(6)` is `(Submonoid.powers 2)`-prime. -/
theorem isSPrime_powers_two_span_six_int : IsSPrime (span {(6 : ℤ)}) (Submonoid.powers 2) := by
  refine ⟨disjoint_span_powers_int 3 ⟨2, by norm_num⟩ (by rw [Int.isUnit_iff]; norm_num)
    ⟨1, -1, by norm_num⟩, 2, ⟨1, pow_one 2⟩, fun a b hab ↦ ?_⟩
  rw [mem_span_singleton] at hab
  rcases Int.Prime.dvd_mul' (by decide : Nat.Prime 3) (dvd_trans ⟨2, by norm_num⟩ hab) with
    ha | hb
  · obtain ⟨k, rfl⟩ := ha; exact Or.inl (mem_span_singleton.mpr ⟨k, by ring⟩)
  · obtain ⟨k, rfl⟩ := hb; exact Or.inr (mem_span_singleton.mpr ⟨k, by ring⟩)

/-- Positive witness: in `ℤ`, `(6)` is `(Submonoid.powers 2)`-`k`-prime. -/
theorem isSKPrime_powers_two_span_six_int : IsSKPrime (span {(6 : ℤ)}) (Submonoid.powers 2) :=
  isSKPrime_iff_isSPrime.mpr isSPrime_powers_two_span_six_int

/-- Negative witness: in `ℤ`, `(6)` is not `(Submonoid.powers 5)`-prime. -/
theorem not_isSPrime_powers_five_span_six_int :
    ¬ IsSPrime (span {(6 : ℤ)}) (Submonoid.powers 5) := by
  rintro ⟨_, s, hs, hs_mul⟩
  rw [Submonoid.mem_powers_iff] at hs; obtain ⟨n, rfl⟩ := hs
  exact not_five_pow_mul_mem_six
    (hs_mul (mem_span_singleton.mpr ⟨1, by norm_num⟩ : (2 : ℤ) * 3 ∈ span {(6 : ℤ)}))

/-- Positive witness: in `ℤ`, `(12)` is `(Submonoid.powers 2)`-primary. -/
theorem isSPrimary_powers_two_span_twelve_int :
    IsSPrimary (span {(12 : ℤ)}) (Submonoid.powers 2) := by
  refine IsSPrime.isSPrimary
    ⟨disjoint_span_powers_int 3 ⟨4, by norm_num⟩ (by rw [Int.isUnit_iff]; norm_num)
      ⟨1, -1, by norm_num⟩, 4, ⟨2, by norm_num⟩, fun a b hab ↦ ?_⟩
  rw [mem_span_singleton] at hab
  rcases Int.Prime.dvd_mul' (by decide : Nat.Prime 3) (dvd_trans ⟨4, by norm_num⟩ hab) with
    ha | hb
  · obtain ⟨k, rfl⟩ := ha; exact Or.inl (mem_span_singleton.mpr ⟨k, by ring⟩)
  · obtain ⟨k, rfl⟩ := hb; exact Or.inr (mem_span_singleton.mpr ⟨k, by ring⟩)

/-- Positive witness: in `ℤ`, `(12)` is `(Submonoid.powers 2)`-`k`-primary. -/
theorem isSKPrimary_powers_two_span_twelve_int :
    IsSKPrimary (span {(12 : ℤ)}) (Submonoid.powers 2) :=
  ⟨inferInstance, isSPrimary_powers_two_span_twelve_int⟩

/-- Negative witness: in `ℤ`, `(6)` is not `(Submonoid.powers 5)`-primary. -/
theorem not_isSPrimary_powers_five_span_six_int :
    ¬ IsSPrimary (span {(6 : ℤ)}) (Submonoid.powers 5) := by
  rintro ⟨_, s, hs, hs_mul⟩
  rw [Submonoid.mem_powers_iff] at hs; obtain ⟨n, rfl⟩ := hs
  rcases hs_mul (mem_span_singleton.mpr ⟨1, by norm_num⟩ : (2 : ℤ) * 3 ∈ span {(6 : ℤ)}) with
    h2 | h3
  · exact not_five_pow_mul_mem_six (Or.inl h2)
  · obtain ⟨m, hm⟩ := mem_radical_iff.mp h3
    have hcop5 : IsCoprime (2 : ℤ) 5 := ⟨-2, 1, by norm_num⟩
    have hcop3 : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
    exact not_dvd_pow_of_isCoprime (hcop5.pow_right.mul_right hcop3)
      (by rw [Int.isUnit_iff]; norm_num) m
      (dvd_trans (⟨3, by norm_num⟩ : (2 : ℤ) ∣ 6) (mem_span_singleton.mp hm))
/-- Negative witness: in `ℤ`, `(6)` is not `(Submonoid.powers 5)`-`k`-primary. -/
theorem not_isSKPrimary_powers_five_span_six_int :
    ¬ IsSKPrimary (span {(6 : ℤ)}) (Submonoid.powers 5) :=
  fun h ↦ not_isSPrimary_powers_five_span_six_int h.isSPrimary

/-- Positive non-vacuity witness on `ℤ`: `span {12}` and `span {36}` are distinct
`(Submonoid.powers 2)`-`k`-`span {6}`-primary ideals, and their intersection is
`(Submonoid.powers 2)`-`k`-`span {6}`-primary. -/
theorem isSKPPrimary_inf_witness_int :
    let S := Submonoid.powers (2 : ℤ)
    let P : Ideal ℤ := span {(6 : ℤ)}
    let A₁ : Ideal ℤ := span {(12 : ℤ)}
    let A₂ : Ideal ℤ := span {(36 : ℤ)}
    A₁ ≠ A₂ ∧ IsSKPPrimary A₁ S P ∧ IsSKPPrimary A₂ S P ∧ IsSKPPrimary (A₁ ⊓ A₂) S P := by
  intro S P A₁ A₂
  have h2p : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hdvd6 : ∀ x : ℤ, (2 : ℤ) ∣ x → (3 : ℤ) ∣ x → (6 : ℤ) ∣ x := by
    rintro x ⟨a, rfl⟩ ⟨b, hb⟩
    have h3a : (3 : ℤ) ∣ a :=
      (h3p.dvd_mul.mp (⟨b, hb⟩ : (3 : ℤ) ∣ 2 * a)).resolve_left (by decide)
    obtain ⟨c, rfl⟩ := h3a
    exact ⟨c, by ring⟩
  have hne : A₁ ≠ A₂ := fun h ↦ by
    dsimp only [A₁, A₂] at h
    obtain ⟨k, hk⟩ := mem_span_singleton.mp (h ▸ mem_span_singleton_self (12 : ℤ))
    omega
  have hrad12 : A₁.radical = P := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨n, hn⟩ := mem_radical_iff.mp hx
      rw [mem_span_singleton] at hn ⊢
      exact hdvd6 x (h2p.dvd_of_dvd_pow (dvd_trans ⟨6, by norm_num⟩ hn))
        (h3p.dvd_of_dvd_pow (dvd_trans ⟨4, by norm_num⟩ hn))
    · dsimp only [P]
      exact (span_singleton_le_iff_mem _).mpr
        (mem_radical_iff.mpr ⟨2, mem_span_singleton.mpr ⟨3, by norm_num⟩⟩)
  have h36_prim : IsSKPrimary A₂ S := by
    refine ⟨inferInstance,
      disjoint_span_powers_int 3 ⟨12, by norm_num⟩ (by rw [Int.isUnit_iff]; norm_num)
        ⟨1, -1, by norm_num⟩,
      4, ⟨2, by norm_num⟩, fun a b hab ↦ ?_⟩
    rw [mem_span_singleton] at hab
    have h9 : (9 : ℤ) ∣ a * b := dvd_trans ⟨4, by norm_num⟩ hab
    by_cases h3b : (3 : ℤ) ∣ b
    · obtain ⟨k, rfl⟩ := h3b
      exact Or.inr (mem_radical_iff.mpr ⟨2, mem_span_singleton.mpr ⟨4 * k ^ 2, by ring⟩⟩)
    · have h3a : (3 : ℤ) ∣ a := (h3p.dvd_mul.mp (dvd_trans ⟨3, by norm_num⟩ h9)).resolve_right h3b
      obtain ⟨k, rfl⟩ := h3a
      have h3k : (3 : ℤ) ∣ k := (h3p.dvd_mul.mp
        ((mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp
          (by calc (3 : ℤ) * 3 = 9 := by norm_num
            _ ∣ (3 * k) * b := h9
            _ = 3 * (k * b) := by ring))).resolve_right h3b
      obtain ⟨m, rfl⟩ := h3k
      exact Or.inl (mem_span_singleton.mpr ⟨m, by ring⟩)
  have hrad36 : A₂.radical = P := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨n, hn⟩ := mem_radical_iff.mp hx
      rw [mem_span_singleton] at hn ⊢
      exact hdvd6 x (h2p.dvd_of_dvd_pow (dvd_trans ⟨18, by norm_num⟩ hn))
        (h3p.dvd_of_dvd_pow (dvd_trans ⟨12, by norm_num⟩ hn))
    · dsimp only [P]
      exact (span_singleton_le_iff_mem _).mpr
        (mem_radical_iff.mpr ⟨2, mem_span_singleton.mpr ⟨1, by norm_num⟩⟩)
  have h1 : IsSKPPrimary A₁ S P := ⟨isSKPrimary_powers_two_span_twelve_int, hrad12⟩
  have h2 : IsSKPPrimary A₂ S P := ⟨h36_prim, hrad36⟩
  exact ⟨hne, h1, h2, h1.inf h2⟩

end IntWitnesses

/-! ### `S`-`k`-irreducible ideals and `ℕ` example -/

section SKIrreducible

variable {R : Type*} [Semiring R]

/-- A subtractive ideal `A` disjoint from `S` is `S`-`k`-irreducible if whenever `I, J` are
subtractive ideals and `s ∈ S` satisfies `∀ x ∈ I ⊓ J, s * x ∈ A` and `A ≤ I ⊓ J`, there exists
`s' ∈ S` such that `(∀ x ∈ I, (s * s') * x ∈ A) ∨ (∀ x ∈ J, (s * s') * x ∈ A)`. -/
@[expose] def IsSKIrreducible (A : Ideal R) (S : Submonoid R) : Prop :=
  A.IsSubtractive ∧ Disjoint (A : Set R) S ∧
    ∀ ⦃I J : Ideal R⦄, I.IsSubtractive → J.IsSubtractive →
      ∀ ⦃s : R⦄, s ∈ S → (∀ x ∈ I ⊓ J, s * x ∈ A) → A ≤ I ⊓ J →
        ∃ s' ∈ S, (∀ x ∈ I, (s * s') * x ∈ A) ∨ (∀ x ∈ J, (s * s') * x ∈ A)
/-- Definitional expansion of `IsSKIrreducible`. -/
theorem isSKIrreducible_def (A : Ideal R) (S : Submonoid R) : IsSKIrreducible A S =
    (A.IsSubtractive ∧ Disjoint (A : Set R) S ∧
      ∀ ⦃I J : Ideal R⦄, I.IsSubtractive → J.IsSubtractive →
        ∀ ⦃s : R⦄, s ∈ S → (∀ x ∈ I ⊓ J, s * x ∈ A) → A ≤ I ⊓ J →
          ∃ s' ∈ S, (∀ x ∈ I, (s * s') * x ∈ A) ∨ (∀ x ∈ J, (s * s') * x ∈ A)) := rfl
/-- Equivalence characterization of `IsSKIrreducible`. -/
@[grind =] theorem isSKIrreducible_iff {A : Ideal R} {S : Submonoid R} :
    IsSKIrreducible A S ↔ A.IsSubtractive ∧ Disjoint (A : Set R) S ∧
      ∀ ⦃I J : Ideal R⦄, I.IsSubtractive → J.IsSubtractive →
        ∀ ⦃s : R⦄, s ∈ S → (∀ x ∈ I ⊓ J, s * x ∈ A) → A ≤ I ⊓ J →
          ∃ s' ∈ S, (∀ x ∈ I, (s * s') * x ∈ A) ∨ (∀ x ∈ J, (s * s') * x ∈ A) := Iff.rfl
/-- Every `S`-`k`-irreducible ideal is subtractive. -/
theorem IsSKIrreducible.isSubtractive {A : Ideal R} {S : Submonoid R}
    (hA : IsSKIrreducible A S) : A.IsSubtractive := hA.1
/-- Every `S`-`k`-irreducible ideal is disjoint from `S`. -/
theorem IsSKIrreducible.disjoint {A : Ideal R} {S : Submonoid R}
    (hA : IsSKIrreducible A S) : Disjoint (A : Set R) S := hA.2.1

end SKIrreducible

section NatExample

/-- Every subtractive ideal of `ℕ` is principal. -/
theorem isPrincipal_of_isSubtractive_nat {I : Ideal ℕ} (hI : I.IsSubtractive) : I.IsPrincipal := by
  classical
  by_cases hbot : I = ⊥
  · subst hbot; exact inferInstance
  · have hne : ∃ n : ℕ, n ∈ I ∧ 0 < n := by
      obtain ⟨n, hnI, hnbot⟩ := IsConcreteLE.not_le_iff_exists.mp fun h ↦ hbot (le_bot_iff.mp h)
      rw [Submodule.mem_bot] at hnbot; exact ⟨n, hnI, Nat.pos_of_ne_zero hnbot⟩
    let d := Nat.find hne
    have ⟨hdI, hdpos⟩ := Nat.find_spec hne
    refine ⟨⟨d, le_antisymm (fun n hn ↦ ?_) ((span_singleton_le_iff_mem I).mpr hdI)⟩⟩
    have hrem : n % d ∈ I := hI.mem_of_add_mem
      (by rw [Nat.mod_add_div]; exact hn) (I.mul_mem_right (n / d) hdI)
    exact mem_span_singleton.mpr (Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_not_pos
      (Nat.find_min hne (Nat.mod_lt n hdpos) ∘ And.intro hrem)))
/-- In `ℕ`, `Ideal.span {12}` is not inf-irreducible. -/
theorem not_infIrred_span_twelve_nat : ¬ InfIrred (Ideal.span {(12 : ℕ)}) := by
  intro h
  have hinf : Ideal.span {(4 : ℕ)} ⊓ Ideal.span {(3 : ℕ)} = Ideal.span {(12 : ℕ)} := by
    ext x; simp only [Submodule.mem_inf, mem_span_singleton]; omega
  rcases h.2 hinf with h4 | h3
  · have hmem : (4 : ℕ) ∈ Ideal.span {(12 : ℕ)} := h4 ▸ mem_span_singleton_self 4
    rw [mem_span_singleton] at hmem; omega
  · have hmem : (3 : ℕ) ∈ Ideal.span {(12 : ℕ)} := h3 ▸ mem_span_singleton_self 3
    rw [mem_span_singleton] at hmem; omega
/-- Positive witness on `ℕ`: `Ideal.span {12}` is `(Submonoid.powers 2)`-`k`-irreducible. -/
theorem isSKIrreducible_powers_two_span_twelve_nat :
    IsSKIrreducible (Ideal.span {(12 : ℕ)}) (Submonoid.powers 2) := by
  refine ⟨inferInstance, Set.disjoint_left.mpr fun x hx hxS ↦ ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_span_singleton] at hx
    rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS; obtain ⟨n, rfl⟩ := hxS
    have := (by decide : Nat.Prime 3).dvd_of_dvd_pow (dvd_trans ⟨4, by norm_num⟩ hx); omega
  · intro I J hI hJ s hs hmul _
    rw [Submonoid.mem_powers_iff] at hs; obtain ⟨n, rfl⟩ := hs
    obtain ⟨a, rfl⟩ := (isPrincipal_of_isSubtractive_nat hI).principal
    obtain ⟨b, rfl⟩ := (isPrincipal_of_isSubtractive_nat hJ).principal
    have hlcm12 : 12 ∣ 2 ^ n * Nat.lcm a b := mem_span_singleton.mp (hmul _
      ⟨mem_span_singleton.mpr (Nat.dvd_lcm_left a b),
       mem_span_singleton.mpr (Nat.dvd_lcm_right a b)⟩)
    have h3not : ¬ 3 ∣ 2 ^ n := fun h ↦ by
      have := (by decide : Nat.Prime 3).dvd_of_dvd_pow h; omega
    have h3ab : 3 ∣ a * b := (((by decide : Nat.Prime 3).dvd_mul.mp
      (dvd_trans ⟨4, by norm_num⟩ hlcm12)).resolve_left h3not).trans (Nat.lcm_dvd_mul a b)
    have hstep (c : ℕ) (hc : 3 ∣ c) : ∀ x ∈ Ideal.span {c}, 2 ^ n * 4 * x ∈ Ideal.span {12} := by
      intro x hx; rw [mem_span_singleton] at hx ⊢
      obtain ⟨k, rfl⟩ := hc.trans hx; exact ⟨2 ^ n * k, by ring⟩
    refine ⟨4, ⟨2, by norm_num⟩, ?_⟩
    exact ((by decide : Nat.Prime 3).dvd_mul.mp h3ab).imp (hstep a) (hstep b)
/-- Negative witness on `ℕ`: `Ideal.span {12}` is not `(Submonoid.powers 5)`-`k`-irreducible. -/
theorem not_isSKIrreducible_powers_five_span_twelve_nat :
    ¬ IsSKIrreducible (Ideal.span {(12 : ℕ)}) (Submonoid.powers 5) := by
  rintro ⟨_, _, h⟩
  have h12 : Ideal.span {(12 : ℕ)} ≤ Ideal.span {(4 : ℕ)} ⊓ Ideal.span {(3 : ℕ)} := by
    intro x hx; rw [mem_span_singleton] at hx
    simp only [Submodule.mem_inf, mem_span_singleton]; omega
  have hmul : ∀ x ∈ Ideal.span {(4 : ℕ)} ⊓ Ideal.span {(3 : ℕ)},
      1 * x ∈ Ideal.span {(12 : ℕ)} := by
    intro x hx; simp only [Submodule.mem_inf, mem_span_singleton] at hx
    rw [one_mul, mem_span_singleton]; omega
  obtain ⟨s', hs', hcases⟩ := h inferInstance inferInstance (Submonoid.one_mem _) hmul h12
  rw [Submonoid.mem_powers_iff] at hs'; obtain ⟨m, rfl⟩ := hs'
  have hnot (p c : ℕ) (hp : p.Prime) (hp12 : p ∣ 12) (hpc : ¬ p ∣ c) (hp5 : ¬ p ∣ 5)
      (hc : 1 * 5 ^ m * c ∈ Ideal.span {(12 : ℕ)}) : False := by
    have hm := dvd_trans hp12 (by simpa using mem_span_singleton.mp hc)
    exact hp5 (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hm).resolve_right hpc))
  rcases hcases with h4 | h3
  · exact hnot 3 4 (by decide) ⟨4, by norm_num⟩ (by decide) (by decide)
      (h4 4 (mem_span_singleton_self 4))
  · exact hnot 2 3 (by decide) ⟨6, by norm_num⟩ (by decide) (by decide)
      (h3 3 (mem_span_singleton_self 3))
end NatExample

/-! ### `S`-finiteness, `S`-Noetherianity, `S`-stationarity, and `S`-(`k`-)maximality -/

section SNoetherianDefs

variable {R : Type*} [Semiring R]

/-- An ideal `I` of a semiring `R` is `S`-finite if there exist `s ∈ S` and a finitely generated
ideal `J ≤ I` such that `s * x ∈ J` for every `x ∈ I`. -/
@[expose] def IsSFinite (I : Ideal R) (S : Submonoid R) : Prop :=
  ∃ s ∈ S, ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∀ x ∈ I, s * x ∈ J
/-- Definitional expansion of `IsSFinite`. -/
theorem isSFinite_def (I : Ideal R) (S : Submonoid R) :
    IsSFinite I S = (∃ s ∈ S, ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∀ x ∈ I, s * x ∈ J) := rfl
/-- Equivalence characterization of `IsSFinite`. -/
@[grind =] theorem isSFinite_iff {I : Ideal R} {S : Submonoid R} :
    IsSFinite I S ↔ ∃ s ∈ S, ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ ∀ x ∈ I, s * x ∈ J := Iff.rfl

/-- Every finitely generated ideal is `S`-finite for every submonoid `S`. -/
theorem isSFinite_of_fg {I : Ideal R} (hI : I.FG) (S : Submonoid R) : IsSFinite I S :=
  ⟨1, S.one_mem, I, hI, le_rfl, fun x hx ↦ by simpa only [one_mul] using hx⟩

/-- Over a commutative semiring, any ideal meeting `S` is `S`-finite. -/
theorem isSFinite_of_not_disjoint {C : Type*} [CommSemiring C] {I : Ideal C} {S : Submonoid C}
    (hS : ¬ Disjoint (I : Set C) S) : IsSFinite I S := by
  obtain ⟨s, hsI, hsS⟩ := Set.not_disjoint_iff.mp hS
  exact ⟨s, hsS, span {s}, Submodule.fg_span_singleton s,
    (span_singleton_le_iff_mem I).mpr hsI, fun x _ ↦ mem_span_singleton.mpr ⟨x, rfl⟩⟩

end SNoetherianDefs

/-- A semiring `R` is `S`-Noetherian (for `S : Submonoid R`) if every ideal `I : Ideal R` is
`S`-finite. -/
class IsSNoetherian (R : Type*) [Semiring R] (S : Submonoid R) : Prop where
  /-- Every ideal of `R` is `S`-finite. -/
  sFinite : ∀ I : Ideal R, IsSFinite I S
/-- Definitional characterization of `IsSNoetherian`. -/
theorem isSNoetherian_def (R : Type*) [Semiring R] (S : Submonoid R) :
    IsSNoetherian R S ↔ ∀ I : Ideal R, IsSFinite I S := ⟨fun h ↦ h.sFinite, fun h ↦ ⟨h⟩⟩
/-- Equivalence characterization of `IsSNoetherian`. -/
theorem isSNoetherian_iff {R : Type*} [Semiring R] {S : Submonoid R} :
    IsSNoetherian R S ↔ ∀ I : Ideal R, IsSFinite I S := isSNoetherian_def R S
/-- In an `S`-Noetherian semiring, every ideal is `S`-finite. -/
theorem isSFinite_of_isSNoetherian {R : Type*} [Semiring R] {S : Submonoid R}
    [IsSNoetherian R S] (I : Ideal R) : IsSFinite I S := IsSNoetherian.sFinite I

/-- Every Noetherian semiring is `S`-Noetherian for every submonoid `S`. -/
instance IsNoetherianRing.to_isSNoetherian {R : Type*} [Semiring R] [IsNoetherianRing R]
    (S : Submonoid R) : IsSNoetherian R S where
  sFinite I := isSFinite_of_fg (Ideal.fg_of_isNoetherianRing I) S

/-- Over a commutative semiring, `IsSNoetherian R S` holds if and only if every ideal disjoint
from `S` is `S`-finite. -/
theorem isSNoetherian_iff_forall_disjoint {R : Type*} [CommSemiring R] {S : Submonoid R} :
    IsSNoetherian R S ↔ ∀ I : Ideal R, Disjoint (I : Set R) S → IsSFinite I S := by
  rw [isSNoetherian_iff]
  refine ⟨fun h I _ ↦ h I, fun h I ↦ ?_⟩
  by_cases hdisj : Disjoint (I : Set R) S
  · exact h I hdisj
  · exact isSFinite_of_not_disjoint hdisj

section SStationaryAndMaximal

variable {R : Type*} [Semiring R]

/-- An ascending chain `f : ℕ →o Ideal R` is `S`-stationary if there exist `n : ℕ` and `s ∈ S`
such that `s * x ∈ f n` for every `k ≥ n` and `x ∈ f k`. -/
@[expose] def IsSStationary (S : Submonoid R) (f : ℕ →o Ideal R) : Prop :=
  ∃ n : ℕ, ∃ s ∈ S, ∀ k : ℕ, n ≤ k → ∀ x ∈ f k, s * x ∈ f n
/-- Definitional expansion of `IsSStationary`. -/
theorem isSStationary_def (S : Submonoid R) (f : ℕ →o Ideal R) :
    IsSStationary S f = (∃ n : ℕ, ∃ s ∈ S, ∀ k : ℕ, n ≤ k → ∀ x ∈ f k, s * x ∈ f n) := rfl
/-- Equivalence characterization of `IsSStationary`. -/
@[grind =] theorem isSStationary_iff {S : Submonoid R} {f : ℕ →o Ideal R} :
    IsSStationary S f ↔ ∃ n : ℕ, ∃ s ∈ S, ∀ k : ℕ, n ≤ k → ∀ x ∈ f k, s * x ∈ f n := Iff.rfl

/-- An ideal `M` is `S`-maximal in a family `F : Set (Ideal R)` if `M ∈ F` and there exists
`s ∈ S` such that `M ≤ I` with `I ∈ F` implies `s * x ∈ M` for all `x ∈ I`. -/
@[expose] def IsSMaximalIn (M : Ideal R) (S : Submonoid R) (F : Set (Ideal R)) : Prop :=
  M ∈ F ∧ ∃ s ∈ S, ∀ I ∈ F, M ≤ I → ∀ x ∈ I, s * x ∈ M
/-- Definitional expansion of `IsSMaximalIn`. -/
theorem isSMaximalIn_def (M : Ideal R) (S : Submonoid R) (F : Set (Ideal R)) :
    IsSMaximalIn M S F = (M ∈ F ∧ ∃ s ∈ S, ∀ I ∈ F, M ≤ I → ∀ x ∈ I, s * x ∈ M) := rfl
/-- Equivalence characterization of `IsSMaximalIn`. -/
@[grind =] theorem isSMaximalIn_iff {M : Ideal R} {S : Submonoid R} {F : Set (Ideal R)} :
    IsSMaximalIn M S F ↔ M ∈ F ∧ ∃ s ∈ S, ∀ I ∈ F, M ≤ I → ∀ x ∈ I, s * x ∈ M := Iff.rfl
/-- Every `S`-maximal element of `F` belongs to `F`. -/
theorem IsSMaximalIn.mem {M : Ideal R} {S : Submonoid R} {F : Set (Ideal R)}
    (hM : IsSMaximalIn M S F) : M ∈ F := hM.1

/-- An ideal `M` disjoint from `S` is `S`-maximal if there exists `s ∈ S` such that every ideal
`I ≥ M` satisfies either `∀ x ∈ I, s * x ∈ M` or `¬ Disjoint (I : Set R) S`. -/
@[expose] def IsSMaximal (M : Ideal R) (S : Submonoid R) : Prop :=
  Disjoint (M : Set R) S ∧
    ∃ s ∈ S, ∀ I : Ideal R, M ≤ I → (∀ x ∈ I, s * x ∈ M) ∨ ¬ Disjoint (I : Set R) S
/-- Definitional expansion of `IsSMaximal`. -/
theorem isSMaximal_def (M : Ideal R) (S : Submonoid R) : IsSMaximal M S =
    (Disjoint (M : Set R) S ∧
      ∃ s ∈ S, ∀ I : Ideal R, M ≤ I → (∀ x ∈ I, s * x ∈ M) ∨ ¬ Disjoint (I : Set R) S) := rfl
/-- Equivalence characterization of `IsSMaximal`. -/
@[grind =] theorem isSMaximal_iff {M : Ideal R} {S : Submonoid R} : IsSMaximal M S ↔
    Disjoint (M : Set R) S ∧
      ∃ s ∈ S, ∀ I : Ideal R, M ≤ I → (∀ x ∈ I, s * x ∈ M) ∨ ¬ Disjoint (I : Set R) S := Iff.rfl
/-- Every `S`-maximal ideal is disjoint from `S`. -/
theorem IsSMaximal.disjoint {M : Ideal R} {S : Submonoid R} (hM : IsSMaximal M S) :
    Disjoint (M : Set R) S := hM.1
/-- Every `S`-maximal ideal is proper (`M ≠ ⊤`). -/
theorem IsSMaximal.ne_top {M : Ideal R} {S : Submonoid R} (hM : IsSMaximal M S) : M ≠ ⊤ :=
  fun h ↦ Set.disjoint_left.mp hM.disjoint (h ▸ Submodule.mem_top) S.one_mem

/-- `IsSMaximal M S` holds iff `M` is `S`-maximal in ideals disjoint from `S`. -/
theorem isSMaximal_iff_isSMaximalIn {M : Ideal R} {S : Submonoid R} :
    IsSMaximal M S ↔ IsSMaximalIn M S {I : Ideal R | Disjoint (I : Set R) S} := by
  simp only [isSMaximal_iff, isSMaximalIn_iff, Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall_congr' fun I ↦ ⟨fun h hdisj hMI ↦ (h hMI).resolve_right (not_not.mpr hdisj),
    fun h hMI ↦ by_cases (fun hdisj ↦ Or.inl (h hdisj hMI)) Or.inr⟩

/-- For `⊥ = {1}`, `S`-maximality coincides with ordinary maximality. -/
theorem isSMaximal_bot_iff_isMaximal {M : Ideal R} : IsSMaximal M ⊥ ↔ M.IsMaximal := by
  rw [isSMaximal_iff, isMaximal_def, disjoint_bot_iff_one_notMem]
  constructor
  · rintro ⟨h1, s, hs, hI⟩
    rw [Submonoid.mem_bot] at hs; subst hs
    refine ⟨fun h ↦ h1 (h ▸ Submodule.mem_top), fun I hMI ↦ ?_⟩
    rcases hI I hMI.le with hsub | hndisj
    · exact False.elim (hMI.not_ge fun x hx ↦ by simpa only [one_mul] using hsub x hx)
    · rw [disjoint_bot_iff_one_notMem, not_not] at hndisj; rw [eq_top_iff_one]; exact hndisj
  · rintro ⟨hne, hcoat⟩
    refine ⟨fun h1 ↦ hne (by rw [eq_top_iff_one]; exact h1), 1, Submonoid.one_mem ⊥, fun I hMI ↦ ?_⟩
    rcases eq_or_lt_of_le hMI with rfl | hlt
    · exact Or.inl fun x hx ↦ by simpa only [one_mul] using hx
    · exact Or.inr (by rw [disjoint_bot_iff_one_notMem, hcoat I hlt]; simp)

/-- Every maximal ideal disjoint from `S` is `S`-maximal. -/
theorem IsMaximal.isSMaximal {M : Ideal R} (hM : M.IsMaximal) {S : Submonoid R}
    (hS : Disjoint (M : Set R) S) : IsSMaximal M S := by
  refine ⟨hS, 1, S.one_mem, fun I hMI ↦ ?_⟩
  rcases eq_or_lt_of_le hMI with rfl | hlt
  · exact Or.inl fun x hx ↦ by simpa only [one_mul] using hx
  · refine Or.inr (Set.not_disjoint_iff.mpr ⟨1, ?_, S.one_mem⟩)
    rw [hM.out.2 I hlt]; exact Submodule.mem_top

/-- An ideal `M` is `S`-`k`-maximal if it is subtractive (`k`-ideal) and `S`-maximal. -/
@[expose] def IsSKMaximal (M : Ideal R) (S : Submonoid R) : Prop := M.IsSubtractive ∧ IsSMaximal M S
/-- Definitional expansion of `IsSKMaximal`. -/
theorem isSKMaximal_def (M : Ideal R) (S : Submonoid R) :
    IsSKMaximal M S = (M.IsSubtractive ∧ IsSMaximal M S) := rfl
/-- Equivalence characterization of `IsSKMaximal`. -/
@[grind =] theorem isSKMaximal_iff {M : Ideal R} {S : Submonoid R} :
    IsSKMaximal M S ↔ M.IsSubtractive ∧ IsSMaximal M S := Iff.rfl
/-- Every `S`-`k`-maximal ideal is subtractive. -/
theorem IsSKMaximal.isSubtractive {M : Ideal R} {S : Submonoid R} (hM : IsSKMaximal M S) :
    M.IsSubtractive := hM.1
/-- Every `S`-`k`-maximal ideal is `S`-maximal. -/
theorem IsSKMaximal.isSMaximal {M : Ideal R} {S : Submonoid R} (hM : IsSKMaximal M S) :
    IsSMaximal M S := hM.2
/-- Every `S`-`k`-maximal ideal is disjoint from `S`. -/
theorem IsSKMaximal.disjoint {M : Ideal R} {S : Submonoid R} (hM : IsSKMaximal M S) :
    Disjoint (M : Set R) S := hM.2.disjoint

end SStationaryAndMaximal

/-! ### Witnesses for `S`-Noetherianity, `S`-stationarity, and `S`-(`k`-)maximality -/

section SNoetherianWitnesses

/-- Positive witness: `ℤ` is `(Submonoid.powers 2)`-Noetherian. -/
theorem isSNoetherian_int_powers_two : IsSNoetherian ℤ (Submonoid.powers 2) := inferInstance

private lemma eval₂Hom_eq_zero_of_span {σ A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : MvPolynomial σ A →+* B) {G : Set (MvPolynomial σ A)} (hG : ∀ g ∈ G, φ g = 0) :
    ∀ p ∈ span G, φ p = 0 := fun p hp ↦ by
  induction hp using Submodule.span_induction with
  | mem x hx => exact hG x hx
  | zero => exact map_zero φ
  | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | smul r _ _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]

/-- Negative witness: `MvPolynomial ℕ ℚ` is not `(Submonoid.powers (MvPolynomial.X 0))`-Noetherian.
-/
theorem not_isSNoetherian_mvPolynomial_powers :
    ¬ IsSNoetherian (MvPolynomial ℕ ℚ) (Submonoid.powers (MvPolynomial.X 0)) := by
  intro h
  let I : Ideal (MvPolynomial ℕ ℚ) := span (Set.range fun n : ℕ ↦ MvPolynomial.X (n + 1))
  obtain ⟨s, hs, J, ⟨t, ht⟩, hJI, hmul⟩ := h.sFinite I
  rw [Submonoid.mem_powers_iff] at hs; obtain ⟨k, rfl⟩ := hs
  classical
  let N : ℕ := t.sup (fun p ↦ p.vars.sup id) + 1
  let ev₀ := MvPolynomial.eval₂Hom (RingHom.id ℚ) (fun n : ℕ ↦ if n = 0 then (1 : ℚ) else 0)
  let ev₁ := MvPolynomial.eval₂Hom (RingHom.id ℚ)
    (fun n : ℕ ↦ if n = 0 ∨ n = N then (1 : ℚ) else 0)
  have hev₀ : ∀ p ∈ I, ev₀ p = 0 :=
    eval₂Hom_eq_zero_of_span ev₀ (by rintro _ ⟨m, rfl⟩; simp [ev₀])
  have hJ_ker : ∀ x ∈ J, ev₁ x = 0 := by
    rw [← ht]
    refine eval₂Hom_eq_zero_of_span ev₁ fun p hp ↦ ?_
    have hcongr : ev₁ p = ev₀ p := MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ ↦ by
      have hlt : i < N := Nat.lt_succ_of_le (le_trans (Finset.le_sup (f := id) hi)
        (Finset.le_sup (f := fun q : MvPolynomial ℕ ℚ ↦ q.vars.sup id) hp))
      simp [hlt.ne]) rfl
    exact hcongr.trans (hev₀ p (hJI (ht ▸ subset_span hp)))
  have hzero := hJ_ker _ (hmul (MvPolynomial.X N) (subset_span ⟨N - 1, by congr 1⟩))
  simp only [ev₁, map_mul, map_pow, MvPolynomial.eval₂Hom_X', true_or, or_true, ite_true,
    one_pow, mul_one, one_ne_zero] at hzero
/-- Positive witness: every constant chain in `Ideal R` is `S`-stationary. -/
theorem isSStationary_const {R : Type*} [Semiring R] (S : Submonoid R) (I : Ideal R) :
    IsSStationary S (OrderHom.const ℕ I) :=
  ⟨0, 1, S.one_mem, fun _ _ x hx ↦ by simpa using hx⟩
/-- Negative witness: `n ↦ span {X 1, ..., X n}` in `MvPolynomial ℕ ℚ` is not
`(Submonoid.powers (X 0))`-stationary. -/
theorem not_isSStationary_mvPolynomial_powers :
    ¬ IsSStationary (Submonoid.powers (MvPolynomial.X (0 : ℕ) : MvPolynomial ℕ ℚ))
      ⟨fun n ↦ span ((fun k : ℕ ↦ MvPolynomial.X (k + 1)) '' (Finset.range n : Set ℕ)),
        fun _ _ hmn ↦ span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono hmn)))⟩ :=
  by
  rintro ⟨n, s, hs, hstat⟩
  rw [Submonoid.mem_powers_iff] at hs; obtain ⟨k, rfl⟩ := hs
  let ev := MvPolynomial.eval₂Hom (RingHom.id ℚ)
    (fun i : ℕ ↦ if i = 0 ∨ i = n + 1 then (1 : ℚ) else 0)
  have hmem_fn : (MvPolynomial.X (n + 1) : MvPolynomial ℕ ℚ) ∈
      span ((fun j : ℕ ↦ MvPolynomial.X (j + 1)) '' (Finset.range (n + 1) : Set ℕ)) :=
    subset_span (Set.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  have hzero := eval₂Hom_eq_zero_of_span ev (by
    rintro _ ⟨j, hj, rfl⟩; have hjn : j < n := Finset.mem_range.mp hj; simp [ev, hjn.ne]) _
    (hstat (n + 1) (Nat.le_succ n) _ hmem_fn)
  simp only [ev, map_mul, map_pow, MvPolynomial.eval₂Hom_X', true_or, or_true, ite_true,
    one_pow, mul_one, one_ne_zero] at hzero

/-- Positive witness: in `ℤ`, `(6)` is `(Submonoid.powers 2)`-maximal. -/
theorem isSMaximal_powers_two_span_six_int : IsSMaximal (span {(6 : ℤ)}) (Submonoid.powers 2) := by
  refine ⟨disjoint_span_powers_int 3 ⟨2, by norm_num⟩ (by rw [Int.isUnit_iff]; norm_num)
    ⟨1, -1, by norm_num⟩, 2, ⟨1, pow_one 2⟩, fun I h6I ↦ ?_⟩
  obtain ⟨d, rfl⟩ := IsPrincipalIdealRing.principal I
  have hd6 : d ∣ 6 := mem_span_singleton.mp (h6I (mem_span_singleton_self 6))
  by_cases h3 : (3 : ℤ) ∣ d
  · refine Or.inl fun x hx ↦ mem_span_singleton.mpr ?_
    obtain ⟨k, rfl⟩ := h3.trans (mem_span_singleton.mp hx); exact ⟨k, by ring⟩
  · refine Or.inr (Set.not_disjoint_iff.mpr ⟨2, mem_span_singleton.mpr ?_, ⟨1, pow_one 2⟩⟩)
    obtain ⟨k, hk⟩ := hd6
    have h3k : (3 : ℤ) ∣ k :=
      (Int.Prime.dvd_mul' (by decide : Nat.Prime 3) ⟨2, by rw [← hk]; norm_num⟩).resolve_left h3
    obtain ⟨m, rfl⟩ := h3k
    exact ⟨m, mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0)
      (calc (3 : ℤ) * 2 = 6 := by norm_num
        _ = d * (3 * m) := hk
        _ = 3 * (d * m) := by ring)⟩

/-- Positive witness: in `ℤ`, `(6)` is `(Submonoid.powers 2)`-`k`-maximal. -/
theorem isSKMaximal_powers_two_span_six_int :
    IsSKMaximal (span {(6 : ℤ)}) (Submonoid.powers 2) :=
  ⟨inferInstance, isSMaximal_powers_two_span_six_int⟩
/-- Negative witness: in `ℤ`, `(6)` is not `(Submonoid.powers 5)`-maximal. -/
theorem not_isSMaximal_powers_five_span_six_int :
    ¬ IsSMaximal (span {(6 : ℤ)}) (Submonoid.powers 5) := by
  rintro ⟨_, s, hs, h⟩
  rw [Submonoid.mem_powers_iff] at hs; obtain ⟨n, rfl⟩ := hs
  have h63 : span {(6 : ℤ)} ≤ span {(3 : ℤ)} :=
    (span_singleton_le_iff_mem _).mpr (mem_span_singleton.mpr ⟨2, by norm_num⟩)
  rcases h (span {(3 : ℤ)}) h63 with hsub | hndisj
  · exact not_five_pow_mul_mem_six (Or.inr (hsub 3 (mem_span_singleton_self 3)))
  · exact hndisj (disjoint_span_powers_int 3 dvd_rfl (by rw [Int.isUnit_iff]; norm_num)
      ⟨2, -1, by norm_num⟩)

/-- **Compiling counterexample for Lemma 1.5 proof step (`main.tex:185`)**: in `MvPolynomial ℕ ℤ`
with `S = Submonoid.powers 2`, `I₀ = span {2^(n+1) * X_n | n : ℕ}`, and
`F = {I₀} ∪ {I₀ ⊔ span {X_n} | n : ℕ}`, `I₀` is not `S`-maximal in `F`, yet no single `J ∈ F`
with `I₀ ≤ J` satisfies `∀ s ∈ S, ¬ ∀ x ∈ J, s * x ∈ I₀`. -/
theorem not_exists_uniform_ideal_of_not_isSMaximalIn_mvPolynomial :
    let S : Submonoid (MvPolynomial ℕ ℤ) := Submonoid.powers 2
    let I₀ : Ideal (MvPolynomial ℕ ℤ) :=
      span (Set.range fun n : ℕ ↦ (2 : MvPolynomial ℕ ℤ) ^ (n + 1) * MvPolynomial.X n)
    let F : Set (Ideal (MvPolynomial ℕ ℤ)) :=
      {I₀} ∪ Set.range fun n : ℕ ↦ I₀ ⊔ span {(MvPolynomial.X n : MvPolynomial ℕ ℤ)}
    ¬ IsSMaximalIn I₀ S F ∧
      ¬ ∃ J ∈ F, I₀ ≤ J ∧ ∀ s ∈ S, ¬ ∀ x ∈ J, s * x ∈ I₀ := by
  intro S I₀ F
  let ev (n : ℕ) : MvPolynomial ℕ ℤ →+* ℤ :=
    MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun m ↦ if m = n then 1 else 0)
  have hmem_I₀ (n : ℕ) (p : MvPolynomial ℕ ℤ) (hp : p ∈ I₀) : (2 : ℤ) ^ (n + 1) ∣ ev n p := by
    induction hp using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨m, rfl⟩
      simp only [ev, map_mul, map_pow, map_ofNat, MvPolynomial.eval₂Hom_X']
      split_ifs with hmn
      · subst hmn; exact ⟨1, by ring⟩
      · simp
    | zero => simp
    | add a b _ _ iha ihb =>
      rw [map_add]
      exact dvd_add iha ihb
    | smul r g _ ihg =>
      rw [smul_eq_mul, map_mul]
      exact dvd_mul_of_dvd_right ihg _
  refine ⟨?_, ?_⟩
  · rintro ⟨_, s, hs, hmax⟩
    rw [Submonoid.mem_powers_iff] at hs
    obtain ⟨k, rfl⟩ := hs
    let J := I₀ ⊔ span {(MvPolynomial.X k : MvPolynomial ℕ ℤ)}
    have hJF : J ∈ F := Or.inr ⟨k, rfl⟩
    have hmem_sX := hmax J hJF le_sup_left (MvPolynomial.X k)
      (Submodule.mem_sup_right (mem_span_singleton_self _))
    have hdvd := hmem_I₀ k _ hmem_sX
    simp only [ev, map_mul, map_pow, map_ofNat, MvPolynomial.eval₂Hom_X', ↓reduceIte,
      mul_one] at hdvd
    have hle : (2 : ℤ) ^ (k + 1) ≤ (2 : ℤ) ^ k := Int.le_of_dvd (by positivity) hdvd
    have hlt : (2 : ℤ) ^ k < (2 : ℤ) ^ (k + 1) :=
      pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self k)
    omega
  · rintro ⟨J, hJF, _, hunif⟩
    rcases hJF with rfl | ⟨n, rfl⟩
    · exact hunif 1 S.one_mem fun x hx ↦ by rwa [one_mul]
    · have h2_mem : ((2 : MvPolynomial ℕ ℤ) ^ (n + 1)) ∈ S := ⟨n + 1, rfl⟩
      refine hunif ((2 : MvPolynomial ℕ ℤ) ^ (n + 1)) h2_mem fun x hx ↦ ?_
      rw [Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      rw [mul_add]
      refine I₀.add_mem (I₀.mul_mem_left _ hy) ?_
      rw [mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      have heq : (2 : MvPolynomial ℕ ℤ) ^ (n + 1) * (MvPolynomial.X n * c) =
          c * ((2 : MvPolynomial ℕ ℤ) ^ (n + 1) * MvPolynomial.X n) := by
        rw [← mul_assoc, mul_comm ((2 : MvPolynomial ℕ ℤ) ^ (n + 1) * MvPolynomial.X n)]
      rw [heq]
      exact I₀.mul_mem_left c (subset_span ⟨n, rfl⟩)

end SNoetherianWitnesses

end Papers.arxiv_2512_24800
