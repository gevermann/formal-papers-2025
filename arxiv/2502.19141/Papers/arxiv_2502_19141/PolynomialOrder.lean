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

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AdjoinRoot

/-!
# Multiplicative Order of Polynomials over Finite Fields

This file formalizes the multiplicative order of a polynomial `g : K[X]` not divisible by `X`,
its squarefree part, the maximum irreducible factor multiplicity, and the order formula for
powers of polynomials over finite fields, all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_19141

open Polynomial

section PolyOrder

variable {K : Type*} [Field K]

/-- The multiplicative order of a polynomial `g : K[X]`, defined as the least positive integer
`i` such that `g` divides `X ^ i - 1` (or `0` if no such integer exists). -/
@[expose]
noncomputable def polyOrder (g : K[X]) : ℕ :=
  sInf {i : ℕ | 0 < i ∧ g ∣ X ^ i - 1}

/-- Definitional unfolding lemma for `polyOrder`. -/
theorem polyOrder_def (g : K[X]) :
    polyOrder g = sInf {i : ℕ | 0 < i ∧ g ∣ X ^ i - 1} :=
  rfl

/-- Associated polynomials have the same multiplicative order. -/
theorem polyOrder_eq_of_associated {f g : K[X]} (h : Associated f g) :
    polyOrder f = polyOrder g := by
  simp only [polyOrder_def, h.dvd_iff_dvd_left]

/-- Over a finite field, every polynomial `g` not divisible by `X` divides `X ^ i - 1` for some
positive integer `i`. -/
theorem exists_dvd_X_pow_sub_one [Finite K] {g : K[X]} (hX : ¬ X ∣ g) :
    ∃ i : ℕ, 0 < i ∧ g ∣ X ^ i - 1 := by
  have hg : g ≠ 0 := fun h => hX (h ▸ dvd_zero X)
  have hcop : IsCoprime X g :=
    (Polynomial.irreducible_X.isCoprime_or_dvd g).resolve_right hX
  rcases hcop with ⟨a, b, hab⟩
  have hunit : IsUnit (AdjoinRoot.mk g X) := by
    refine ⟨⟨AdjoinRoot.mk g X, AdjoinRoot.mk g a, ?_, ?_⟩, rfl⟩
    · calc
        AdjoinRoot.mk g X * AdjoinRoot.mk g a = AdjoinRoot.mk g (a * X) := by
          rw [mul_comm, map_mul]
        _ = AdjoinRoot.mk g (1 - b * g) := by
          rw [← hab, add_sub_cancel_right]
        _ = 1 := by
          rw [map_sub, map_one, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
    · calc
        AdjoinRoot.mk g a * AdjoinRoot.mk g X = AdjoinRoot.mk g (a * X) := by
          rw [map_mul]
        _ = AdjoinRoot.mk g (1 - b * g) := by
          rw [← hab, add_sub_cancel_right]
        _ = 1 := by
          rw [map_sub, map_one, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
  obtain ⟨u, hu⟩ := hunit
  have hfin_quot : Finite (AdjoinRoot g) :=
    Finite.of_equiv (Fin g.natDegree → K)
      (AdjoinRoot.powerBasis hg).basis.equivFun.toEquiv.symm
  have hfin_units : Finite (AdjoinRoot g)ˣ :=
    Finite.of_injective Units.val Units.val_injective
  refine ⟨orderOf u, orderOf_pos u, ?_⟩
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, ← hu,
    ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, sub_self]

/-- The multiplicative order of a polynomial not divisible by `X` over a finite field is
positive. -/
theorem polyOrder_pos [Finite K] {g : K[X]} (hX : ¬ X ∣ g) :
    0 < polyOrder g := by
  rw [polyOrder_def]
  have hne : {i : ℕ | 0 < i ∧ g ∣ X ^ i - 1}.Nonempty := exists_dvd_X_pow_sub_one hX
  exact (Nat.sInf_mem hne).1

/-- A polynomial not divisible by `X` over a finite field divides `X ^ polyOrder g - 1`. -/
theorem dvd_X_pow_polyOrder_sub_one [Finite K] {g : K[X]} (hX : ¬ X ∣ g) :
    g ∣ X ^ polyOrder g - 1 := by
  rw [polyOrder_def]
  have hne : {i : ℕ | 0 < i ∧ g ∣ X ^ i - 1}.Nonempty := exists_dvd_X_pow_sub_one hX
  exact (Nat.sInf_mem hne).2

/-- For a polynomial `g` not divisible by `X` over a finite field, `g` divides `X ^ s - 1` if and
only if `polyOrder g` divides `s`. -/
theorem polyOrder_dvd_iff [Finite K] {g : K[X]} (hX : ¬ X ∣ g) {s : ℕ} :
    polyOrder g ∣ s ↔ g ∣ X ^ s - 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    have hpow : (X ^ polyOrder g - (1 : K[X])) ∣ (X ^ polyOrder g) ^ k - (1 : K[X]) ^ k :=
      sub_dvd_pow_sub_pow (X ^ polyOrder g) (1 : K[X]) k
    rw [← pow_mul, one_pow] at hpow
    exact (dvd_X_pow_polyOrder_sub_one hX).trans hpow
  · intro hdiv
    have hpos : 0 < polyOrder g := polyOrder_pos hX
    set e := polyOrder g
    set r := s % e
    have hr_lt : r < e := Nat.mod_lt s hpos
    have hs : s = e * (s / e) + r := (Nat.div_add_mod s e).symm
    have hpow_div : g ∣ (X ^ e) ^ (s / e) - (1 : K[X]) := by
      have hsub := sub_dvd_pow_sub_pow (X ^ e) (1 : K[X]) (s / e)
      rw [one_pow] at hsub
      exact (dvd_X_pow_polyOrder_sub_one hX).trans hsub
    have hid : X ^ s - (1 : K[X]) = X ^ r * ((X ^ e) ^ (s / e) - 1) + (X ^ r - 1) := by
      nth_rw 1 [hs]
      rw [pow_add, pow_mul]
      ring
    have hr_dvd : g ∣ X ^ r - (1 : K[X]) := by
      have h1 : g ∣ (X ^ s - 1) - X ^ r * ((X ^ e) ^ (s / e) - 1) :=
        dvd_sub hdiv (dvd_mul_of_dvd_right hpow_div _)
      rwa [hid, add_sub_cancel_left] at h1
    by_contra hndvd
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => hndvd (Nat.dvd_of_mod_eq_zero hr0)
    have hle : e ≤ r := by
      change polyOrder g ≤ r
      rw [polyOrder_def]
      exact Nat.sInf_le ⟨hr_pos, hr_dvd⟩
    exact not_lt_of_ge hle hr_lt

/-- The characteristic of a finite field `K` does not divide the multiplicative order of a
squarefree polynomial not divisible by `X`. -/
theorem not_ringChar_dvd_polyOrder_of_squarefree [Finite K] {g : K[X]}
    (hsq : Squarefree g) (hX : ¬ X ∣ g) : ¬ ringChar K ∣ polyOrder g := by
  set p := ringChar K
  have hp : p.Prime := CharP.prime_ringChar K
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hcharK : CharP K p := ringChar.charP K
  have hcharKX : CharP K[X] p := RingHom.charP Polynomial.C Polynomial.C_injective p
  rintro ⟨m, hm⟩
  have hpos : 0 < polyOrder g := polyOrder_pos hX
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp at hm
      omega
    · exact hm_pos
  have hm_lt : m < polyOrder g := by
    rw [hm]
    exact lt_mul_of_one_lt_left hm_pos hp.one_lt
  have hdvd : g ∣ (X ^ m - 1) ^ p := by
    rw [sub_pow_char, one_pow, ← pow_mul, mul_comm m p, ← hm]
    exact dvd_X_pow_polyOrder_sub_one hX
  have hmem : g ∣ X ^ m - 1 := (hsq.dvd_pow_iff_dvd hp.ne_zero).mp hdvd
  have hle : polyOrder g ≤ m := by
    rw [polyOrder_def]
    exact Nat.sInf_le ⟨hm_pos, hmem⟩
  exact not_lt_of_ge hle hm_lt

end PolyOrder

section SquarefreePart

variable {K : Type*} [Field K]

/-- The squarefree part of a polynomial `f : K[X]`, equal to the product of its distinct
normalized irreducible factors (and `0` when `f = 0`). -/
@[expose]
noncomputable def squarefreePart (f : K[X]) : K[X] := by
  classical
  exact if f = 0 then 0
    else ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, p

/-- The squarefree part of `0` is `0`. -/
@[simp]
theorem squarefreePart_zero : squarefreePart (0 : K[X]) = 0 := by
  classical
  rw [squarefreePart]
  exact ite_eq_left_iff.mpr fun h => (h rfl).elim

/-- The squarefree part of a nonzero polynomial is nonzero. -/
theorem squarefreePart_ne_zero {f : K[X]} (hf : f ≠ 0) : squarefreePart f ≠ 0 := by
  classical
  rw [squarefreePart, ite_eq_right_iff.mpr (fun h => (hf h).elim), Finset.prod_ne_zero_iff]
  intro p hp
  exact UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)

/-- The squarefree part of a nonzero polynomial is squarefree. -/
theorem squarefree_squarefreePart {f : K[X]} (hf : f ≠ 0) :
    Squarefree (squarefreePart f) := by
  classical
  rw [squarefreePart, ite_eq_right_iff.mpr (fun h => (hf h).elim)]
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro p hp q hq hpq
    have hp' := Multiset.mem_toFinset.mp hp
    have hq' := Multiset.mem_toFinset.mp hq
    have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp'
    exact hirr.isRelPrime_iff_not_dvd.mpr fun hdvd =>
      hpq (UniqueFactorizationMonoid.normalizedFactors_eq_of_dvd f p hp' q hq' hdvd)
  · intro p hp
    exact (UniqueFactorizationMonoid.irreducible_of_normalized_factor p
      (Multiset.mem_toFinset.mp hp)).squarefree

/-- The squarefree part of a polynomial divides the polynomial. -/
theorem squarefreePart_dvd (f : K[X]) : squarefreePart f ∣ f := by
  classical
  by_cases hf : f = 0
  · subst hf
    simp
  · rw [squarefreePart, ite_eq_right_iff.mpr (fun h => (hf h).elim), Finset.prod_eq_multiset_prod,
      Multiset.map_id', Multiset.toFinset_val]
    exact (Multiset.prod_dvd_prod_of_le (Multiset.dedup_le _)).trans
      (UniqueFactorizationMonoid.prod_normalizedFactors hf).dvd

/-- If `X` does not divide `f`, then `X` does not divide `squarefreePart f`. -/
theorem not_X_dvd_squarefreePart {f : K[X]} (hX : ¬ X ∣ f) :
    ¬ X ∣ squarefreePart f :=
  fun h => hX (h.trans (squarefreePart_dvd f))

/-- The squarefree part of a squarefree polynomial is associated to the polynomial itself. -/
theorem associated_squarefreePart_of_squarefree {f : K[X]} (hsq : Squarefree f) :
    Associated (squarefreePart f) f := by
  classical
  have hf : f ≠ 0 := hsq.ne_zero
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors f).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf).mp hsq
  rw [squarefreePart, ite_eq_right_iff.mpr (fun h0 => (hf h0).elim),
    Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val, hnodup.dedup]
  exact UniqueFactorizationMonoid.prod_normalizedFactors hf

/-- An irreducible polynomial divides `squarefreePart f` if and only if it divides `f` (for
`f ≠ 0`). -/
theorem irreducible_dvd_squarefreePart_iff {f h : K[X]} (hf : f ≠ 0) (hh : Irreducible h) :
    h ∣ squarefreePart f ↔ h ∣ f := by
  classical
  constructor
  · exact fun hd => hd.trans (squarefreePart_dvd f)
  · intro hd
    obtain ⟨q, hq, ha⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf hh hd
    rw [squarefreePart, ite_eq_right_iff.mpr (fun h0 => (hf h0).elim)]
    exact ha.dvd.trans (Finset.dvd_prod_of_mem _ (Multiset.mem_toFinset.mpr hq))

private theorem dvd_squarefreePart_pow_iff_forall {f : K[X]} (hf : f ≠ 0) {e : ℕ} :
    f ∣ squarefreePart f ^ e ↔ ∀ h : K[X], Irreducible h → ¬ h ^ (e + 1) ∣ f := by
  classical
  have hsq_eq :
      squarefreePart f = ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, p := by
    rw [squarefreePart, ite_eq_right_iff.mpr (fun h0 => (hf h0).elim)]
  have hnf_sq :
      UniqueFactorizationMonoid.normalizedFactors (squarefreePart f) =
        (UniqueFactorizationMonoid.normalizedFactors f).dedup := by
    rw [hsq_eq, Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val]
    have hirr : ∀ p ∈ (UniqueFactorizationMonoid.normalizedFactors f).dedup, Irreducible p :=
      fun p hp => UniqueFactorizationMonoid.irreducible_of_normalized_factor p
        (Multiset.mem_dedup.mp hp)
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq _ hirr,
      Multiset.map_congr rfl (fun p hp =>
        UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_dedup.mp hp)),
      Multiset.map_id']
  have hpow_ne : squarefreePart f ^ e ≠ 0 := pow_ne_zero e (squarefreePart_ne_zero hf)
  constructor
  · intro hdiv h hh_irr hh_pow
    have hfull := hh_pow.trans hdiv
    have hh_ne : h ^ (e + 1) ≠ 0 := pow_ne_zero _ hh_irr.ne_zero
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hh_ne hpow_ne,
      hh_irr.normalizedFactors_pow, UniqueFactorizationMonoid.normalizedFactors_pow,
      Multiset.le_iff_count] at hfull
    have hcnt := hfull (normalize h)
    rw [Multiset.count_replicate_self, Multiset.count_nsmul] at hcnt
    have hnodup : (UniqueFactorizationMonoid.normalizedFactors (squarefreePart f)).Nodup :=
      (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
        (squarefreePart_ne_zero hf)).mp (squarefree_squarefreePart hf)
    have hle1 :
        (UniqueFactorizationMonoid.normalizedFactors (squarefreePart f)).count (normalize h) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnodup (normalize h)
    have hle : e + 1 ≤ e := hcnt.trans (by simpa using Nat.mul_le_mul_left e hle1)
    omega
  · intro hno
    rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hf hpow_ne,
      UniqueFactorizationMonoid.normalizedFactors_pow, hnf_sq, Multiset.le_iff_count]
    intro p
    rw [Multiset.count_nsmul]
    by_cases hp : p ∈ UniqueFactorizationMonoid.normalizedFactors f
    · rw [Multiset.count_eq_one_of_mem (Multiset.nodup_dedup _) (Multiset.mem_dedup.mpr hp),
        mul_one]
      by_contra hgt
      push Not at hgt
      have hp_irr := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
      have hp_norm := UniqueFactorizationMonoid.normalize_normalized_factor p hp
      have hp_pow : p ^ (e + 1) ∣ f := by
        have hne : p ^ (e + 1) ≠ 0 := pow_ne_zero _ hp_irr.ne_zero
        rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hne hf,
          hp_irr.normalizedFactors_pow, hp_norm, Multiset.le_iff_count]
        intro q
        by_cases hq : q = p
        · subst hq
          rw [Multiset.count_replicate_self]
          exact hgt
        · rw [Multiset.count_eq_zero_of_notMem (fun hmem => hq (Multiset.eq_of_mem_replicate hmem))]
          exact Nat.zero_le _
      exact hno p hp_irr hp_pow
    · simp [Multiset.count_eq_zero_of_notMem hp]

/-- Every nonzero polynomial divides a positive power of its squarefree part. -/
theorem dvd_squarefreePart_pow {f : K[X]} (hf : f ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ f ∣ squarefreePart f ^ e := by
  classical
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors f).card + 1, Nat.succ_pos _, ?_⟩
  rw [dvd_squarefreePart_pow_iff_forall hf]
  intro h hh_irr hh_pow
  have hne : h ^ ((UniqueFactorizationMonoid.normalizedFactors f).card + 2) ≠ 0 :=
    pow_ne_zero _ hh_irr.ne_zero
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hne hf,
    hh_irr.normalizedFactors_pow, Multiset.le_iff_count] at hh_pow
  have hcnt := hh_pow (normalize h)
  rw [Multiset.count_replicate_self] at hcnt
  have hcard := Multiset.count_le_card (normalize h) (UniqueFactorizationMonoid.normalizedFactors f)
  omega

end SquarefreePart

section MaxFactorMult

variable {K : Type*} [Field K]

/-- The maximum multiplicity of an irreducible factor of `f`, defined as the least positive
integer `e` such that `f` divides `squarefreePart f ^ e`. -/
@[expose]
noncomputable def maxFactorMult (f : K[X]) : ℕ :=
  sInf {e : ℕ | 0 < e ∧ f ∣ squarefreePart f ^ e}

/-- Definitional unfolding lemma for `maxFactorMult`. -/
theorem maxFactorMult_def (f : K[X]) :
    maxFactorMult f = sInf {e : ℕ | 0 < e ∧ f ∣ squarefreePart f ^ e} :=
  rfl

/-- For a nonzero polynomial `f`, `maxFactorMult f` is positive. -/
theorem maxFactorMult_pos {f : K[X]} (hf : f ≠ 0) : 0 < maxFactorMult f := by
  rw [maxFactorMult_def]
  have hne : {e : ℕ | 0 < e ∧ f ∣ squarefreePart f ^ e}.Nonempty := dvd_squarefreePart_pow hf
  exact (Nat.sInf_mem hne).1

/-- A nonzero polynomial divides `squarefreePart f ^ maxFactorMult f`. -/
theorem dvd_squarefreePart_pow_maxFactorMult {f : K[X]} (hf : f ≠ 0) :
    f ∣ squarefreePart f ^ maxFactorMult f := by
  rw [maxFactorMult_def]
  have hne : {e : ℕ | 0 < e ∧ f ∣ squarefreePart f ^ e}.Nonempty := dvd_squarefreePart_pow hf
  exact (Nat.sInf_mem hne).2

/-- A squarefree polynomial has `maxFactorMult f = 1`. -/
theorem maxFactorMult_eq_one_of_squarefree {f : K[X]} (hsq : Squarefree f) :
    maxFactorMult f = 1 := by
  have hpos : 0 < maxFactorMult f := maxFactorMult_pos hsq.ne_zero
  have hdvd : f ∣ squarefreePart f ^ 1 := by
    rw [pow_one]
    exact (associated_squarefreePart_of_squarefree hsq).symm.dvd
  have hle : maxFactorMult f ≤ 1 := by
    rw [maxFactorMult_def]
    exact Nat.sInf_le ⟨Nat.one_pos, hdvd⟩
  omega

/-- Every nonconstant polynomial has an irreducible factor appearing to the power
`maxFactorMult f`. -/
theorem exists_irreducible_pow_maxFactorMult_dvd {f : K[X]} (hf : 1 ≤ f.natDegree) :
    ∃ h : K[X], Irreducible h ∧ h ^ maxFactorMult f ∣ f := by
  have hf0 : f ≠ 0 := fun h0 => by simp [h0] at hf
  have hnu : ¬ IsUnit f := Polynomial.not_isUnit_of_natDegree_pos f hf
  have he_pos : 0 < maxFactorMult f := maxFactorMult_pos hf0
  have he_one_le : 1 ≤ maxFactorMult f := he_pos
  rcases eq_or_lt_of_le he_one_le with he1 | he_gt
  · obtain ⟨h, hh_irr, hh_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
    exact ⟨h, hh_irr, by simpa [← he1] using hh_dvd⟩
  · have hsub_pos : 0 < maxFactorMult f - 1 := Nat.sub_pos_of_lt he_gt
    have hnot_dvd : ¬ f ∣ squarefreePart f ^ (maxFactorMult f - 1) := by
      intro hdvd
      have hle : maxFactorMult f ≤ maxFactorMult f - 1 := by
        rw [maxFactorMult_def]
        exact Nat.sInf_le ⟨hsub_pos, hdvd⟩
      omega
    rw [dvd_squarefreePart_pow_iff_forall hf0] at hnot_dvd
    push Not at hnot_dvd
    rcases hnot_dvd with ⟨h, hh_irr, hh_pow⟩
    have hpow_eq : maxFactorMult f - 1 + 1 = maxFactorMult f := Nat.sub_add_cancel he_pos
    exact ⟨h, hh_irr, hpow_eq ▸ hh_pow⟩

/-- For any nonzero polynomial `f` and `n : ℕ`, `f ^ n` divides
`squarefreePart f ^ (n * maxFactorMult f)`. -/
theorem pow_dvd_squarefreePart_pow {f : K[X]} (hf : f ≠ 0) (n : ℕ) :
    f ^ n ∣ squarefreePart f ^ (n * maxFactorMult f) := by
  rw [mul_comm, pow_mul]
  exact pow_dvd_pow_of_dvd (dvd_squarefreePart_pow_maxFactorMult hf) n

/-- For a nonconstant polynomial `f` and `1 ≤ n`, `f ^ n` does not divide
`squarefreePart f ^ (n * maxFactorMult f - 1)`. -/
theorem not_pow_dvd_squarefreePart_pow_sub_one {f : K[X]} (hf : 1 ≤ f.natDegree) {n : ℕ}
    (hn : 1 ≤ n) : ¬ f ^ n ∣ squarefreePart f ^ (n * maxFactorMult f - 1) := by
  classical
  have hf0 : f ≠ 0 := fun h0 => by simp [h0] at hf
  obtain ⟨h, hh_irr, hh_pow⟩ := exists_irreducible_pow_maxFactorMult_dvd hf
  intro hdvd
  have hpow_h : h ^ (n * maxFactorMult f) ∣ f ^ n := by
    rw [mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd hh_pow n
  have hfull := hpow_h.trans hdvd
  have hne1 : h ^ (n * maxFactorMult f) ≠ 0 := pow_ne_zero _ hh_irr.ne_zero
  have hne2 : squarefreePart f ^ (n * maxFactorMult f - 1) ≠ 0 :=
    pow_ne_zero _ (squarefreePart_ne_zero hf0)
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hne1 hne2,
    hh_irr.normalizedFactors_pow, UniqueFactorizationMonoid.normalizedFactors_pow,
    Multiset.le_iff_count] at hfull
  have hcnt := hfull (normalize h)
  rw [Multiset.count_replicate_self, Multiset.count_nsmul] at hcnt
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors (squarefreePart f)).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      (squarefreePart_ne_zero hf0)).mp (squarefree_squarefreePart hf0)
  have hle1 :
      (UniqueFactorizationMonoid.normalizedFactors (squarefreePart f)).count (normalize h) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hnodup (normalize h)
  have hle : n * maxFactorMult f ≤ n * maxFactorMult f - 1 :=
    hcnt.trans (by simpa using Nat.mul_le_mul_left (n * maxFactorMult f - 1) hle1)
  have hpos : 1 ≤ n * maxFactorMult f := Nat.mul_pos hn (maxFactorMult_pos hf0)
  omega

end MaxFactorMult

section OrderPowerFormula

/-- Equivalence between `Nat.ceil (Real.logb p m) ≤ j` and `m ≤ p ^ j` for `1 < p` and `1 ≤ m`. -/
private theorem ceil_logb_le_iff {p m j : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    Nat.ceil (Real.logb p m) ≤ j ↔ m ≤ p ^ j := by
  have hp_real : (1 : ℝ) < p := by exact_mod_cast hp
  have hm_real : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Nat.ceil_le, Real.logb_le_iff_le_rpow hp_real hm_real, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

/-- `Nat.ceil (Real.logb p m)` satisfies `m ≤ p ^ k` and is the least natural number with this
property (when `1 < p` and `1 ≤ m`). -/
theorem ceil_logb_spec {p m : ℕ} (hp : 1 < p) (hm : 1 ≤ m) :
    m ≤ p ^ Nat.ceil (Real.logb p m) ∧
      ∀ j < Nat.ceil (Real.logb p m), p ^ j < m := by
  refine ⟨(ceil_logb_le_iff hp hm).mp le_rfl, fun j hj => ?_⟩
  by_contra hle
  push Not at hle
  exact not_lt_of_ge ((ceil_logb_le_iff hp hm).mpr hle) hj

/-- Any natural number `k` that is the least exponent with `m ≤ p ^ k` equals
`Nat.ceil (Real.logb p m)`. -/
theorem ceil_logb_eq_of_least {p m k : ℕ} (hp : 1 < p) (hm : 1 ≤ m)
    (hk_le : m ≤ p ^ k) (hk_min : ∀ j < k, p ^ j < m) :
    k = Nat.ceil (Real.logb p m) := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    exact not_lt_of_ge (ceil_logb_spec hp hm).1 (hk_min _ hlt)
  · exact (ceil_logb_le_iff hp hm).mpr hk_le

/-- Multiplicative order formula for `f ^ n` in terms of the least `k` with
`n * maxFactorMult f ≤ ringChar K ^ k`. -/
theorem polyOrder_pow_eq_mul_char_pow_of_least {K : Type*} [Field K] [Finite K] {f : K[X]}
    (hf : 1 ≤ f.natDegree) (hX : ¬ X ∣ f) {n k : ℕ} (hn : 1 ≤ n)
    (hk_le : n * maxFactorMult f ≤ ringChar K ^ k)
    (hk_min : ∀ j < k, ringChar K ^ j < n * maxFactorMult f) :
    polyOrder (f ^ n) = polyOrder (squarefreePart f) * ringChar K ^ k := by
  classical
  set p := ringChar K
  set f₀ := squarefreePart f
  set e := maxFactorMult f
  set E := polyOrder f₀
  have hp : p.Prime := CharP.prime_ringChar K
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hcharK : CharP K p := ringChar.charP K
  have hcharKX : CharP K[X] p := RingHom.charP Polynomial.C Polynomial.C_injective p
  have hf0 : f ≠ 0 := fun h0 => by simp [h0] at hf
  have hX0 : ¬ X ∣ f₀ := not_X_dvd_squarefreePart hX
  have hXn : ¬ X ∣ f ^ n := fun hd => hX (Polynomial.prime_X.dvd_of_dvd_pow hd)
  have hE_ndvd : ¬ p ∣ E :=
    not_ringChar_dvd_polyOrder_of_squarefree (squarefree_squarefreePart hf0) hX0
  have hcop : Nat.Coprime E (p ^ k) := ((hp.coprime_iff_not_dvd.mpr hE_ndvd).symm).pow_right k
  have hdvd_right : polyOrder (f ^ n) ∣ E * p ^ k := by
    rw [polyOrder_dvd_iff hXn]
    have hf₀_pow : f₀ ^ (p ^ k) ∣ X ^ (E * p ^ k) - 1 := by
      have h1 : f₀ ∣ X ^ E - 1 := dvd_X_pow_polyOrder_sub_one hX0
      have h2 := pow_dvd_pow_of_dvd h1 (p ^ k)
      rwa [sub_pow_char_pow, one_pow, ← pow_mul] at h2
    have hpow_le : f₀ ^ (n * e) ∣ f₀ ^ (p ^ k) := pow_dvd_pow f₀ hk_le
    exact (pow_dvd_squarefreePart_pow hf0 n).trans (hpow_le.trans hf₀_pow)
  have hdvd_left : E * p ^ k ∣ polyOrder (f ^ n) := by
    set s := polyOrder (f ^ n)
    have hs_pos : 0 < s := polyOrder_pos hXn
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_dvd : f ^ n ∣ X ^ s - 1 := dvd_X_pow_polyOrder_sub_one hXn
    have hE_dvd : E ∣ s := by
      rw [polyOrder_dvd_iff hX0]
      have hf₀_fn : f₀ ∣ f ^ n :=
        (squarefreePart_dvd f).trans (dvd_pow_self f (Nat.ne_of_gt hn))
      exact hf₀_fn.trans hs_dvd
    have hpk_dvd : p ^ k ∣ s := by
      set j := s.factorization p
      set t := ordCompl[p] s
      have hs_eq : s = t * p ^ j := by
        calc
          s = ordProj[p] s * ordCompl[p] s := (Nat.ordProj_mul_ordCompl_eq_self s p).symm
          _ = t * p ^ j := mul_comm _ _
      have ht_ndvd : ¬ p ∣ t := Nat.not_dvd_ordCompl hp hs_ne
      have hg_sep : Separable (X ^ t - (1 : K[X])) := by
        simpa using Polynomial.separable_X_pow_sub_C' p t (1 : K) ht_ndvd one_ne_zero
      have hg_sq : Squarefree (X ^ t - (1 : K[X])) := hg_sep.squarefree
      have hg_ne : (X ^ t - (1 : K[X])) ≠ 0 := hg_sq.ne_zero
      obtain ⟨h, hh_irr, hh_pow⟩ := exists_irreducible_pow_maxFactorMult_dvd hf
      have hh_dvd : h ^ (n * e) ∣ (X ^ t - (1 : K[X])) ^ (p ^ j) := by
        have h1 : h ^ (n * e) ∣ f ^ n := by
          rw [mul_comm, pow_mul]
          exact pow_dvd_pow_of_dvd hh_pow n
        have h2 : X ^ s - (1 : K[X]) = (X ^ t - (1 : K[X])) ^ (p ^ j) := by
          rw [hs_eq, pow_mul, ← (one_pow (p ^ j) : (1 : K[X]) ^ (p ^ j) = 1), ← sub_pow_char_pow]
          simp
        exact h1.trans (h2 ▸ hs_dvd)
      have hne_hpow : h ^ (n * e) ≠ 0 := pow_ne_zero _ hh_irr.ne_zero
      have hne_gpow : (X ^ t - (1 : K[X])) ^ (p ^ j) ≠ 0 := pow_ne_zero _ hg_ne
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          hne_hpow hne_gpow,
        hh_irr.normalizedFactors_pow, UniqueFactorizationMonoid.normalizedFactors_pow,
        Multiset.le_iff_count] at hh_dvd
      have hcnt := hh_dvd (normalize h)
      rw [Multiset.count_replicate_self, Multiset.count_nsmul] at hcnt
      have hnodup : (UniqueFactorizationMonoid.normalizedFactors (X ^ t - (1 : K[X]))).Nodup :=
        (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg_ne).mp hg_sq
      have hcnt_le :
          (UniqueFactorizationMonoid.normalizedFactors (X ^ t - (1 : K[X]))).count (normalize h) ≤
            1 :=
        Multiset.nodup_iff_count_le_one.mp hnodup (normalize h)
      have hne_le : n * e ≤ p ^ j := hcnt.trans (by simpa using Nat.mul_le_mul_left (p ^ j) hcnt_le)
      have hkj : k ≤ j := by
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge hne_le (hk_min j hlt)
      exact (pow_dvd_pow p hkj).trans (Nat.ordProj_dvd s p)
    exact hcop.mul_dvd_of_dvd_of_dvd hE_dvd hpk_dvd
  exact Nat.dvd_antisymm hdvd_right hdvd_left

/-- Over a finite field `K` of characteristic `p`, for any nonconstant polynomial `f : K[X]` not
divisible by `X` and any `n ≥ 1`, `polyOrder (f ^ n)` equals
`polyOrder (squarefreePart f) * p ^ Nat.ceil (Real.logb p (n * maxFactorMult f))`. -/
theorem polyOrder_pow_eq_mul_char_pow {K : Type*} [Field K] [Finite K] {f : K[X]}
    (hf : 1 ≤ f.natDegree) (hX : ¬ X ∣ f) {n : ℕ} (hn : 1 ≤ n) :
    polyOrder (f ^ n) =
      polyOrder (squarefreePart f) *
        ringChar K ^ Nat.ceil (Real.logb (ringChar K) (n * maxFactorMult f)) := by
  have hp : 1 < ringChar K := (CharP.prime_ringChar K).one_lt
  have hf0 : f ≠ 0 := fun h0 => by simp [h0] at hf
  have hne_pos : 1 ≤ n * maxFactorMult f := Nat.mul_pos hn (maxFactorMult_pos hf0)
  obtain ⟨hk_le, hk_min⟩ := ceil_logb_spec hp hne_pos
  rw [← Nat.cast_mul]
  exact polyOrder_pow_eq_mul_char_pow_of_least hf hX hn hk_le hk_min

end OrderPowerFormula

end Papers.arxiv_2502_19141
