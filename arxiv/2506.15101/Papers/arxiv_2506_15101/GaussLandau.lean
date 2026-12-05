module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Aguilera, "On the Modern
   Structure of the Gauss-Landau Theorem", arXiv:2506.15101, https://arxiv.org/abs/2506.15101.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Common-Base Prime Factorization and the Gauss–Landau Theorem

This module formalizes the common-base prime factorization of finite families of nonzero integers,
the prime-exponent characterizations of common divisors and common multiples, the two-number
`gcd * lcm = a * b` identity via prime exponents, the general Gauss–Landau theorem (both on
arbitrary finite sets and on `Fin`-indexed families), and the modern infinite-product and
prime-exponent-vector formulations using `Nat.nth Nat.Prime` and `finprod`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_15101

public section

/-! ### Common-base prime factorization -/

/-- The finite set of primes dividing at least one entry of the family `a` over `s`. -/
def involvedPrimes {ι : Type*} (s : Finset ι) (a : ι → ℕ) : Finset ℕ :=
  s.biUnion fun i ↦ (a i).primeFactors

/-- Definitional equation for `involvedPrimes`. -/
theorem involvedPrimes_def {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    involvedPrimes s a = s.biUnion fun i ↦ (a i).primeFactors := by
  rfl

/-- Membership in `involvedPrimes s a`. -/
@[simp]
theorem mem_involvedPrimes {ι : Type*} {s : Finset ι} {a : ι → ℕ} {p : ℕ} :
    p ∈ involvedPrimes s a ↔ ∃ i ∈ s, p ∈ (a i).primeFactors := by
  rw [involvedPrimes_def, Finset.mem_biUnion]

/-- Every element of `involvedPrimes s a` is prime. -/
theorem prime_of_mem_involvedPrimes {ι : Type*} {s : Finset ι} {a : ι → ℕ} {p : ℕ}
    (hp : p ∈ involvedPrimes s a) : p.Prime := by
  obtain ⟨i, _, hi⟩ := mem_involvedPrimes.mp hp
  exact Nat.prime_of_mem_primeFactors hi

private theorem eq_prod_of_primeFactors_subset {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hsub : n.primeFactors ⊆ P) : n = ∏ p ∈ P, p ^ n.factorization p := by
  have h1 : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    have hself := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at hself
    exact hself.symm
  conv_lhs => rw [h1]
  refine Finset.prod_subset hsub fun p _ hp ↦ ?_
  have hzero : n.factorization p = 0 := by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  rw [hzero, pow_zero]

/-- Common-base prime factorization for a finite family of nonzero natural numbers. -/
theorem eq_prod_involvedPrimes {ι : Type*} {s : Finset ι} {a : ι → ℕ}
    (ha : ∀ i ∈ s, a i ≠ 0) {i : ι} (hi : i ∈ s) :
    a i = ∏ p ∈ involvedPrimes s a, p ^ (a i).factorization p :=
  eq_prod_of_primeFactors_subset (ha i hi) fun _ hp ↦ mem_involvedPrimes.mpr ⟨i, hi, hp⟩

/-- For a nonzero natural number `n` and a prime `p`, the exponent of `p` in `n` is `0` if and
only if `p` does not divide `n`. -/
theorem factorization_eq_zero_iff_not_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    n.factorization p = 0 ↔ ¬ p ∣ n := by
  rw [hp.dvd_iff_one_le_factorization hn]
  omega

/-- Common-base prime factorization for a finite family of nonzero integers, separating the sign
from the prime-power product of the absolute value. -/
theorem int_eq_sign_mul_prod_involvedPrimes {ι : Type*} {s : Finset ι} {a : ι → ℤ}
    (ha : ∀ i ∈ s, a i ≠ 0) {i : ι} (hi : i ∈ s) :
    a i = (a i).sign *
      ∏ p ∈ involvedPrimes s (fun j ↦ (a j).natAbs),
        (p : ℤ) ^ (a i).natAbs.factorization p := by
  have hnat : ∀ j ∈ s, (a j).natAbs ≠ 0 := fun j hj ↦ Int.natAbs_ne_zero.mpr (ha j hj)
  have hprod := eq_prod_involvedPrimes hnat hi
  have hcast : ((a i).natAbs : ℤ) =
      ∏ p ∈ involvedPrimes s (fun j ↦ (a j).natAbs),
        (p : ℤ) ^ (a i).natAbs.factorization p := by
    conv_lhs => rw [hprod]
    push_cast
    rfl
  rw [← hcast, Int.sign_mul_natAbs]

private theorem prod_prime_pow_ne_zero {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (β : ℕ → ℕ) :
    (∏ p ∈ P, p ^ β p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero

/-- Uniqueness of exponents in a product over a finite set of primes: for `q ∈ P`, the
`q`-adic valuation of `∏ p ∈ P, p ^ β p` equals `β q`. -/
theorem factorization_eq_of_eq_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {a : ℕ} {β : ℕ → ℕ} (ha : a = ∏ p ∈ P, p ^ β p) {q : ℕ} (hq : q ∈ P) :
    a.factorization q = β q := by
  subst ha
  rw [Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero]
  change (Finsupp.applyAddHom q) (∑ p ∈ P, (p ^ β p).factorization) = β q
  rw [map_sum]
  trans ∑ p ∈ P, if p = q then β p else 0
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    change (p ^ β p).factorization q = _
    rw [(hP p hp).factorization_pow, Finsupp.single_apply]
  · simp [hq]

/-- For a prime product over `P`, every index `q ∉ P` has exponent `0` in the factorization. -/
theorem factorization_eq_zero_of_notMem_prod_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {a : ℕ} {β : ℕ → ℕ} (ha : a = ∏ p ∈ P, p ^ β p) {q : ℕ} (hq : q ∉ P) :
    a.factorization q = 0 := by
  subst ha
  rw [Nat.factorization_prod fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero]
  change (Finsupp.applyAddHom q) (∑ p ∈ P, (p ^ β p).factorization) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  change (p ^ β p).factorization q = 0
  rw [(hP p hp).factorization_pow, Finsupp.single_apply]
  have hne : p ≠ q := fun h ↦ hq (h ▸ hp)
  simp [hne]

/-! ### Common-divisor and common-multiple prime-exponent characterizations -/

/-- A nonzero natural number `d` divides every `a i` (`i ∈ s`, `s` nonempty) if and only if `d`
factors over `involvedPrimes s a` with each prime exponent bounded above by `(a i).factorization p`
for every `i ∈ s`. -/
theorem dvd_forall_iff_factorization_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    (∀ i ∈ s, d ∣ a i) ↔
      (d = ∏ p ∈ involvedPrimes s a, p ^ d.factorization p) ∧
        ∀ i ∈ s, ∀ p ∈ involvedPrimes s a, d.factorization p ≤ (a i).factorization p := by
  constructor
  · intro hdvd
    have hsub : d.primeFactors ⊆ involvedPrimes s a := by
      obtain ⟨i₀, hi₀⟩ := hs
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hp_dvd_a : p ∣ a i₀ := dvd_trans hp_dvd_d (hdvd i₀ hi₀)
      exact mem_involvedPrimes.mpr
        ⟨i₀, hi₀, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_a, ha i₀ hi₀⟩⟩
    refine ⟨eq_prod_of_primeFactors_subset hd hsub, fun i hi p _ ↦ ?_⟩
    exact (Nat.factorization_le_iff_dvd hd (ha i hi)).mpr (hdvd i hi) p
  · rintro ⟨hd_prod, hle⟩ i hi
    rw [← Nat.factorization_le_iff_dvd hd (ha i hi)]
    intro p
    by_cases hp : p ∈ involvedPrimes s a
    · exact hle i hi p hp
    · have hzero := factorization_eq_zero_of_notMem_prod_primes
        (fun q hq ↦ prime_of_mem_involvedPrimes hq) hd_prod hp
      rw [hzero]
      exact Nat.zero_le _

/-- A nonzero natural number `m` is divisible by every `a i` (`i ∈ s`) if and only if for every
`i ∈ s` and every `p ∈ involvedPrimes s a`, `(a i).factorization p ≤ m.factorization p`. -/
theorem forall_dvd_iff_factorization_ge {ι : Type*} {s : Finset ι}
    {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) {m : ℕ} (hm : m ≠ 0) :
    (∀ i ∈ s, a i ∣ m) ↔
      ∀ i ∈ s, ∀ p ∈ involvedPrimes s a, (a i).factorization p ≤ m.factorization p := by
  constructor
  · intro hdvd i hi p _
    exact (Nat.factorization_le_iff_dvd (ha i hi) hm).mpr (hdvd i hi) p
  · intro hle i hi
    rw [← Nat.factorization_le_iff_dvd (ha i hi) hm]
    intro p
    by_cases hp : p ∈ involvedPrimes s a
    · exact hle i hi p hp
    · have hp_not : p ∉ (a i).primeFactors := fun h ↦ hp (mem_involvedPrimes.mpr ⟨i, hi, h⟩)
      have hzero : (a i).factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      rw [hzero]
      exact Nat.zero_le _

/-- Direct maximality proof of the prime-exponent formula for `s.gcd a` over
`involvedPrimes s a`. -/
theorem gcd_eq_prod_involvedPrimes_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) :
    s.gcd a = ∏ p ∈ involvedPrimes s a, p ^ (s.inf' hs fun i ↦ (a i).factorization p) := by
  set P := involvedPrimes s a
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ prime_of_mem_involvedPrimes hp
  set D := ∏ p ∈ P, p ^ (s.inf' hs fun i ↦ (a i).factorization p)
  have hD_ne : D ≠ 0 := prod_prime_pow_ne_zero hP _
  have hD_fac : ∀ p ∈ P, D.factorization p = s.inf' hs fun i ↦ (a i).factorization p :=
    fun p hp ↦ factorization_eq_of_eq_prod_primes hP rfl hp
  have hD_dvd_all : ∀ i ∈ s, D ∣ a i := by
    rw [dvd_forall_iff_factorization_le hs ha hD_ne]
    refine ⟨?_, fun i hi p hp ↦ ?_⟩
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [hD_fac p hp]
    · rw [hD_fac p hp]
      exact Finset.inf'_le _ hi
  have hD_dvd_gcd : D ∣ s.gcd a := Finset.dvd_gcd hD_dvd_all
  have hgcd_ne : s.gcd a ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hs
    intro h0
    have h1 : s.gcd a ∣ a i₀ := Finset.gcd_dvd hi₀
    rw [h0, zero_dvd_iff] at h1
    exact ha i₀ hi₀ h1
  have hgcd_all : ∀ i ∈ s, s.gcd a ∣ a i := fun _ hi ↦ Finset.gcd_dvd hi
  obtain ⟨hgcd_prod, hgcd_le⟩ := (dvd_forall_iff_factorization_le hs ha hgcd_ne).mp hgcd_all
  have hgcd_dvd_D : s.gcd a ∣ D := by
    rw [← Nat.factorization_le_iff_dvd hgcd_ne hD_ne]
    intro p
    by_cases hp : p ∈ P
    · rw [hD_fac p hp]
      exact Finset.le_inf' hs _ fun i hi ↦ hgcd_le i hi p hp
    · rw [factorization_eq_zero_of_notMem_prod_primes hP hgcd_prod hp]
      exact Nat.zero_le _
  exact Nat.dvd_antisymm hgcd_dvd_D hD_dvd_gcd

/-- Direct minimality proof of the prime-exponent formula for `s.lcm a` over
`involvedPrimes s a`. -/
theorem lcm_eq_prod_involvedPrimes_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) :
    s.lcm a = ∏ p ∈ involvedPrimes s a, p ^ (s.sup' hs fun i ↦ (a i).factorization p) := by
  set P := involvedPrimes s a
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ prime_of_mem_involvedPrimes hp
  set M := ∏ p ∈ P, p ^ (s.sup' hs fun i ↦ (a i).factorization p)
  have hM_ne : M ≠ 0 := prod_prime_pow_ne_zero hP _
  have hM_fac : ∀ p ∈ P, M.factorization p = s.sup' hs fun i ↦ (a i).factorization p :=
    fun p hp ↦ factorization_eq_of_eq_prod_primes hP rfl hp
  have hall_dvd_M : ∀ i ∈ s, a i ∣ M := by
    rw [forall_dvd_iff_factorization_ge ha hM_ne]
    intro i hi p hp
    rw [hM_fac p hp]
    exact Finset.le_sup' (fun j ↦ (a j).factorization p) hi
  have hlcm_dvd_M : s.lcm a ∣ M := Finset.lcm_dvd hall_dvd_M
  have hlcm_ne : s.lcm a ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hlcm_dvd_M
    exact hM_ne hlcm_dvd_M
  have hall_dvd_lcm : ∀ i ∈ s, a i ∣ s.lcm a := fun _ hi ↦ Finset.dvd_lcm hi
  have hlcm_ge := (forall_dvd_iff_factorization_ge ha hlcm_ne).mp hall_dvd_lcm
  have hM_dvd_lcm : M ∣ s.lcm a := by
    rw [← Nat.factorization_le_iff_dvd hM_ne hlcm_ne]
    intro p
    by_cases hp : p ∈ P
    · rw [hM_fac p hp]
      exact Finset.sup'_le hs _ fun i hi ↦ hlcm_ge i hi p hp
    · rw [factorization_eq_zero_of_notMem_prod_primes hP rfl hp]
      exact Nat.zero_le _
  exact Nat.dvd_antisymm hlcm_dvd_M hM_dvd_lcm

/-- Prime-exponent characterization of `s.gcd a` for a nonempty family of nonzero natural
numbers. -/
theorem factorization_finset_gcd {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) (p : ℕ) :
    (s.gcd a).factorization p = s.inf' hs fun i ↦ (a i).factorization p := by
  have hP : ∀ q ∈ involvedPrimes s a, q.Prime := fun _ hq ↦ prime_of_mem_involvedPrimes hq
  have hgcd := gcd_eq_prod_involvedPrimes_inf' hs ha
  by_cases hp : p ∈ involvedPrimes s a
  · exact factorization_eq_of_eq_prod_primes hP hgcd hp
  · rw [factorization_eq_zero_of_notMem_prod_primes hP hgcd hp]
    symm
    rcases hs with ⟨i₀, hi₀⟩
    refine Nat.eq_zero_of_le_zero ?_
    have hle : (s.inf' ⟨i₀, hi₀⟩ fun i ↦ (a i).factorization p) ≤ (a i₀).factorization p :=
      Finset.inf'_le _ hi₀
    have hzero : (a i₀).factorization p = 0 := by
      have hp_not : p ∉ (a i₀).primeFactors := fun h ↦ hp (mem_involvedPrimes.mpr ⟨i₀, hi₀, h⟩)
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    rwa [hzero] at hle

/-- Prime-exponent characterization of `s.lcm a` for a nonempty family of nonzero natural
numbers. -/
theorem factorization_finset_lcm {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ} (ha : ∀ i ∈ s, a i ≠ 0) (p : ℕ) :
    (s.lcm a).factorization p = s.sup' hs fun i ↦ (a i).factorization p := by
  have hP : ∀ q ∈ involvedPrimes s a, q.Prime := fun _ hq ↦ prime_of_mem_involvedPrimes hq
  have hlcm := lcm_eq_prod_involvedPrimes_sup' hs ha
  by_cases hp : p ∈ involvedPrimes s a
  · exact factorization_eq_of_eq_prod_primes hP hlcm hp
  · rw [factorization_eq_zero_of_notMem_prod_primes hP hlcm hp]
    symm
    refine Nat.eq_zero_of_le_zero (Finset.sup'_le hs _ fun i hi ↦ ?_)
    have hp_not : p ∉ (a i).primeFactors := fun h ↦ hp (mem_involvedPrimes.mpr ⟨i, hi, h⟩)
    have hzero : (a i).factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    exact hzero.le

/-! ### The Gauss–Landau theorem -/

/-- The Gauss–Landau theorem for the greatest common divisor of a nonempty finite family of
positive integers expressed over a common finite set of primes `P`. -/
theorem gauss_landau_gcd {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {a : ι → ℕ} {β : ι → ℕ → ℕ}
    (ha : ∀ i ∈ s, a i = ∏ p ∈ P, p ^ β i p) :
    s.gcd a = ∏ p ∈ P, p ^ (s.inf' hs fun i ↦ β i p) := by
  have hne : ∀ i ∈ s, a i ≠ 0 := fun i hi ↦ by
    rw [ha i hi]
    exact prod_prime_pow_ne_zero hP _
  have hsub : involvedPrimes s a ⊆ P := by
    intro p hp
    by_contra hpP
    obtain ⟨i, hi, hip⟩ := mem_involvedPrimes.mp hp
    have hzero := factorization_eq_zero_of_notMem_prod_primes hP (ha i hi) hpP
    have hpos : (a i).factorization p ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hpos hzero
  rw [gcd_eq_prod_involvedPrimes_inf' hs hne]
  have hcongr :
      ∏ p ∈ involvedPrimes s a, p ^ (s.inf' hs fun i ↦ (a i).factorization p) =
        ∏ p ∈ involvedPrimes s a, p ^ (s.inf' hs fun i ↦ β i p) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    congr 1
    refine Finset.inf'_congr hs rfl fun i hi ↦ ?_
    exact factorization_eq_of_eq_prod_primes hP (ha i hi) (hsub hp)
  rw [hcongr]
  refine Finset.prod_subset hsub fun p hpP hp_not ↦ ?_
  have ⟨i₀, hi₀⟩ := hs
  have hzero_i₀ : β i₀ p = 0 := by
    rw [← factorization_eq_of_eq_prod_primes hP (ha i₀ hi₀) hpP]
    have hnot : p ∉ (a i₀).primeFactors := fun h ↦ hp_not (mem_involvedPrimes.mpr ⟨i₀, hi₀, h⟩)
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  have hinf0 : (s.inf' hs fun i ↦ β i p) = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    calc (s.inf' hs fun i ↦ β i p) ≤ β i₀ p := Finset.inf'_le _ hi₀
      _ = 0 := hzero_i₀
  rw [hinf0, pow_zero]

/-- The Gauss–Landau theorem for the least common multiple of a nonempty finite family of
positive integers expressed over a common finite set of primes `P`. -/
theorem gauss_landau_lcm {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {a : ι → ℕ} {β : ι → ℕ → ℕ}
    (ha : ∀ i ∈ s, a i = ∏ p ∈ P, p ^ β i p) :
    s.lcm a = ∏ p ∈ P, p ^ (s.sup' hs fun i ↦ β i p) := by
  have hne : ∀ i ∈ s, a i ≠ 0 := fun i hi ↦ by
    rw [ha i hi]
    exact prod_prime_pow_ne_zero hP _
  have hsub : involvedPrimes s a ⊆ P := by
    intro p hp
    by_contra hpP
    obtain ⟨i, hi, hip⟩ := mem_involvedPrimes.mp hp
    have hzero := factorization_eq_zero_of_notMem_prod_primes hP (ha i hi) hpP
    have hpos : (a i).factorization p ≠ 0 := by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
    exact hpos hzero
  rw [lcm_eq_prod_involvedPrimes_sup' hs hne]
  have hcongr :
      ∏ p ∈ involvedPrimes s a, p ^ (s.sup' hs fun i ↦ (a i).factorization p) =
        ∏ p ∈ involvedPrimes s a, p ^ (s.sup' hs fun i ↦ β i p) := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    congr 1
    refine Finset.sup'_congr hs rfl fun i hi ↦ ?_
    exact factorization_eq_of_eq_prod_primes hP (ha i hi) (hsub hp)
  rw [hcongr]
  refine Finset.prod_subset hsub fun p hpP hp_not ↦ ?_
  have hsup0 : (s.sup' hs fun i ↦ β i p) = 0 := by
    refine Nat.eq_zero_of_le_zero (Finset.sup'_le hs _ fun i hi ↦ ?_)
    rw [← factorization_eq_of_eq_prod_primes hP (ha i hi) hpP]
    have hnot : p ∉ (a i).primeFactors := fun h ↦ hp_not (mem_involvedPrimes.mpr ⟨i, hi, h⟩)
    have hzero : (a i).factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    exact hzero.le
  rw [hsup0, pow_zero]

/-! ### The two-number case -/

/-- Two-number Gauss–Landau formula for `Nat.gcd`. -/
theorem gcd_eq_prod_min {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {a b : ℕ} {α β : ℕ → ℕ}
    (ha : a = ∏ p ∈ P, p ^ α p) (hb : b = ∏ p ∈ P, p ^ β p) :
    Nat.gcd a b = ∏ p ∈ P, p ^ min (α p) (β p) := by
  let f : Bool → ℕ := fun x ↦ if x then a else b
  let e : Bool → ℕ → ℕ := fun x ↦ if x then α else β
  have hne : (Finset.univ : Finset Bool).Nonempty := ⟨true, Finset.mem_univ _⟩
  have hf : ∀ x ∈ (Finset.univ : Finset Bool), f x = ∏ p ∈ P, p ^ e x p := by
    intro x _
    cases x <;> simpa [f, e] using ‹_›
  have hgl := gauss_landau_gcd hne hP hf
  have hgcd : (Finset.univ : Finset Bool).gcd f = Nat.gcd a b := by
    rw [show (Finset.univ : Finset Bool) = {true, false} by decide]
    simp [f, Finset.gcd_insert, Finset.gcd_singleton]
    rfl
  rw [hgcd] at hgl
  rw [hgl]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have h1 : (Finset.univ : Finset Bool) = {true, false} := by decide
  simp [e, h1]

/-- Two-number Gauss–Landau formula for `Nat.lcm`. -/
theorem lcm_eq_prod_max {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {a b : ℕ} {α β : ℕ → ℕ}
    (ha : a = ∏ p ∈ P, p ^ α p) (hb : b = ∏ p ∈ P, p ^ β p) :
    Nat.lcm a b = ∏ p ∈ P, p ^ max (α p) (β p) := by
  let f : Bool → ℕ := fun x ↦ if x then a else b
  let e : Bool → ℕ → ℕ := fun x ↦ if x then α else β
  have hne : (Finset.univ : Finset Bool).Nonempty := ⟨true, Finset.mem_univ _⟩
  have hf : ∀ x ∈ (Finset.univ : Finset Bool), f x = ∏ p ∈ P, p ^ e x p := by
    intro x _
    cases x <;> simpa [f, e] using ‹_›
  have hgl := gauss_landau_lcm hne hP hf
  have hlcm : (Finset.univ : Finset Bool).lcm f = Nat.lcm a b := by
    rw [show (Finset.univ : Finset Bool) = {true, false} by decide]
    simp [f, Finset.lcm_insert, Finset.lcm_singleton]
    rfl
  rw [hlcm] at hgl
  rw [hgl]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have h1 : (Finset.univ : Finset Bool) = {true, false} := by decide
  simp [e, h1]

/-- The classical identity `gcd a b * lcm a b = a * b`, proved by multiplying the prime-exponent
products and using `min α β + max α β = α + β`. -/
theorem gcd_mul_lcm_via_exponents {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.gcd a b * Nat.lcm a b = a * b := by
  set P := a.primeFactors ∪ b.primeFactors
  have hP : ∀ p ∈ P, p.Prime := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact Nat.prime_of_mem_primeFactors h1
    · exact Nat.prime_of_mem_primeFactors h2
  have ha_prod : a = ∏ p ∈ P, p ^ a.factorization p :=
    eq_prod_of_primeFactors_subset ha.ne' Finset.subset_union_left
  have hb_prod : b = ∏ p ∈ P, p ^ b.factorization p :=
    eq_prod_of_primeFactors_subset hb.ne' Finset.subset_union_right
  rw [gcd_eq_prod_min hP ha_prod hb_prod, lcm_eq_prod_max hP ha_prod hb_prod]
  calc (∏ p ∈ P, p ^ min (a.factorization p) (b.factorization p)) *
        (∏ p ∈ P, p ^ max (a.factorization p) (b.factorization p))
      = ∏ p ∈ P, p ^ min (a.factorization p) (b.factorization p) *
          p ^ max (a.factorization p) (b.factorization p) := by
        rw [Finset.prod_mul_distrib]
    _ = ∏ p ∈ P, p ^ (min (a.factorization p) (b.factorization p) +
          max (a.factorization p) (b.factorization p)) := by
        refine Finset.prod_congr rfl fun p _ ↦ (pow_add _ _ _).symm
    _ = ∏ p ∈ P, p ^ (a.factorization p + b.factorization p) := by
        refine Finset.prod_congr rfl fun p _ ↦ by rw [min_add_max]
    _ = ∏ p ∈ P, p ^ a.factorization p * p ^ b.factorization p := by
        refine Finset.prod_congr rfl fun p _ ↦ pow_add _ _ _
    _ = (∏ p ∈ P, p ^ a.factorization p) * (∏ p ∈ P, p ^ b.factorization p) := by
        rw [Finset.prod_mul_distrib]
    _ = a * b := by rw [← ha_prod, ← hb_prod]

/-! ### Indexed `Fin` form of the Gauss–Landau theorem -/

/-- Indexed `Fin`-family form of the Gauss–Landau theorem for `n > 0` positive integers factored
over `k` distinct primes `p : Fin k → ℕ`. -/
theorem gauss_landau_fin {n k : ℕ} (hn : 0 < n)
    {p : Fin k → ℕ} (hp_prime : ∀ j, (p j).Prime) (hp_inj : Function.Injective p)
    {a : Fin n → ℕ} {β : Fin n → Fin k → ℕ}
    (ha : ∀ i, a i = ∏ j : Fin k, (p j) ^ β i j) :
    Finset.univ.gcd a =
      ∏ j : Fin k,
        (p j) ^ (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ β i j) ∧
    Finset.univ.lcm a =
      ∏ j : Fin k,
        (p j) ^ (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i ↦ β i j) := by
  classical
  set hs : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  set P : Finset ℕ := Finset.univ.image p
  have hP : ∀ q ∈ P, q.Prime := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp_prime j
  let β' : Fin n → ℕ → ℕ := fun i q ↦
    if h : ∃ j : Fin k, p j = q then β i h.choose else 0
  have hβ'_apply : ∀ (i : Fin n) (j : Fin k), β' i (p j) = β i j := by
    intro i j
    have hex : ∃ j' : Fin k, p j' = p j := ⟨j, rfl⟩
    simp only [β', dite_eq_left hex]
    have hch : hex.choose = j := hp_inj hex.choose_spec
    rw [hch]
  have ha' : ∀ i ∈ (Finset.univ : Finset (Fin n)), a i = ∏ q ∈ P, q ^ β' i q := by
    intro i _
    rw [ha i, Finset.prod_image (fun x _ y _ hxy ↦ hp_inj hxy)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hβ'_apply i j]
  constructor
  · rw [gauss_landau_gcd hs hP ha', Finset.prod_image (fun x _ y _ hxy ↦ hp_inj hxy)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    exact Finset.inf'_congr hs rfl fun i _ ↦ hβ'_apply i j
  · rw [gauss_landau_lcm hs hP ha', Finset.prod_image (fun x _ y _ hxy ↦ hp_inj hxy)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    exact Finset.sup'_congr hs rfl fun i _ ↦ hβ'_apply i j

/-! ### Modern prime-exponent-vector and infinite-product formulation -/

/-- The prime exponent vector of a natural number `a`, sending index `j : ℕ` to the exponent of
the `j`-th prime `Nat.nth Nat.Prime j` in `a`. -/
noncomputable def primeExponentVec (a : ℕ) : ℕ → ℕ :=
  fun j ↦ a.factorization (Nat.nth Nat.Prime j)

/-- Definitional equation for `primeExponentVec`. -/
theorem primeExponentVec_def (a : ℕ) :
    primeExponentVec a = fun j ↦ a.factorization (Nat.nth Nat.Prime j) := by
  rfl

/-- Evaluation of `primeExponentVec a` at index `j`. -/
@[simp]
theorem primeExponentVec_apply (a j : ℕ) :
    primeExponentVec a j = a.factorization (Nat.nth Nat.Prime j) := by
  rfl

private theorem mulSupport_prime_pow_subset {f : ℕ → ℕ} {P : Finset ℕ}
    (hf : ∀ p, p ∉ P → f p = 0) :
    Function.mulSupport (fun p : ℕ ↦ p ^ f p) ⊆ (P : Set ℕ) := by
  intro p hp
  by_contra hpP
  simp only [Function.mem_mulSupport, hf p hpP, pow_zero, ne_eq, not_true_eq_false] at hp

private theorem finprod_prime_pow_eq_finset_prod {f : ℕ → ℕ} {P : Finset ℕ}
    (hf : ∀ p, p ∉ P → f p = 0) :
    (∏ᶠ p : ℕ, p ^ f p) = ∏ p ∈ P, p ^ f p :=
  finprod_eq_prod_of_mulSupport_subset _ (mulSupport_prime_pow_subset hf)

private theorem finprod_nth_prime_pow_eq_finset_prod {f : ℕ → ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hf : ∀ p, p ∉ P → f p = 0) :
    (∏ᶠ j : ℕ, (Nat.nth Nat.Prime j) ^ f (Nat.nth Nat.Prime j)) = ∏ p ∈ P, p ^ f p := by
  have hinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  set J : Finset ℕ := P.image (Nat.count Nat.Prime)
  have hsub : Function.mulSupport
      (fun j : ℕ ↦ (Nat.nth Nat.Prime j) ^ f (Nat.nth Nat.Prime j)) ⊆ (J : Set ℕ) := by
    intro j hj
    simp only [Function.mem_mulSupport] at hj
    have hmemP : Nat.nth Nat.Prime j ∈ P := by
      by_contra hnot
      rw [hf _ hnot, pow_zero] at hj
      exact hj rfl
    have hcount : Nat.count Nat.Prime (Nat.nth Nat.Prime j) = j :=
      Nat.count_nth_of_infinite hinf j
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨Nat.nth Nat.Prime j, hmemP, hcount⟩)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  refine Finset.prod_nbij' (Nat.nth Nat.Prime) (Nat.count Nat.Prime) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hj
    rwa [Nat.nth_count (hP p hpP)]
  · intro p hpP
    exact Finset.mem_image.mpr ⟨p, hpP, rfl⟩
  · intro j _
    exact Nat.count_nth_of_infinite hinf j
  · intro p hpP
    exact Nat.nth_count (hP p hpP)
  · intro _ _
    rfl

/-- Infinite-product prime factorization of a positive integer over all natural numbers. -/
theorem eq_finprod_prime {a : ℕ} (ha : 0 < a) :
    a = ∏ᶠ p : ℕ, p ^ a.factorization p := by
  have hsupp : ∀ p, p ∉ a.primeFactors → a.factorization p = 0 := fun p hp ↦ by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  rw [finprod_prime_pow_eq_finset_prod hsupp]
  exact eq_prod_of_primeFactors_subset ha.ne' Finset.Subset.rfl

/-- Infinite-product prime factorization of a positive integer indexed by `Nat.nth Nat.Prime` and
`primeExponentVec`. -/
theorem eq_finprod_nth_prime {a : ℕ} (ha : 0 < a) :
    a = ∏ᶠ j : ℕ, (Nat.nth Nat.Prime j) ^ primeExponentVec a j := by
  have hP : ∀ p ∈ a.primeFactors, p.Prime := fun _ hp ↦ Nat.prime_of_mem_primeFactors hp
  have hsupp : ∀ p, p ∉ a.primeFactors → a.factorization p = 0 := fun p hp ↦ by
    rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
  simp only [primeExponentVec_apply]
  rw [finprod_nth_prime_pow_eq_finset_prod hP hsupp]
  exact eq_prod_of_primeFactors_subset ha.ne' Finset.Subset.rfl

/-- Modern infinite-product Gauss–Landau theorem for `s.gcd a`, indexed by the sequence of all
primes `Nat.nth Nat.Prime`. -/
theorem gauss_landau_modern_gcd {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ} (ha : ∀ i ∈ s, 0 < a i) :
    s.gcd a =
      ∏ᶠ j : ℕ, (Nat.nth Nat.Prime j) ^ (s.inf' hs fun i ↦ primeExponentVec (a i) j) := by
  have hne : ∀ i ∈ s, a i ≠ 0 := fun i hi ↦ (ha i hi).ne'
  have hP : ∀ p ∈ involvedPrimes s a, p.Prime := fun _ hp ↦ prime_of_mem_involvedPrimes hp
  have hsupp : ∀ p, p ∉ involvedPrimes s a →
      (s.inf' hs fun i ↦ (a i).factorization p) = 0 := by
    intro p hp
    have ⟨i₀, hi₀⟩ := hs
    refine Nat.eq_zero_of_le_zero ?_
    have hnot : p ∉ (a i₀).primeFactors := fun h ↦ hp (mem_involvedPrimes.mpr ⟨i₀, hi₀, h⟩)
    have h0 : (a i₀).factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    calc (s.inf' hs fun i ↦ (a i).factorization p) ≤ (a i₀).factorization p :=
          Finset.inf'_le _ hi₀
      _ = 0 := h0
  simp only [primeExponentVec_apply]
  rw [finprod_nth_prime_pow_eq_finset_prod hP hsupp]
  exact gcd_eq_prod_involvedPrimes_inf' hs hne

/-- Modern infinite-product Gauss–Landau theorem for `s.lcm a`, indexed by the sequence of all
primes `Nat.nth Nat.Prime`. -/
theorem gauss_landau_modern_lcm {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ} (ha : ∀ i ∈ s, 0 < a i) :
    s.lcm a =
      ∏ᶠ j : ℕ, (Nat.nth Nat.Prime j) ^ (s.sup' hs fun i ↦ primeExponentVec (a i) j) := by
  have hne : ∀ i ∈ s, a i ≠ 0 := fun i hi ↦ (ha i hi).ne'
  have hP : ∀ p ∈ involvedPrimes s a, p.Prime := fun _ hp ↦ prime_of_mem_involvedPrimes hp
  have hsupp : ∀ p, p ∉ involvedPrimes s a →
      (s.sup' hs fun i ↦ (a i).factorization p) = 0 := by
    intro p hp
    refine Nat.eq_zero_of_le_zero (Finset.sup'_le hs _ fun i hi ↦ ?_)
    have hnot : p ∉ (a i).primeFactors := fun h ↦ hp (mem_involvedPrimes.mpr ⟨i, hi, h⟩)
    have h0 : (a i).factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    exact h0.le
  simp only [primeExponentVec_apply]
  rw [finprod_nth_prime_pow_eq_finset_prod hP hsupp]
  exact lcm_eq_prod_involvedPrimes_sup' hs hne

/-- Modern infinite-product Gauss–Landau theorem for `s.gcd a`, written directly as a `finprod`
over all `p : ℕ`. -/
theorem gauss_landau_finprod_gcd {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ} (ha : ∀ i ∈ s, 0 < a i) :
    s.gcd a = ∏ᶠ p : ℕ, p ^ (s.inf' hs fun i ↦ (a i).factorization p) := by
  have hne : ∀ i ∈ s, a i ≠ 0 := fun i hi ↦ (ha i hi).ne'
  have hsupp : ∀ p, p ∉ involvedPrimes s a →
      (s.inf' hs fun i ↦ (a i).factorization p) = 0 := by
    intro p hp
    have ⟨i₀, hi₀⟩ := hs
    refine Nat.eq_zero_of_le_zero ?_
    have hnot : p ∉ (a i₀).primeFactors := fun h ↦ hp (mem_involvedPrimes.mpr ⟨i₀, hi₀, h⟩)
    have h0 : (a i₀).factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    calc (s.inf' hs fun i ↦ (a i).factorization p) ≤ (a i₀).factorization p :=
          Finset.inf'_le _ hi₀
      _ = 0 := h0
  rw [finprod_prime_pow_eq_finset_prod hsupp]
  exact gcd_eq_prod_involvedPrimes_inf' hs hne

/-- Modern infinite-product Gauss–Landau theorem for `s.lcm a`, written directly as a `finprod`
over all `p : ℕ`. -/
theorem gauss_landau_finprod_lcm {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {a : ι → ℕ} (ha : ∀ i ∈ s, 0 < a i) :
    s.lcm a = ∏ᶠ p : ℕ, p ^ (s.sup' hs fun i ↦ (a i).factorization p) := by
  have hne : ∀ i ∈ s, a i ≠ 0 := fun i hi ↦ (ha i hi).ne'
  have hsupp : ∀ p, p ∉ involvedPrimes s a →
      (s.sup' hs fun i ↦ (a i).factorization p) = 0 := by
    intro p hp
    refine Nat.eq_zero_of_le_zero (Finset.sup'_le hs _ fun i hi ↦ ?_)
    have hnot : p ∉ (a i).primeFactors := fun h ↦ hp (mem_involvedPrimes.mpr ⟨i, hi, h⟩)
    have h0 : (a i).factorization p = 0 := by
      rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
    exact h0.le
  rw [finprod_prime_pow_eq_finset_prod hsupp]
  exact lcm_eq_prod_involvedPrimes_sup' hs hne

/-- Two-number `finprod` form of the Gauss–Landau formula for `Nat.gcd`. -/
theorem gcd_eq_finprod_min {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.gcd a b = ∏ᶠ p : ℕ, p ^ min (a.factorization p) (b.factorization p) := by
  have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  rw [eq_finprod_prime hpos]
  congr 1
  ext p
  rw [Nat.factorization_gcd ha.ne' hb.ne', Finsupp.inf_apply]

/-- Two-number `finprod` form of the Gauss–Landau formula for `Nat.lcm`. -/
theorem lcm_eq_finprod_max {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Nat.lcm a b = ∏ᶠ p : ℕ, p ^ max (a.factorization p) (b.factorization p) := by
  have hpos : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  rw [eq_finprod_prime hpos]
  congr 1
  ext p
  rw [Nat.factorization_lcm ha.ne' hb.ne', Finsupp.sup_apply]

end

end Papers.arxiv_2506_15101
