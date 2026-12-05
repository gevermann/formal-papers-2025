module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dar-jen Chang, Suranjan Gautam,
   "Correctness of Extended RSA Public Key Cryptosystem", arXiv:2512.24531 (v1),
   https://arxiv.org/abs/2512.24531v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Preliminary Number Theory, Totient Sets, and the Φ-Set

This module formalizes the number-theoretic foundations, the reduced residue set
$\phi\text{-set}(N)$, Euler's totient function $\phi(N)$, the extended residue set
$\Phi\text{-set}(N)$ and its cardinality $\Phi(N)$, and Euler's totient theorem from Sections 2, 3,
4, and 5 of Dar-jen Chang and Suranjan Gautam, *"Correctness of Extended RSA Public Key
Cryptosystem"* (`arXiv:2512.24531v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2512_24531.nat_div_add_mod`, `Papers.arxiv_2512_24531.int_ediv_add_emod`:
  Euclidean division and remainder relations with divisibility characterization.
- `Papers.arxiv_2512_24531.factorization_theorem_exists`,
  `Papers.arxiv_2512_24531.factorization_theorem_unique`: existence and uniqueness of the prime
  power factorization of an integer $N > 1$ (Fundamental Theorem of Arithmetic).
- `Papers.arxiv_2512_24531.dvd_iff_primeFactors_subset_and_factorization_le`,
  `Papers.arxiv_2512_24531.divisor_prod_primeFactors_eq`,
  `Papers.arxiv_2512_24531.divisor_factorization_le`: prime-exponent characterization of divisors.
- `Papers.arxiv_2512_24531.product_of_divisors`,
  `Papers.arxiv_2512_24531.product_of_divisors_int`: coprime divisors have their product divide
  any common multiple.
- `Papers.arxiv_2512_24531.coprime_of_divisors`,
  `Papers.arxiv_2512_24531.coprime_of_divisors_int`: divisors of coprime integers are coprime.
- `Papers.arxiv_2512_24531.gcd_mul_le`, `Papers.arxiv_2512_24531.gcd_mul_eq_of_coprime`,
  `Papers.arxiv_2512_24531.product_of_gcd`: submultiplicativity and coprime multiplicativity of
  $\gcd(m, P Q)$.
- `Papers.arxiv_2512_24531.nat_modEq_iff_mod_eq`,
  `Papers.arxiv_2512_24531.int_modEq_iff_emod_eq`,
  `Papers.arxiv_2512_24531.int_modEq_iff_dvd_sub`,
  `Papers.arxiv_2512_24531.nat_modEq_iff_dvd_sub`: remainder and divisibility characterizations of
  modular congruence.
- `Papers.arxiv_2512_24531.congruence_theorem`,
  `Papers.arxiv_2512_24531.congruence_theorem_int`: splitting a congruence modulo $N = P Q$ with
  $\gcd(P, Q) = 1$ into congruences modulo $P$ and modulo $Q$.
- `Papers.arxiv_2512_24531.phiSet`, `Papers.arxiv_2512_24531.phiSetEquivUnits`,
  `Papers.arxiv_2512_24531.phiSetEquivUnits_coe`,
  `Papers.arxiv_2512_24531.card_phiSet_eq_totient`: the $\phi\text{-set}(N)$, its bijection with
  the multiplicative group of units $(\mathbb{Z}/N\mathbb{Z})^\times$, and its cardinality
  $\phi(N)$.
- `Papers.arxiv_2512_24531.euler_totient_prime`,
  `Papers.arxiv_2512_24531.euler_totient_prod_primes`,
  `Papers.arxiv_2512_24531.euler_totient_prod_indexed_primes`,
  `Papers.arxiv_2512_24531.euler_totient_mul_prod_one_sub_inv`,
  `Papers.arxiv_2512_24531.euler_totient_prod_prime_pow_rat`,
  `Papers.arxiv_2512_24531.corollary_euler_totient`: evaluation formulas and multiplicativity of
  Euler's totient function.
- `Papers.arxiv_2512_24531.bigPhiSet`, `Papers.arxiv_2512_24531.bigPhi`,
  `Papers.arxiv_2512_24531.gcd_div_gcd_eq_one_of_mem_bigPhiSet`,
  `Papers.arxiv_2512_24531.phiSet_subset_bigPhiSet`,
  `Papers.arxiv_2512_24531.totient_le_bigPhi`: the extended residue set $\Phi\text{-set}(N)$, its
  counting function $\Phi(N)$, the coprimality property $\gcd(m, N / \gcd(m, N)) = 1$, and the
  inclusion $\phi\text{-set}(N) \subseteq \Phi\text{-set}(N)$.
- `Papers.arxiv_2512_24531.bigPhiSet_eq_Icc_of_squarefree`,
  `Papers.arxiv_2512_24531.bigPhi_eq_of_squarefree`,
  `Papers.arxiv_2512_24531.phi_set_theorem_finset`,
  `Papers.arxiv_2512_24531.phi_set_theorem`,
  `Papers.arxiv_2512_24531.bigPhiSet_eq_Icc_iff_squarefree`,
  `Papers.arxiv_2512_24531.bigPhi_eq_self_iff_squarefree`: characterization of when
  $\Phi\text{-set}(N) = \{1, \ldots, N\}$ and $\Phi(N) = N$.
- `Papers.arxiv_2512_24531.euler_theorem`,
  `Papers.arxiv_2512_24531.euler_theorem_of_mem_phiSet`: Euler's totient theorem
  $m^{\phi(N)} \equiv 1 \pmod{N}$ for $\gcd(m, N) = 1$.

## Source correspondence

- Subsection 2.1 (`subsection-2-1`, `Factorization-Theorem`, `Factorization-Theorem-2-1-2`,
  `main.tex:544-566`): `nat_div_add_mod`, `int_ediv_add_emod`, `factorization_theorem_exists`,
  `factorization_theorem_unique`, `dvd_iff_primeFactors_subset_and_factorization_le`,
  `divisor_factorization_le`, `divisor_prod_primeFactors_eq`.
- Subsection 2.2 (`subsection-2-2`, `product-of-divisors`, `co-prime-of-divisors`,
  `product_of_gcd`, `main.tex:573-649`): `product_of_divisors`, `product_of_divisors_int`,
  `coprime_of_divisors`, `coprime_of_divisors_int`, `gcd_mul_le`, `gcd_mul_eq_of_coprime`,
  `product_of_gcd`.
- Subsection 2.3 (`subsection-2-3`, `def-congruence`, `congruence-theorem`, `main.tex:656-685`):
  `nat_modEq_iff_mod_eq`, `int_modEq_iff_emod_eq`, `int_modEq_iff_dvd_sub`,
  `nat_modEq_iff_dvd_sub`, `congruence_theorem`, `congruence_theorem_int`.
- Section 3 (`section-3`, `def-phi-set`, `def-euler-totient`, `Euler-Totient-Theorem`,
  `corollary-euler-totient`, `main.tex:692-723`): `phiSet`, `phiSet_def`, `mem_phiSet`,
  `mem_phiSet_iff_coprime`, `phiSet_ten`, `phiSetEquivUnits`, `phiSetEquivUnits_coe`,
  `card_phiSet_eq_totient`, `euler_totient_prime`, `euler_totient_prod_primes`,
  `euler_totient_prod_indexed_primes`, `euler_totient_mul_prod_one_sub_inv`,
  `euler_totient_prod_prime_pow_rat`, `corollary_euler_totient`.
- Section 4 (`section-4`, `def-big-phi-set`, `section-4-5`, `Phi-Set-Theorem`, `main.tex:730-764`):
  `bigPhiSet`, `bigPhiSet_def`, `mem_bigPhiSet`, `bigPhi`, `bigPhi_def`, `bigPhiSet_ten`,
  `bigPhi_ten`, `gcd_div_gcd_eq_one_of_mem_bigPhiSet`, `phiSet_subset_bigPhiSet`,
  `totient_le_bigPhi`, `bigPhiSet_eq_Icc_of_squarefree`, `bigPhi_eq_of_squarefree`,
  `phi_set_theorem_finset`, `phi_set_theorem`, `bigPhiSet_eq_Icc_iff_squarefree`,
  `bigPhi_eq_self_iff_squarefree`.
- Section 5 (`section-5`, `Euler-Theorem`, `main.tex:771-803`): `euler_theorem`,
  `euler_theorem_of_mem_phiSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24531

/-! ### Subsection 2.1: Integer Division and Fundamental Theorem of Arithmetic -/

/-- For natural numbers $a$ and $b$ with $0 < b$, Euclidean division satisfies
$a = b (a / b) + a \bmod b$ with $a \bmod b < b$, and the remainder vanishes if and only if
$b$ divides $a$. -/
theorem nat_div_add_mod {a b : ℕ} (hb : 0 < b) :
    a = b * (a / b) + a % b ∧ a % b < b ∧ (a % b = 0 ↔ b ∣ a) :=
  ⟨(Nat.div_add_mod a b).symm, Nat.mod_lt a hb, Nat.dvd_iff_mod_eq_zero.symm⟩

/-- For integers $a$ and $b$ with $0 < b$, Euclidean division satisfies
$a = b (a / b) + a \bmod b$ with $0 \leq a \bmod b < b$, and the remainder vanishes if and only if
$b$ divides $a$. -/
theorem int_ediv_add_emod {a b : ℤ} (hb : 0 < b) :
    a = b * (a / b) + a % b ∧ (0 ≤ a % b ∧ a % b < b) ∧ (a % b = 0 ↔ b ∣ a) :=
  ⟨(Int.mul_ediv_add_emod a b).symm,
    ⟨Int.emod_nonneg a (ne_of_gt hb), Int.emod_lt_of_pos a hb⟩,
    Int.dvd_iff_emod_eq_zero.symm⟩

/-- Existence part of the Fundamental Theorem of Arithmetic: every natural number $N > 1$ is equal
to the product $\prod_{p \in N.\mathrm{primeFactors}} p^{N.\mathrm{factorization}(p)}$ over its
nonempty finite set of distinct prime factors with positive exponents. -/
theorem factorization_theorem_exists {N : ℕ} (hN : 1 < N) :
    (∏ p ∈ N.primeFactors, p ^ (N.factorization p)) = N ∧
      N.primeFactors.Nonempty ∧
      (∀ p ∈ N.primeFactors, p.Prime) ∧
      (∀ p ∈ N.primeFactors, 0 < N.factorization p) := by
  refine ⟨?_, Nat.nonempty_primeFactors.mpr hN,
    fun p hp ↦ Nat.prime_of_mem_primeFactors hp, fun p hp ↦ ?_⟩
  · simpa [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self (by omega : N ≠ 0)
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    exact Nat.pos_of_ne_zero hp

private theorem finset_sum_single_apply {s : Finset ℕ} (e : ℕ → ℕ) (q : ℕ) :
    (∑ p ∈ s, Finsupp.single p (e p)) q = if q ∈ s then e q else 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons p s hp ih =>
    rw [Finset.sum_cons, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hqp : p = q
    · subst hqp
      simp [hp]
    · have hne : q ≠ p := Ne.symm hqp
      simp [hqp, hne]

/-- Uniqueness part of the Fundamental Theorem of Arithmetic: if $s$ is a finite set of primes and
$e : \mathbb{N} \to \mathbb{N}$ assigns a positive exponent to every $p \in s$ such that
$\prod_{p \in s} p^{e(p)} = N$, then $s = N.\mathrm{primeFactors}$ and
$e(p) = N.\mathrm{factorization}(p)$ for every $p \in s$. -/
theorem factorization_theorem_unique {N : ℕ} {s : Finset ℕ} {e : ℕ → ℕ}
    (hs : ∀ p ∈ s, p.Prime) (he : ∀ p ∈ s, 0 < e p) (hprod : ∏ p ∈ s, p ^ e p = N) :
    s = N.primeFactors ∧ ∀ p ∈ s, e p = N.factorization p := by
  have hne : ∀ p ∈ s, p ^ e p ≠ 0 := fun p hp ↦
    pow_ne_zero (e p) (hs p hp).ne_zero
  have hfac : N.factorization = ∑ p ∈ s, Finsupp.single p (e p) := by
    rw [← hprod, Nat.factorization_prod hne]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact (hs p hp).factorization_pow
  have happly : ∀ q, N.factorization q = if q ∈ s then e q else 0 := by
    intro q
    rw [hfac, finset_sum_single_apply]
  refine ⟨?_, fun p hp ↦ by simp [happly p, hp]⟩
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, happly q]
  by_cases hq : q ∈ s
  · simp [hq, ne_of_gt (he q hq)]
  · simp [hq]

/-- For positive natural numbers $a$ and $N$, $a$ divides $N$ if and only if every prime factor of
$a$ is a prime factor of $N$ and $a.\mathrm{factorization}(p) \leq N.\mathrm{factorization}(p)$ for
all $p \in N.\mathrm{primeFactors}$. -/
theorem dvd_iff_primeFactors_subset_and_factorization_le {a N : ℕ} (ha : 0 < a) (hN : 0 < N) :
    a ∣ N ↔
      a.primeFactors ⊆ N.primeFactors ∧
        ∀ p ∈ N.primeFactors, a.factorization p ≤ N.factorization p := by
  rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
  constructor
  · intro hle
    refine ⟨fun p hp ↦ ?_, fun p _ ↦ hle p⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp ⊢
    exact ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hp) (hle p))
  · rintro ⟨hsub, hle⟩ p
    by_cases hp : p ∈ N.primeFactors
    · exact hle p hp
    · have hpa : p ∉ a.primeFactors := fun h ↦ hp (hsub h)
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpa
      simp [hpa]

/-- If $a$ divides a positive integer $N$, then for every prime $p$, the exponent of $p$ in the
prime factorization of $a$ does not exceed the exponent of $p$ in $N$. -/
theorem divisor_factorization_le {a N : ℕ} (hN : 0 < N) (hdvd : a ∣ N) (p : ℕ) :
    a.factorization p ≤ N.factorization p := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact absurd (zero_dvd_iff.mp hdvd) (by omega)
  exact (Nat.factorization_le_iff_dvd ha (by omega)).mpr hdvd p

/-- If $a$ divides a positive integer $N$, then $a$ is expressed over the prime factors of $N$ as
$a = \prod_{p \in N.\mathrm{primeFactors}} p^{a.\mathrm{factorization}(p)}$. -/
theorem divisor_prod_primeFactors_eq {a N : ℕ} (hN : 0 < N) (hdvd : a ∣ N) :
    (∏ p ∈ N.primeFactors, p ^ (a.factorization p)) = a := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact absurd (zero_dvd_iff.mp hdvd) (by omega)
  have hsub : a.primeFactors ⊆ N.primeFactors := Nat.primeFactors_mono hdvd (by omega)
  have hprod : (∏ p ∈ a.primeFactors, p ^ (a.factorization p)) = a := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self ha
  rw [← Finset.prod_subset hsub]
  · exact hprod
  · intro p _ hpa
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpa
    simp [hpa]

/-! ### Subsection 2.2: The Greatest Common Divisor and Coprime Integers -/

/-- If two coprime natural numbers $a$ and $b$ both divide $N$, then their product $a b$ divides
$N$. -/
theorem product_of_divisors {a b N : ℕ} (ha : a ∣ N) (hb : b ∣ N) (hab : Nat.gcd a b = 1) :
    a * b ∣ N :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hab ha hb

/-- If two coprime integers $a$ and $b$ both divide $N$, then their product $a b$ divides $N$. -/
theorem product_of_divisors_int {a b N : ℤ} (ha : a ∣ N) (hb : b ∣ N) (hab : Int.gcd a b = 1) :
    a * b ∣ N := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hab
    (Int.natAbs_dvd_natAbs.mpr ha) (Int.natAbs_dvd_natAbs.mpr hb)

/-- Given coprime natural numbers $P$ and $Q$, any divisors $p \mid P$ and $q \mid Q$ are coprime,
that is, $\gcd(p, q) = 1$. -/
theorem coprime_of_divisors {P Q p q : ℕ} (hPQ : Nat.gcd P Q = 1) (hp : p ∣ P) (hq : q ∣ Q) :
    Nat.gcd p q = 1 :=
  Nat.Coprime.coprime_dvd_left hp (Nat.Coprime.coprime_dvd_right hq hPQ)

/-- Given coprime integers $P$ and $Q$, any divisors $p \mid P$ and $q \mid Q$ are coprime, that
is, $\gcd(p, q) = 1$. -/
theorem coprime_of_divisors_int {P Q p q : ℤ} (hPQ : Int.gcd P Q = 1) (hp : p ∣ P) (hq : q ∣ Q) :
    Int.gcd p q = 1 :=
  coprime_of_divisors hPQ (Int.natAbs_dvd_natAbs.mpr hp) (Int.natAbs_dvd_natAbs.mpr hq)

private theorem gcd_mul_dvd_mul_gcd (m P Q : ℕ) :
    Nat.gcd m (P * Q) ∣ Nat.gcd m P * Nat.gcd m Q := by
  have hm : Nat.gcd m (P * Q) ∣ m := Nat.gcd_dvd_left m (P * Q)
  have hPQ : Nat.gcd m (P * Q) ∣ P * Q := Nat.gcd_dvd_right m (P * Q)
  rw [← Nat.gcd_mul_right m (Nat.gcd m Q) P, ← Nat.gcd_mul_left m m Q, ← Nat.gcd_mul_left P m Q]
  exact Nat.dvd_gcd
    (Nat.dvd_gcd (dvd_mul_of_dvd_left hm m) (dvd_mul_of_dvd_left hm Q))
    (Nat.dvd_gcd (dvd_mul_of_dvd_right hm P) hPQ)

/-- Submultiplicativity of the greatest common divisor in the second argument:
$\gcd(m, P Q) \leq \gcd(m, P) \gcd(m, Q)$ for all natural numbers $m, P, Q$. -/
theorem gcd_mul_le (m P Q : ℕ) : Nat.gcd m (P * Q) ≤ Nat.gcd m P * Nat.gcd m Q := by
  by_cases hzero : Nat.gcd m P * Nat.gcd m Q = 0
  · rcases mul_eq_zero.mp hzero with hP | hQ
    · rcases Nat.gcd_eq_zero_iff.mp hP with ⟨rfl, rfl⟩
      simp
    · rcases Nat.gcd_eq_zero_iff.mp hQ with ⟨rfl, rfl⟩
      simp
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) (gcd_mul_dvd_mul_gcd m P Q)

/-- Multiplicativity of the greatest common divisor for coprime factors: if $\gcd(P, Q) = 1$, then
$\gcd(m, P Q) = \gcd(m, P) \gcd(m, Q)$. -/
theorem gcd_mul_eq_of_coprime {m P Q : ℕ} (hPQ : Nat.gcd P Q = 1) :
    Nat.gcd m (P * Q) = Nat.gcd m P * Nat.gcd m Q := by
  apply Nat.dvd_antisymm (gcd_mul_dvd_mul_gcd m P Q)
  have hcop : Nat.gcd (Nat.gcd m P) (Nat.gcd m Q) = 1 :=
    coprime_of_divisors hPQ (Nat.gcd_dvd_right m P) (Nat.gcd_dvd_right m Q)
  have hdvd_m : Nat.gcd m P * Nat.gcd m Q ∣ m :=
    product_of_divisors (Nat.gcd_dvd_left m P) (Nat.gcd_dvd_left m Q) hcop
  have hdvd_PQ : Nat.gcd m P * Nat.gcd m Q ∣ P * Q :=
    mul_dvd_mul (Nat.gcd_dvd_right m P) (Nat.gcd_dvd_right m Q)
  exact Nat.dvd_gcd hdvd_m hdvd_PQ

/-- For any natural numbers $m, P, Q$, $\gcd(m, P Q) \leq \gcd(m, P) \gcd(m, Q)$, with equality
whenever $\gcd(P, Q) = 1$. -/
theorem product_of_gcd (m P Q : ℕ) :
    Nat.gcd m (P * Q) ≤ Nat.gcd m P * Nat.gcd m Q ∧
      (Nat.gcd P Q = 1 → Nat.gcd m (P * Q) = Nat.gcd m P * Nat.gcd m Q) :=
  ⟨gcd_mul_le m P Q, fun hPQ ↦ gcd_mul_eq_of_coprime hPQ⟩

/-! ### Subsection 2.3: Modular Arithmetic and Congruences -/

/-- Two natural numbers $a$ and $b$ are congruent modulo $N$ if and only if they have the same
remainder upon division by $N$. -/
theorem nat_modEq_iff_mod_eq (N a b : ℕ) : (a ≡ b [MOD N]) ↔ a % N = b % N :=
  Iff.rfl

/-- Two integers $a$ and $b$ are congruent modulo $N$ if and only if they have the same Euclidean
remainder upon division by $N$. -/
theorem int_modEq_iff_emod_eq (N a b : ℤ) : (a ≡ b [ZMOD N]) ↔ a % N = b % N :=
  Iff.rfl

/-- Two integers $a$ and $b$ are congruent modulo $N$ if and only if $N$ divides $a - b$. -/
theorem int_modEq_iff_dvd_sub (N a b : ℤ) : (a ≡ b [ZMOD N]) ↔ N ∣ (a - b) := by
  rw [Int.modEq_iff_dvd, dvd_sub_comm]

/-- Two natural numbers $a$ and $b$ are congruent modulo $N$ if and only if $(N : \mathbb{Z})$
divides $(a : \mathbb{Z}) - (b : \mathbb{Z})$. -/
theorem nat_modEq_iff_dvd_sub (N a b : ℕ) :
    (a ≡ b [MOD N]) ↔ (N : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
  rw [← Int.natCast_modEq_iff, int_modEq_iff_dvd_sub]

/-- If $N = P Q$ with $\gcd(P, Q) = 1$, then for any natural numbers $a$ and $b$,
$a \equiv b \pmod{N}$ if and only if $a \equiv b \pmod{P}$ and $a \equiv b \pmod{Q}$. -/
theorem congruence_theorem {N P Q a b : ℕ} (hN : N = P * Q) (hPQ : Nat.gcd P Q = 1) :
    a ≡ b [MOD N] ↔ a ≡ b [MOD P] ∧ a ≡ b [MOD Q] := by
  subst hN
  exact (Nat.modEq_and_modEq_iff_modEq_mul hPQ).symm

/-- If $N = P Q$ with $\gcd(P, Q) = 1$, then for any integers $a$ and $b$,
$a \equiv b \pmod{N}$ if and only if $a \equiv b \pmod{P}$ and $a \equiv b \pmod{Q}$. -/
theorem congruence_theorem_int {N P Q a b : ℤ} (hN : N = P * Q) (hPQ : Int.gcd P Q = 1) :
    a ≡ b [ZMOD N] ↔ a ≡ b [ZMOD P] ∧ a ≡ b [ZMOD Q] := by
  subst hN
  simp only [int_modEq_iff_dvd_sub]
  exact ⟨fun h ↦ ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
    fun ⟨hP, hQ⟩ ↦ product_of_divisors_int hP hQ hPQ⟩

/-! ### Section 3: The $\phi\text{-set}$ and Euler's Totient Function $\phi$ -/

/-- The reduced residue set $\phi\text{-set}(N)$ consisting of all integers $m \in \{1, \ldots, N\}$
such that $\gcd(m, N) = 1$. -/
@[expose]
def phiSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m ↦ Nat.gcd m N = 1)

/-- Unfolding lemma for `phiSet`. -/
theorem phiSet_def (N : ℕ) :
    phiSet N = (Finset.Icc 1 N).filter (fun m ↦ Nat.gcd m N = 1) :=
  rfl

/-- Membership characterization for `phiSet`. -/
@[simp, grind =]
theorem mem_phiSet {N m : ℕ} :
    m ∈ phiSet N ↔ (1 ≤ m ∧ m ≤ N) ∧ Nat.gcd m N = 1 := by
  simp [phiSet]

/-- Membership characterization for `phiSet` in terms of `Nat.Coprime`. -/
theorem mem_phiSet_iff_coprime {N m : ℕ} :
    m ∈ phiSet N ↔ 1 ≤ m ∧ m ≤ N ∧ Nat.Coprime m N := by
  rw [mem_phiSet, Nat.Coprime, and_assoc]

/-- Concrete evaluation of $\phi\text{-set}(10) = \{1, 3, 7, 9\}$. -/
theorem phiSet_ten : phiSet 10 = {1, 3, 7, 9} := by
  decide

private theorem unitValRep_mem_phiSet {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    (if (u : ZMod N).val = 0 then N else (u : ZMod N).val) ∈ phiSet N := by
  have hcop : Nat.Coprime (u : ZMod N).val N := ZMod.val_coe_unit_coprime u
  rw [mem_phiSet]
  split_ifs with h0
  · rw [h0] at hcop
    have hN1 : N = 1 := (Nat.coprime_zero_left N).mp hcop
    subst hN1
    simp
  · refine ⟨⟨Nat.pos_of_ne_zero h0, le_of_lt (ZMod.val_lt (u : ZMod N))⟩, hcop⟩

private theorem unitValRep_cast_eq {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) :
    (((if (u : ZMod N).val = 0 then N else (u : ZMod N).val : ℕ) : ZMod N)) = (u : ZMod N) := by
  split_ifs with h0
  · rw [ZMod.natCast_self, (ZMod.val_eq_zero (u : ZMod N)).mp h0]
  · exact ZMod.natCast_zmod_val (u : ZMod N)

/-- Explicit bijection between $\phi\text{-set}(N)$ and the multiplicative group of units
$(\mathbb{Z}/N\mathbb{Z})^\times$ for any positive modulus $N$. -/
def phiSetEquivUnits (N : ℕ) [NeZero N] : phiSet N ≃ (ZMod N)ˣ where
  toFun m := ZMod.unitOfCoprime m.1 (mem_phiSet.mp m.2).2
  invFun u := ⟨if (u : ZMod N).val = 0 then N else (u : ZMod N).val, unitValRep_mem_phiSet u⟩
  left_inv m := by
    rcases mem_phiSet.mp m.2 with ⟨⟨hm1, hmN⟩, _⟩
    ext
    dsimp [ZMod.unitOfCoprime]
    rcases lt_or_eq_of_le hmN with hlt | hEq
    · have hval : ((m.1 : ZMod N)).val = m.1 := ZMod.val_natCast_of_lt hlt
      have hne : m.1 ≠ 0 := by omega
      simp [hval, hne]
    · simp [hEq]
  right_inv u := by
    ext
    simpa [ZMod.unitOfCoprime] using unitValRep_cast_eq u

/-- Under `phiSetEquivUnits`, each element $m \in \phi\text{-set}(N)$ maps to its canonical residue
class $(m : \mathbb{Z}/N\mathbb{Z})$ in $(\mathbb{Z}/N\mathbb{Z})^\times$. -/
@[simp]
theorem phiSetEquivUnits_coe (N : ℕ) [NeZero N] (m : phiSet N) :
    ((phiSetEquivUnits N m : (ZMod N)ˣ) : ZMod N) = (m.1 : ZMod N) := by
  simp [phiSetEquivUnits, ZMod.unitOfCoprime]

/-- For any natural number $N$, the cardinality of $\phi\text{-set}(N)$ equals Euler's totient
function $\phi(N)$. -/
theorem card_phiSet_eq_totient (N : ℕ) :
    (phiSet N).card = Nat.totient N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [phiSet]
  · have : NeZero N := ⟨hN⟩
    rw [← Fintype.card_coe, Fintype.card_congr (phiSetEquivUnits N), ZMod.card_units_eq_totient]

/-- For any prime number $p$, Euler's totient function satisfies $\phi(p) = p - 1$. -/
theorem euler_totient_prime {p : ℕ} (hp : p.Prime) :
    Nat.totient p = p - 1 :=
  Nat.totient_prime hp

/-- For any finite set $s$ of prime numbers,
$\phi\left(\prod_{p \in s} p\right) = \prod_{p \in s} (p - 1)$. -/
theorem euler_totient_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons p s hp_not_mem ih =>
    have hp : p.Prime := hs p (Finset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_cons_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have hpeq : p = q := ((hs' q hq).dvd_iff_eq hp.ne_one).mp hdvd |>.symm
      exact hp_not_mem (hpeq ▸ hq)
    rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs']

/-- For an indexed family of pairwise distinct prime numbers $\{p_i\}_{i \in s}$,
$\phi\left(\prod_{i \in s} p_i\right) = \prod_{i \in s} (p_i - 1)$. -/
theorem euler_totient_prod_indexed_primes {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) :
    Nat.totient (∏ i ∈ s, p i) = ∏ i ∈ s, (p i - 1) := by
  have himg : ∀ q ∈ s.image p, q.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    exact hp i hi
  have hprod1 : (∏ q ∈ s.image p, q) = ∏ i ∈ s, p i :=
    Finset.prod_image (f := id) hinj
  have hprod2 : (∏ q ∈ s.image p, (q - 1)) = ∏ i ∈ s, (p i - 1) :=
    Finset.prod_image (f := fun x ↦ x - 1) hinj
  rw [← hprod1, euler_totient_prod_primes himg, hprod2]

/-- For an indexed family of pairwise distinct primes $\{p_i\}_{i \in s}$ and positive exponents
$k_i > 0$, the totient of $n = \prod_{i \in s} p_i^{k_i}$ satisfies
$\phi(n) = n \prod_{i \in s} (1 - 1 / p_i)$ in $\mathbb{Q}$. -/
theorem euler_totient_prod_prime_pow_rat {ι : Type*} (s : Finset ι) (p k : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hk : ∀ i ∈ s, 0 < k i) (hinj : Set.InjOn p s) :
    (Nat.totient (∏ i ∈ s, p i ^ k i) : ℚ) =
      ((∏ i ∈ s, p i ^ k i : ℕ) : ℚ) * ∏ i ∈ s, (1 - 1 / (p i : ℚ)) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi_not_mem ih =>
    have hpi : (p i).Prime := hp i (Finset.mem_cons_self i s)
    have hki : 0 < k i := hk i (Finset.mem_cons_self i s)
    have hp' : ∀ j ∈ s, (p j).Prime := fun j hj ↦ hp j (Finset.mem_cons_of_mem hj)
    have hk' : ∀ j ∈ s, 0 < k j := fun j hj ↦ hk j (Finset.mem_cons_of_mem hj)
    have hinj' : Set.InjOn p s := hinj.mono (by intro x hx; exact Finset.mem_cons_of_mem hx)
    have hcop : Nat.Coprime (p i ^ k i) (∏ j ∈ s, p j ^ k j) := by
      refine Nat.Coprime.prod_right fun j hj ↦ ?_
      refine Nat.Coprime.pow (k i) (k j) ?_
      rw [hpi.coprime_iff_not_dvd]
      intro hdvd
      have hpeq : p i = p j := ((hp' j hj).dvd_iff_eq hpi.ne_one).mp hdvd |>.symm
      have hjeq : i = j := hinj (Finset.mem_cons_self i s) (Finset.mem_cons_of_mem hj) hpeq
      exact hi_not_mem (hjeq ▸ hj)
    have htot_pow : ((p i ^ k i).totient : ℚ) =
        ((p i ^ k i : ℕ) : ℚ) * (1 - 1 / (p i : ℚ)) := by
      rw [Nat.totient_prime_pow hpi hki]
      have hp_pos : 1 ≤ p i := hpi.pos
      have hp_ne : (p i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpi.ne_zero
      have hpow : p i ^ k i = p i ^ (k i - 1) * p i := by
        conv_lhs => rw [← Nat.sub_add_cancel hki, pow_succ]
      push_cast [Nat.cast_sub hp_pos]
      have hpow_rat : (p i : ℚ) ^ k i = (p i : ℚ) ^ (k i - 1) * (p i : ℚ) := by
        exact_mod_cast hpow
      rw [hpow_rat]
      field_simp [hp_ne]
    simp only [Finset.prod_cons, Nat.totient_mul hcop, Nat.cast_mul]
    rw [htot_pow, ih hp' hk' hinj']
    ring

/-- Product formula for Euler's totient function: for any natural number $n$,
$\phi(n) = n \prod_{p \in n.\mathrm{primeFactors}} (1 - 1 / p)$ in $\mathbb{Q}$. -/
theorem euler_totient_mul_prod_one_sub_inv (n : ℕ) :
    (Nat.totient n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hprod : (∏ p ∈ n.primeFactors, p ^ (n.factorization p)) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn
    have hp : ∀ p ∈ n.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    have hk : ∀ p ∈ n.primeFactors, 0 < n.factorization p := by
      intro p hp
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      exact Nat.pos_of_ne_zero hp
    simpa [hprod] using
      euler_totient_prod_prime_pow_rat n.primeFactors id n.factorization hp hk (Set.injOn_id _)

/-- Multiplicativity of Euler's totient function: if $N = P Q$ with $\gcd(P, Q) = 1$, then
$\phi(N) = \phi(P) \phi(Q)$. -/
theorem corollary_euler_totient {N P Q : ℕ} (hN : N = P * Q) (hPQ : Nat.gcd P Q = 1) :
    Nat.totient N = Nat.totient P * Nat.totient Q := by
  subst hN
  exact Nat.totient_mul hPQ

/-! ### Section 4: The $\Phi\text{-set}$ and the $\Phi$ Function -/

/-- The extended residue set $\Phi\text{-set}(N)$ consisting of all integers
$m \in \{1, \ldots, N\}$ such that $P = \gcd(m, N)$ and $Q = N / P$ satisfy $\gcd(P, Q) = 1$. -/
@[expose]
def bigPhiSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun m ↦ Nat.gcd (Nat.gcd m N) (N / Nat.gcd m N) = 1)

/-- Unfolding lemma for `bigPhiSet`. -/
theorem bigPhiSet_def (N : ℕ) :
    bigPhiSet N =
      (Finset.Icc 1 N).filter (fun m ↦ Nat.gcd (Nat.gcd m N) (N / Nat.gcd m N) = 1) :=
  rfl

/-- Membership characterization for `bigPhiSet`. -/
@[simp, grind =]
theorem mem_bigPhiSet {N m : ℕ} :
    m ∈ bigPhiSet N ↔
      (1 ≤ m ∧ m ≤ N) ∧ Nat.gcd (Nat.gcd m N) (N / Nat.gcd m N) = 1 := by
  simp [bigPhiSet]

/-- The counting function $\Phi(N) = |\Phi\text{-set}(N)|$. -/
@[expose]
def bigPhi (N : ℕ) : ℕ :=
  (bigPhiSet N).card

/-- Unfolding lemma for `bigPhi`. -/
theorem bigPhi_def (N : ℕ) : bigPhi N = (bigPhiSet N).card :=
  rfl

/-- Concrete evaluation of $\Phi\text{-set}(10) = \{1, 2, 3, 4, 5, 6, 7, 8, 9, 10\}$. -/
theorem bigPhiSet_ten : bigPhiSet 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
  decide

/-- Concrete evaluation of $\Phi(10) = 10$. -/
theorem bigPhi_ten : bigPhi 10 = 10 := by
  decide

/-- For any $m \in \Phi\text{-set}(N)$, with $P = \gcd(m, N)$ and $Q = N / P$, one has
$\gcd(m, Q) = 1$. -/
theorem gcd_div_gcd_eq_one_of_mem_bigPhiSet {N m : ℕ} (hm : m ∈ bigPhiSet N) :
    Nat.gcd m (N / Nat.gcd m N) = 1 := by
  rcases mem_bigPhiSet.mp hm with ⟨⟨hm1, _⟩, hcop⟩
  set P := Nat.gcd m N
  set Q := N / P
  have hP_pos : 0 < P := Nat.gcd_pos_of_pos_left N (by omega)
  have hPQ_eq : P * Q = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)
  have hgcd_mP : Nat.gcd m P = P := Nat.gcd_eq_right (Nat.gcd_dvd_left m N)
  have hmul : P * 1 = P * Nat.gcd m Q := by
    calc
      P * 1 = Nat.gcd m N := mul_one P
      _ = Nat.gcd m (P * Q) := by rw [hPQ_eq]
      _ = Nat.gcd m P * Nat.gcd m Q := gcd_mul_eq_of_coprime hcop
      _ = P * Nat.gcd m Q := by rw [hgcd_mP]
  exact (Nat.eq_of_mul_eq_mul_left hP_pos hmul).symm

/-- Every element of $\phi\text{-set}(N)$ belongs to $\Phi\text{-set}(N)$, that is,
$\phi\text{-set}(N) \subseteq \Phi\text{-set}(N)$. -/
theorem phiSet_subset_bigPhiSet (N : ℕ) : phiSet N ⊆ bigPhiSet N := by
  intro m hm
  rcases mem_phiSet.mp hm with ⟨hIcc, hgcd⟩
  rw [mem_bigPhiSet]
  refine ⟨hIcc, ?_⟩
  rw [hgcd, Nat.gcd_one_left]

/-- For any natural number $N$, Euler's totient function is bounded above by $\Phi(N)$:
$\phi(N) \leq \Phi(N)$. -/
theorem totient_le_bigPhi (N : ℕ) : Nat.totient N ≤ bigPhi N := by
  rw [← card_phiSet_eq_totient N, bigPhi_def]
  exact Finset.card_le_card (phiSet_subset_bigPhiSet N)

/-- If $N$ is squarefree, then $\Phi\text{-set}(N)$ contains every integer from $1$ to $N$. -/
theorem bigPhiSet_eq_Icc_of_squarefree {N : ℕ} (hN : Squarefree N) :
    bigPhiSet N = Finset.Icc 1 N := by
  rw [bigPhiSet_def, Finset.filter_eq_self]
  intro m _
  set P := Nat.gcd m N
  set Q := N / P
  set d := Nat.gcd P Q
  have hdP : d ∣ P := Nat.gcd_dvd_left P Q
  have hdQ : d ∣ Q := Nat.gcd_dvd_right P Q
  have hPQ : P * Q = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right m N)
  have hddN : d * d ∣ N := hPQ ▸ mul_dvd_mul hdP hdQ
  exact Nat.isUnit_iff.mp (hN d hddN)

/-- If $N$ is squarefree, then $\Phi(N) = N$. -/
theorem bigPhi_eq_of_squarefree {N : ℕ} (hN : Squarefree N) :
    bigPhi N = N := by
  rw [bigPhi_def, bigPhiSet_eq_Icc_of_squarefree hN, Nat.card_Icc]
  omega

private theorem squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  have hpf : (∏ p ∈ s, p).primeFactors = s := Nat.primeFactors_prod hs
  simpa [hpf] using Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)

/-- If $N = \prod_{p \in s} p$ is a product of a finite set of prime numbers, then
$\Phi(N) = N$ and $\Phi\text{-set}(N) = \{1, \ldots, N\}$. -/
theorem phi_set_theorem_finset {N : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (hN : N = ∏ p ∈ s, p) :
    bigPhi N = N ∧ bigPhiSet N = Finset.Icc 1 N := by
  have hsq : Squarefree N := hN ▸ squarefree_prod_primes hs
  exact ⟨bigPhi_eq_of_squarefree hsq, bigPhiSet_eq_Icc_of_squarefree hsq⟩

/-- If $N = \prod_{i \in s} p_i$ is a product of pairwise distinct prime numbers, then
$\Phi(N) = N$ and $\Phi\text{-set}(N) = \{1, \ldots, N\}$. -/
theorem phi_set_theorem {ι : Type*} {N : ℕ} (s : Finset ι) (p : ι → ℕ)
    (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) (hN : N = ∏ i ∈ s, p i) :
    bigPhi N = N ∧ bigPhiSet N = Finset.Icc 1 N := by
  have himg : ∀ q ∈ s.image p, q.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
    exact hp i hi
  have hN' : N = ∏ q ∈ s.image p, q :=
    hN.trans (Finset.prod_image (f := id) hinj).symm
  exact phi_set_theorem_finset himg hN'

/-- For a positive integer $N$, $\Phi\text{-set}(N) = \{1, \ldots, N\}$ if and only if $N$ is
squarefree. -/
theorem bigPhiSet_eq_Icc_iff_squarefree {N : ℕ} (hN : 0 < N) :
    bigPhiSet N = Finset.Icc 1 N ↔ Squarefree N := by
  refine ⟨fun hEq d hdd ↦ ?_, bigPhiSet_eq_Icc_of_squarefree⟩
  have hd_dvd : d ∣ N := dvd_trans (dvd_mul_right d d) hdd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hN
  have hd_le : d ≤ N := Nat.le_of_dvd hN hd_dvd
  have hd_mem : d ∈ bigPhiSet N := by
    rw [hEq, Finset.mem_Icc]
    exact ⟨hd_pos, hd_le⟩
  have hgcd_eq : Nat.gcd d N = d := Nat.gcd_eq_left hd_dvd
  have hd_dvd_div : d ∣ N / d := by
    rcases hdd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hd_pos]
  have hcop : Nat.gcd (Nat.gcd d N) (N / Nat.gcd d N) = 1 := (mem_bigPhiSet.mp hd_mem).2
  rw [hgcd_eq, Nat.gcd_eq_left hd_dvd_div] at hcop
  exact Nat.isUnit_iff.mpr hcop

/-- For a positive integer $N$, $\Phi(N) = N$ if and only if $N$ is squarefree. -/
theorem bigPhi_eq_self_iff_squarefree {N : ℕ} (hN : 0 < N) :
    bigPhi N = N ↔ Squarefree N := by
  rw [← bigPhiSet_eq_Icc_iff_squarefree hN, bigPhi_def]
  have hsub : bigPhiSet N ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
  have hcard : (Finset.Icc 1 N).card = N := by
    rw [Nat.card_Icc]
    omega
  constructor
  · intro h
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  · intro h
    rw [h, hcard]

/-! ### Section 5: Euler's Totient Theorem -/

/-- Euler's totient theorem: for any natural numbers $m$ and $N$ with $\gcd(m, N) = 1$,
$m^{\phi(N)} \equiv 1 \pmod{N}$. -/
theorem euler_theorem {m N : ℕ} (h : Nat.gcd m N = 1) :
    m ^ Nat.totient N ≡ 1 [MOD N] :=
  Nat.ModEq.pow_totient h

/-- Euler's totient theorem for elements of $\phi\text{-set}(N)$: for every
$m \in \phi\text{-set}(N)$, $m^{\phi(N)} \equiv 1 \pmod{N}$. -/
theorem euler_theorem_of_mem_phiSet {m N : ℕ} (hm : m ∈ phiSet N) :
    m ^ Nat.totient N ≡ 1 [MOD N] :=
  euler_theorem (mem_phiSet.mp hm).2

end Papers.arxiv_2512_24531
