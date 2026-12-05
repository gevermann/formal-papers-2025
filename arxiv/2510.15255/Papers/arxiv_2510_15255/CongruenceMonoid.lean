module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnathan Cai, Ryan Diehl, William Gasarch,
   Ian Kim, Rohan Sinha, "Estimating the Number of Primes In Unusual Domains",
   arXiv:2510.15255 (v1), https://arxiv.org/abs/2510.15255. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Congruence Monoids, Counting Functions, and Table 1 Bounds

This module formalizes the foundational definitions, $\mathbb{A}_4$ examples, prime counting
functions, and Table 1 counterexamples and largest-prime results from Section 2 of
Johnathan Cai, Ryan Diehl, William Gasarch, Ian Kim, and Rohan Sinha,
"Estimating the Number of Primes In Unusual Domains" (`arXiv:2510.15255v1`, `modprimes.tex`),
under standard Lean axioms. For the exact $d = 2$ asymptotic and the disproof of Open Problem 1,
see `Papers.«arxiv-2510.15255».CongruenceMonoidAsymptotics`.

## Main declarations

- `Papers.«arxiv-2510.15255».primeInSubset`,
  `Papers.«arxiv-2510.15255».primeInSubset_def`,
  `Papers.«arxiv-2510.15255».primeInSubset_iff_pos_dvd`,
  `Papers.«arxiv-2510.15255».primeInSubset.mul_eq_imp`,
  `Papers.«arxiv-2510.15255».primeInSubset_iff_mul_of_dvd_closed`: primality inside an arbitrary
  subset $D \subseteq \mathbb{N}$ via positive divisors, with equivalence to multiplicative
  indecomposability when $0 \notin D$ and $D$ is closed under cofactor division.
- `Papers.«arxiv-2510.15255».congruenceMonoid`,
  `Papers.«arxiv-2510.15255».congruenceSubmonoid`: the congruence monoid
  $\mathbb{A}_d = \{n \in \mathbb{N} \mid n \equiv 1 \pmod d\}$ and its `Submonoid ℕ` carrier
  for $d \ge 2$.
- `Papers.«arxiv-2510.15255».IsCongruenceMonoidPrime`: congruence-monoid primality in
  $\mathbb{A}_d$, its bounded `Decidable` instance, equivalences with `primeInSubset` and
  `Irreducible` in `congruenceSubmonoid`, and constructors for ordinary primes and products of two
  or three primes.
- `Papers.«arxiv-2510.15255».filter_Icc_45_congruenceMonoid_four` and
  `isCongruenceMonoidPrime_four_*` / `not_isCongruenceMonoidPrime_four_*`: explicit $\mathbb{A}_4$
  primality classifications up to $45$, including `isCongruenceMonoidPrime_four_33`.
- `Papers.«arxiv-2510.15255».primeCounting`, `Papers.«arxiv-2510.15255».congruencePrimeCount`,
  `Papers.«arxiv-2510.15255».congruencePrimeCount_eq_card_filter_mem`,
  `Papers.«arxiv-2510.15255».congruencePrimeCount_floor_eq_card_real`,
  `Papers.«arxiv-2510.15255».primeCounting_modEq_one_le_congruencePrimeCount`,
  `Papers.«arxiv-2510.15255».congruencePrimeEstimate`,
  `Papers.«arxiv-2510.15255».congruencePrimeRatio`: the counting function $\pi_d(x)$, lower bound
  by primes $\equiv 1 \pmod d$, heuristic estimate $x / (d (\ln x)^{1/d})$, and normalized ratio
  $R_d(x)$.
- `Papers.«arxiv-2510.15255».table1_not_prime_d3`,
  `Papers.«arxiv-2510.15255».table1_not_prime_d5`,
  `Papers.«arxiv-2510.15255».table1_not_prime_d9`,
  `Papers.«arxiv-2510.15255».table1_not_prime_d11`, and
  `Papers.«arxiv-2510.15255».table1_largestPrime_d3` through `table1_largestPrime_d50`:
  refutations of the four composite Table 1 entries and verified largest $\mathbb{A}_d$-primes
  $\le 10000$.

## Source correspondence

- `modprimes.tex`, Section 2.1 (lines 258--326): `primeInSubset`,
  `congruenceMonoid`, `congruenceSubmonoid`, `IsCongruenceMonoidPrime`, $\mathbb{A}_4$ examples,
  `primeCounting`, and `congruencePrimeCount`.
- `modprimes.tex`, Section 2.2 (lines 328--385):
  `congruencePrimeEstimate`, `congruencePrimeRatio`, and Table 1 largest $\mathbb{A}_d$-primes
  up to $10^4$.

## Formalization notes

1. In Section 2.1 of `modprimes.tex` (line 298), $33$ is claimed not to be prime in $\mathbb{A}_4$
   because $33 = 3 \times 11$ and $3 \notin \mathbb{A}_4$; however $11 \equiv 3 \pmod 4$, so
   $11 \notin \mathbb{A}_4$ as well and $33$ is in fact prime in $\mathbb{A}_4$
   (`isCongruenceMonoidPrime_four_33`). (Line 294 also has a typographical `$e \notin \mathbb{A}_4$`
   in place of `$7 \notin \mathbb{A}_4$`.)
2. In Table 1 of `modprimes.tex` (lines 359--368), the "Largest Prime" column lists $10000$,
   $9996$, $10000$, and $10000$ for $d = 3, 5, 9, 11$, respectively, none of which is prime in
   $\mathbb{A}_d$ ($10000 = 4 \cdot 2500$ in $\mathbb{A}_3$,
   $9996 = 6 \cdot 1666$ in $\mathbb{A}_5$, $10000 = 10 \cdot 1000$ in $\mathbb{A}_9$, and
   $10000 = 100 \cdot 100$ in $\mathbb{A}_{11}$). The actual largest $\mathbb{A}_d$-primes
   $\le 10000$ for those rows are $9985$, $9991$, $9991$, and $9989$, respectively.
-/

public section

namespace Papers.arxiv_2510_15255

/-! ### Primes in Subsets of `ℕ` -/

/-- A natural number `p` is prime in a subset `D ⊆ ℕ` if `p ∈ D`, `1 < p`, and the only divisors
of `p` lying in `D` are `1` and `p`. -/
def primeInSubset (D : Set ℕ) (p : ℕ) : Prop :=
  p ∈ D ∧ 1 < p ∧ ∀ d ∈ D, d ∣ p → d = 1 ∨ d = p

/-- Definitional unfolding lemma for `primeInSubset`. -/
theorem primeInSubset_def (D : Set ℕ) (p : ℕ) :
    primeInSubset D p ↔ p ∈ D ∧ 1 < p ∧ ∀ d ∈ D, d ∣ p → d = 1 ∨ d = p :=
  Iff.rfl

/-- Equivalence with the positive-divisor formulation of Definition 2.1: `p` is prime in `D` iff
`p ∈ D`, `1 < p`, and every positive divisor `d ∈ D` of `p` equals `1` or `p`. -/
theorem primeInSubset_iff_pos_dvd (D : Set ℕ) (p : ℕ) :
    primeInSubset D p ↔ p ∈ D ∧ 1 < p ∧ ∀ d ∈ D, 0 < d → d ∣ p → d = 1 ∨ d = p := by
  refine ⟨fun ⟨hpD, hp1, hdvd⟩ ↦ ⟨hpD, hp1, fun d hd _ hdp ↦ hdvd d hd hdp⟩, ?_⟩
  rintro ⟨hpD, hp1, hdvd⟩
  refine ⟨hpD, hp1, fun d hd hdp ↦ hdvd d hd ?_ hdp⟩
  exact Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    rw [zero_dvd_iff] at hdp
    omega

/-- Any subset-prime factorization `p = a * b` inside `D` with `a ∈ D` forces `a = 1` or `b = 1`. -/
theorem primeInSubset.mul_eq_imp {D : Set ℕ} {p : ℕ} (hp : primeInSubset D p)
    {a b : ℕ} (ha : a ∈ D) (hab : p = a * b) : a = 1 ∨ b = 1 := by
  have hp1 : 1 < p := hp.2.1
  rcases hp.2.2 a ha ⟨b, hab⟩ with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ?_
    have ha0 : a ≠ 0 := by omega
    exact (Nat.mul_right_inj ha0).mp (by simpa [mul_one] using hab.symm)

/-- When `0 ∉ D` and `D` is closed under dividing elements by their divisors in `D`, primality in
`D` coincides with multiplicative indecomposability inside `D`. Note that cofactor closure is
necessary: for `D = {1, 2, 6}`, we have `1 ∈ D` and `0 ∉ D`, yet `6` has no nontrivial product in
`D` while `2 ∈ D` divides `6`. -/
theorem primeInSubset_iff_mul_of_dvd_closed {D : Set ℕ} (h0 : 0 ∉ D)
    (hdiv : ∀ x ∈ D, ∀ y ∈ D, y ∣ x → x / y ∈ D) (p : ℕ) :
    primeInSubset D p ↔
      p ∈ D ∧ p ≠ 1 ∧ ∀ a ∈ D, ∀ b ∈ D, p = a * b → a = 1 ∨ b = 1 := by
  constructor
  · intro hp
    have hp_lt : 1 < p := hp.2.1
    exact ⟨hp.1, by omega, fun a ha _ _ hab ↦ hp.mul_eq_imp ha hab⟩
  · rintro ⟨hpD, hp1, hmul⟩
    have hp0 : p ≠ 0 := fun h ↦ h0 (h ▸ hpD)
    refine ⟨hpD, by omega, fun d hd hdp ↦ ?_⟩
    have hqD : p / d ∈ D := hdiv p hpD d hd hdp
    rcases hmul d hd (p / d) hqD (Nat.mul_div_cancel' hdp).symm with rfl | hq1
    · exact Or.inl rfl
    · right
      calc
        d = d * 1 := (mul_one d).symm
        _ = d * (p / d) := by rw [hq1]
        _ = p := Nat.mul_div_cancel' hdp

/-! ### Congruence Monoids `𝔸_d` and Congruence Monoid Primes -/

/-- The congruence monoid `𝔸_d = {n ∈ ℕ | n % d = 1}` for modulus `d`. -/
@[expose] def congruenceMonoid (d : ℕ) : Set ℕ :=
  {n : ℕ | n % d = 1}

/-- Definitional unfolding lemma for `congruenceMonoid`. -/
theorem congruenceMonoid_def (d : ℕ) : congruenceMonoid d = {n : ℕ | n % d = 1} :=
  rfl

/-- Membership characterization for `congruenceMonoid`. -/
@[simp, grind =] theorem mem_congruenceMonoid_iff (d n : ℕ) :
    n ∈ congruenceMonoid d ↔ n % d = 1 :=
  Iff.rfl

instance instDecidableMemCongruenceMonoid (d : ℕ) :
    DecidablePred (· ∈ congruenceMonoid d) :=
  fun n ↦ inferInstanceAs (Decidable (n % d = 1))

/-- `0` never belongs to `congruenceMonoid d`. -/
theorem zero_notMem_congruenceMonoid (d : ℕ) : 0 ∉ congruenceMonoid d := by
  simp

/-- `1` belongs to `congruenceMonoid d` whenever `2 ≤ d`. -/
theorem one_mem_congruenceMonoid {d : ℕ} (hd : 2 ≤ d) : 1 ∈ congruenceMonoid d := by
  simp [Nat.mod_eq_of_lt (by omega : 1 < d)]

/-- For `2 ≤ d`, `n ∈ congruenceMonoid d` is equivalent to `n ≡ 1 [MOD d]`. -/
theorem mem_congruenceMonoid_iff_modEq {d n : ℕ} (hd : 2 ≤ d) :
    n ∈ congruenceMonoid d ↔ n ≡ 1 [MOD d] := by
  rw [mem_congruenceMonoid_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < d)]

/-- `congruenceMonoid d` is closed under multiplication when `2 ≤ d`. -/
theorem mul_mem_congruenceMonoid {d a b : ℕ} (hd : 2 ≤ d)
    (ha : a ∈ congruenceMonoid d) (hb : b ∈ congruenceMonoid d) :
    a * b ∈ congruenceMonoid d := by
  rw [mem_congruenceMonoid_iff] at ha hb ⊢
  rw [Nat.mul_mod, ha, hb, one_mul, Nat.mod_eq_of_lt (by omega : 1 < d)]

/-- If `a` and `a * b` belong to `congruenceMonoid d`, then `b ∈ congruenceMonoid d`. -/
theorem cofactor_mem_congruenceMonoid {d a b : ℕ}
    (ha : a ∈ congruenceMonoid d) (hab : a * b ∈ congruenceMonoid d) :
    b ∈ congruenceMonoid d := by
  rw [mem_congruenceMonoid_iff] at ha hab ⊢
  have hmod : (a * b) % d = b % d := by
    rw [Nat.mul_mod, ha, one_mul, Nat.mod_mod]
  exact hmod.symm.trans hab

/-- `congruenceMonoid d` is closed under dividing an element by a divisor in `𝔸_d`. -/
theorem dvd_cofactor_mem_congruenceMonoid {d x y : ℕ}
    (hx : x ∈ congruenceMonoid d) (hy : y ∈ congruenceMonoid d) (hyx : y ∣ x) :
    x / y ∈ congruenceMonoid d :=
  cofactor_mem_congruenceMonoid hy ((Nat.mul_div_cancel' hyx).symm ▸ hx)

/-- The submonoid carrier `congruenceSubmonoid d hd` of `(ℕ, *)` on `congruenceMonoid d` for
`2 ≤ d`. -/
@[expose] def congruenceSubmonoid (d : ℕ) (hd : 2 ≤ d) : Submonoid ℕ where
  carrier := congruenceMonoid d
  one_mem' := one_mem_congruenceMonoid hd
  mul_mem' := fun ha hb ↦ mul_mem_congruenceMonoid hd ha hb

/-- Membership in `congruenceSubmonoid d hd` is `n % d = 1`. -/
@[simp, grind =] theorem mem_congruenceSubmonoid_iff {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    n ∈ congruenceSubmonoid d hd ↔ n % d = 1 :=
  Iff.rfl

/-- The only unit in `congruenceSubmonoid d hd` is `1`. -/
theorem isUnit_congruenceSubmonoid_iff {d : ℕ} (hd : 2 ≤ d)
    (x : congruenceSubmonoid d hd) : IsUnit x ↔ (x : ℕ) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : (u : ℕ) * ((u⁻¹ : (congruenceSubmonoid d hd)ˣ) : ℕ) = 1 := by
      exact_mod_cast congrArg Subtype.val u.mul_inv
    exact Nat.dvd_one.mp ⟨_, hu.symm⟩
  · intro hx
    have hx1 : x = 1 := Subtype.ext hx
    rw [hx1]
    exact isUnit_one

/-- `p` is a congruence monoid prime in `𝔸_d` if `p ∈ 𝔸_d`, `p ≠ 1`, and whenever `p = a * b`
with `a, b ∈ 𝔸_d`, either `a = 1` or `b = 1`. -/
@[expose] def IsCongruenceMonoidPrime (d p : ℕ) : Prop :=
  p ∈ congruenceMonoid d ∧ p ≠ 1 ∧
    ∀ a ∈ congruenceMonoid d, ∀ b ∈ congruenceMonoid d, p = a * b → a = 1 ∨ b = 1

/-- Definitional unfolding lemma for `IsCongruenceMonoidPrime`. -/
theorem isCongruenceMonoidPrime_def (d p : ℕ) :
    IsCongruenceMonoidPrime d p ↔
      p ∈ congruenceMonoid d ∧ p ≠ 1 ∧
        ∀ a ∈ congruenceMonoid d, ∀ b ∈ congruenceMonoid d, p = a * b → a = 1 ∨ b = 1 :=
  Iff.rfl

/-- Bounded-search characterization of `IsCongruenceMonoidPrime` over `Finset.Icc 1 p`. -/
theorem isCongruenceMonoidPrime_iff_bounded (d p : ℕ) :
    IsCongruenceMonoidPrime d p ↔
      p ∈ congruenceMonoid d ∧ p ≠ 1 ∧
        ∀ a ∈ Finset.Icc 1 p, a ∣ p → a ∈ congruenceMonoid d →
          p / a ∈ congruenceMonoid d → a = 1 ∨ a = p := by
  constructor
  · rintro ⟨hp, hp1, hmul⟩
    refine ⟨hp, hp1, fun a ha had haD hqD ↦ ?_⟩
    rcases hmul a haD (p / a) hqD (Nat.mul_div_cancel' had).symm with rfl | hq1
    · exact Or.inl rfl
    · right
      calc
        a = a * 1 := (mul_one a).symm
        _ = a * (p / a) := by rw [hq1]
        _ = p := Nat.mul_div_cancel' had
  · rintro ⟨hp, hp1, hbd⟩
    have hp0 : p ≠ 0 := fun h ↦ zero_notMem_congruenceMonoid d (h ▸ hp)
    refine ⟨hp, hp1, fun a ha b hb hab ↦ ?_⟩
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, zero_mul] at hab
      exact hp0 hab
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, mul_zero] at hab
      exact hp0 hab
    have hap : a ≤ p := by
      calc
        a = a * 1 := (mul_one a).symm
        _ ≤ a * b := Nat.mul_le_mul_left a hb0
        _ = p := hab.symm
    have hdiv : p / a = b := by rw [hab, Nat.mul_div_cancel_left b ha0]
    rcases hbd a (Finset.mem_Icc.mpr ⟨ha0, hap⟩) ⟨b, hab⟩ ha (hdiv ▸ hb) with rfl | rfl
    · exact Or.inl rfl
    · right
      exact (Nat.mul_right_inj hp0).mp (by simpa [mul_one] using hab.symm)

instance instDecidableIsCongruenceMonoidPrime (d p : ℕ) :
    Decidable (IsCongruenceMonoidPrime d p) :=
  decidable_of_iff _ (isCongruenceMonoidPrime_iff_bounded d p).symm

/-- Congruence-monoid primality in `𝔸_d` is equivalent to `primeInSubset 𝔸_d p`. -/
theorem isCongruenceMonoidPrime_iff_primeInSubset (d p : ℕ) :
    IsCongruenceMonoidPrime d p ↔ primeInSubset (congruenceMonoid d) p :=
  (primeInSubset_iff_mul_of_dvd_closed (zero_notMem_congruenceMonoid d)
    (fun _ hx _ hy hyx ↦ dvd_cofactor_mem_congruenceMonoid hx hy hyx) p).symm

/-- For `2 ≤ d` and `p ∈ congruenceMonoid d`, `IsCongruenceMonoidPrime d p` is equivalent to
irreducibility of `⟨p, hp⟩` in `congruenceSubmonoid d hd`. -/
theorem isCongruenceMonoidPrime_iff_irreducible {d p : ℕ} (hd : 2 ≤ d)
    (hp : p ∈ congruenceMonoid d) :
    IsCongruenceMonoidPrime d p ↔ Irreducible (⟨p, hp⟩ : congruenceSubmonoid d hd) := by
  constructor
  · rintro ⟨_, hp1, hmul⟩
    refine ⟨?_, ?_⟩
    · rw [isUnit_congruenceSubmonoid_iff]
      exact hp1
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : p = a * b := congrArg Subtype.val hab
      rcases hmul a ha b hb hab' with rfl | rfl
      · exact Or.inl (by rw [isUnit_congruenceSubmonoid_iff])
      · exact Or.inr (by rw [isUnit_congruenceSubmonoid_iff])
  · intro hirr
    refine ⟨hp, ?_, ?_⟩
    · have hnu := hirr.not_isUnit
      rwa [isUnit_congruenceSubmonoid_iff] at hnu
    · intro a ha b hb hab
      have hab' : (⟨p, hp⟩ : congruenceSubmonoid d hd) = ⟨a, ha⟩ * ⟨b, hb⟩ := Subtype.ext hab
      rcases hirr.isUnit_or_isUnit hab' with haU | hbU
      · exact Or.inl ((isUnit_congruenceSubmonoid_iff hd _).mp haU)
      · exact Or.inr ((isUnit_congruenceSubmonoid_iff hd _).mp hbU)

/-- Every ordinary prime `p` belonging to `congruenceMonoid d` is prime in `𝔸_d`. -/
theorem isCongruenceMonoidPrime_of_prime {d p : ℕ} (hp : p.Prime)
    (hmem : p ∈ congruenceMonoid d) : IsCongruenceMonoidPrime d p := by
  refine ⟨hmem, hp.ne_one, fun a _ b _ hab ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd a ⟨b, hab⟩ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ((Nat.mul_right_inj hp.ne_zero).mp (by simpa [mul_one] using hab.symm))

/-- A product `p * q` of two ordinary primes lying in `congruenceMonoid d`, neither of which lies
in `congruenceMonoid d`, is prime in `𝔸_d`. -/
theorem isCongruenceMonoidPrime_of_mul_two_primes {d p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hmem : p * q ∈ congruenceMonoid d)
    (hp_not : p ∉ congruenceMonoid d) (hq_not : q ∉ congruenceMonoid d) :
    IsCongruenceMonoidPrime d (p * q) := by
  have hpq1 : p * q ≠ 1 := by
    intro h
    exact hp.ne_one (Nat.dvd_one.mp ⟨q, h.symm⟩)
  refine ⟨hmem, hpq1, fun a ha b hb hab ↦ ?_⟩
  rcases Nat.dvd_mul.mp ⟨b, hab⟩ with ⟨a₁, a₂, ha₁, ha₂, rfl⟩
  rcases (Nat.dvd_prime hp).mp ha₁ with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp ha₂ with rfl | rfl
  · exact Or.inl (one_mul 1)
  · exfalso; exact hq_not (by simpa [one_mul] using ha)
  · exfalso; exact hp_not (by simpa [mul_one] using ha)
  · right
    exact (Nat.mul_right_inj (mul_ne_zero hp.ne_zero hq.ne_zero)).mp
      (by simpa [mul_one] using hab.symm)

/-- A product `p * q * r` of three ordinary primes lying in `congruenceMonoid d`, none of whose
six proper nontrivial subproducts lies in `congruenceMonoid d`, is prime in `𝔸_d`. -/
theorem isCongruenceMonoidPrime_of_mul_three_primes {d p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hmem : p * q * r ∈ congruenceMonoid d)
    (hp_not : p ∉ congruenceMonoid d) (hq_not : q ∉ congruenceMonoid d)
    (hr_not : r ∉ congruenceMonoid d) (hpq_not : p * q ∉ congruenceMonoid d)
    (hpr_not : p * r ∉ congruenceMonoid d) (hqr_not : q * r ∉ congruenceMonoid d) :
    IsCongruenceMonoidPrime d (p * q * r) := by
  have hpqr0 : p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have hpqr1 : p * q * r ≠ 1 := by
    intro h
    exact hr.ne_one (Nat.dvd_one.mp ⟨p * q, h.symm.trans (mul_comm (p * q) r)⟩)
  refine ⟨hmem, hpqr1, fun a ha b hb hab ↦ ?_⟩
  rcases Nat.dvd_mul.mp ⟨b, hab⟩ with ⟨a₁₂, a₃, ha₁₂, ha₃, rfl⟩
  rcases Nat.dvd_mul.mp ha₁₂ with ⟨a₁, a₂, ha₁, ha₂, rfl⟩
  rcases (Nat.dvd_prime hp).mp ha₁ with rfl | rfl <;>
    rcases (Nat.dvd_prime hq).mp ha₂ with rfl | rfl <;>
    rcases (Nat.dvd_prime hr).mp ha₃ with rfl | rfl
  · exact Or.inl (by simp)
  · exfalso; exact hr_not (by simpa using ha)
  · exfalso; exact hq_not (by simpa using ha)
  · exfalso; exact hqr_not (by simpa using ha)
  · exfalso; exact hp_not (by simpa using ha)
  · exfalso; exact hpr_not (by simpa using ha)
  · exfalso; exact hpq_not (by simpa using ha)
  · right
    exact (Nat.mul_right_inj hpqr0).mp (by simpa [mul_one] using hab.symm)

/-! ### Examples in `𝔸_4` (Including the `33` Discrepancy) -/

/-- Elements of `𝔸_4` up to `45`. -/
theorem filter_Icc_45_congruenceMonoid_four :
    (Finset.Icc 1 45).filter (· ∈ congruenceMonoid 4) =
      {1, 5, 9, 13, 17, 21, 25, 29, 33, 37, 41, 45} := by
  decide

/-- `5`, `13`, `17`, `29`, `37`, `41` are ordinary primes in `𝔸_4`, hence prime in `𝔸_4`. -/
theorem isCongruenceMonoidPrime_four_5 : IsCongruenceMonoidPrime 4 5 := by decide

/-- `13` is prime in `𝔸_4`. -/
theorem isCongruenceMonoidPrime_four_13 : IsCongruenceMonoidPrime 4 13 := by decide

/-- `17` is prime in `𝔸_4`. -/
theorem isCongruenceMonoidPrime_four_17 : IsCongruenceMonoidPrime 4 17 := by decide

/-- `29` is prime in `𝔸_4`. -/
theorem isCongruenceMonoidPrime_four_29 : IsCongruenceMonoidPrime 4 29 := by decide

/-- `37` is prime in `𝔸_4`. -/
theorem isCongruenceMonoidPrime_four_37 : IsCongruenceMonoidPrime 4 37 := by decide

/-- `41` is prime in `𝔸_4`. -/
theorem isCongruenceMonoidPrime_four_41 : IsCongruenceMonoidPrime 4 41 := by decide

/-- `9` is composite in `ℕ` yet prime in `𝔸_4`. -/
theorem isCongruenceMonoidPrime_four_9 : ¬ Nat.Prime 9 ∧ IsCongruenceMonoidPrime 4 9 := by
  decide

/-- `21` is composite in `ℕ` yet prime in `𝔸_4`. -/
theorem isCongruenceMonoidPrime_four_21 : ¬ Nat.Prime 21 ∧ IsCongruenceMonoidPrime 4 21 := by
  decide

/-- `33` is composite in `ℕ` yet prime in `𝔸_4` (correcting the claim in `modprimes.tex`
line 298). -/
theorem isCongruenceMonoidPrime_four_33 : ¬ Nat.Prime 33 ∧ IsCongruenceMonoidPrime 4 33 := by
  decide

/-- `25` is not prime in `𝔸_4` because `25 = 5 * 5` with `5 ∈ 𝔸_4`. -/
theorem not_isCongruenceMonoidPrime_four_25 : ¬ IsCongruenceMonoidPrime 4 25 := by
  intro h
  rcases h.2.2 5 (by decide) 5 (by decide) rfl with h1 | h1 <;> omega

/-- `45` is not prime in `𝔸_4` because `45 = 5 * 9` with `5, 9 ∈ 𝔸_4`. -/
theorem not_isCongruenceMonoidPrime_four_45 : ¬ IsCongruenceMonoidPrime 4 45 := by
  intro h
  rcases h.2.2 5 (by decide) 9 (by decide) rfl with h1 | h1 <;> omega

/-- There exist natural numbers that are not prime in `ℕ` yet are prime in `𝔸_4`. -/
theorem exists_not_natPrime_isCongruenceMonoidPrime_four :
    ∃ p, ¬ p.Prime ∧ IsCongruenceMonoidPrime 4 p :=
  ⟨9, isCongruenceMonoidPrime_four_9.1, isCongruenceMonoidPrime_four_9.2⟩

/-! ### Prime Counting Functions, Estimates, and Ratios -/

/-- The classical prime counting function `π(x) = #{p ∈ {1, ..., x} | p prime}`. -/
def primeCounting (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter Nat.Prime).card

/-- Definitional unfolding lemma for `primeCounting`. -/
theorem primeCounting_def (x : ℕ) :
    primeCounting x = ((Finset.Icc 1 x).filter Nat.Prime).card := by
  rfl

/-- Agreement with Mathlib's `Nat.primeCounting`. -/
@[simp, grind =] theorem primeCounting_eq_nat_primeCounting (x : ℕ) :
    primeCounting x = Nat.primeCounting x := by
  rw [primeCounting_def, ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]

/-- `primeCounting` is monotone. -/
theorem primeCounting_mono : Monotone primeCounting := by
  intro x y hxy
  simp only [primeCounting_eq_nat_primeCounting]
  exact Nat.monotone_primeCounting hxy

/-- The congruence monoid prime counting function
`π_d(x) = #{p ∈ {1, ..., x} | IsCongruenceMonoidPrime d p}`. -/
def congruencePrimeCount (d x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun p ↦ IsCongruenceMonoidPrime d p)).card

/-- Definitional unfolding lemma for `congruencePrimeCount`. -/
theorem congruencePrimeCount_def (d x : ℕ) :
    congruencePrimeCount d x =
      ((Finset.Icc 1 x).filter (fun p ↦ IsCongruenceMonoidPrime d p)).card := by
  rfl

/-- `congruencePrimeCount d` is monotone. -/
theorem congruencePrimeCount_mono (d : ℕ) : Monotone (congruencePrimeCount d) := by
  intro x y hxy
  refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
  exact Finset.Icc_subset_Icc_right hxy

/-- `congruencePrimeCount d 0 = 0`. -/
@[simp] theorem congruencePrimeCount_zero (d : ℕ) : congruencePrimeCount d 0 = 0 := by
  simp [congruencePrimeCount_def]

/-- `congruencePrimeCount d 1 = 0`. -/
@[simp] theorem congruencePrimeCount_one (d : ℕ) : congruencePrimeCount d 1 = 0 := by
  rw [congruencePrimeCount_def, Finset.Icc_self, Finset.filter_eq_empty_iff.mpr, Finset.card_empty]
  intro p hp
  simp only [Finset.mem_singleton] at hp
  subst hp
  exact fun h ↦ h.2.1 rfl

/-- Filtering `Finset.Icc 1 x` by `· ∈ congruenceMonoid d` before `IsCongruenceMonoidPrime d`
leaves `congruencePrimeCount d x` unchanged. -/
theorem congruencePrimeCount_eq_card_filter_mem (d x : ℕ) :
    congruencePrimeCount d x =
      (((Finset.Icc 1 x).filter (· ∈ congruenceMonoid d)).filter
        (fun p ↦ IsCongruenceMonoidPrime d p)).card := by
  rw [congruencePrimeCount_def, Finset.filter_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Expressing `congruencePrimeCount d ⌊x⌋₊` directly with the real cutoff `(p : ℝ) ≤ x` for
`0 ≤ x`. -/
theorem congruencePrimeCount_floor_eq_card_real (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    congruencePrimeCount d ⌊x⌋₊ =
      ((Finset.Icc 1 ⌊x⌋₊).filter
        (fun (p : ℕ) ↦ (p : ℝ) ≤ x ∧ IsCongruenceMonoidPrime d p)).card := by
  rw [congruencePrimeCount_def]
  refine congrArg Finset.card ?_
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_floor_iff hx]
  exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ ↦ ⟨⟨h1, h2⟩, h2, hp⟩, fun ⟨h1, _, hp⟩ ↦ ⟨h1, hp⟩⟩

/-- Every ordinary prime `p ≡ 1 (mod d)` is prime in `𝔸_d`, giving the lower bound
`π(x; d, 1) ≤ π_d(x)`. -/
theorem primeCounting_modEq_one_le_congruencePrimeCount (d x : ℕ) :
    ((Finset.Icc 1 x).filter (fun p ↦ p.Prime ∧ p % d = 1)).card ≤ congruencePrimeCount d x := by
  rw [congruencePrimeCount_def]
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, isCongruenceMonoidPrime_of_prime hp.2.1 hp.2.2⟩

/-- The paper's conjectured estimate `x / (d * (ln x) ^ (1 / d))` for `π_d(x)`. -/
noncomputable def congruencePrimeEstimate (d : ℕ) (x : ℝ) : ℝ :=
  x / ((d : ℝ) * (Real.log x) ^ ((1 : ℝ) / (d : ℝ)))

/-- Definitional unfolding lemma for `congruencePrimeEstimate`. -/
theorem congruencePrimeEstimate_def (d : ℕ) (x : ℝ) :
    congruencePrimeEstimate d x = x / ((d : ℝ) * (Real.log x) ^ ((1 : ℝ) / (d : ℝ))) := by
  rfl

/-- Positivity of `congruencePrimeEstimate d x` for `0 < d` and `1 < x`. -/
theorem congruencePrimeEstimate_pos {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 1 < x) :
    0 < congruencePrimeEstimate d x := by
  rw [congruencePrimeEstimate_def]
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog : 0 < Real.log x := Real.log_pos hx
  positivity

/-- The normalized ratio `R_d(x) = π_d(⌊x⌋₊) / (x / (d * (ln x) ^ (1 / d)))`. -/
noncomputable def congruencePrimeRatio (d : ℕ) (x : ℝ) : ℝ :=
  (congruencePrimeCount d ⌊x⌋₊ : ℝ) / congruencePrimeEstimate d x

/-- Definitional unfolding lemma for `congruencePrimeRatio`. -/
theorem congruencePrimeRatio_def (d : ℕ) (x : ℝ) :
    congruencePrimeRatio d x =
      (congruencePrimeCount d ⌊x⌋₊ : ℝ) / congruencePrimeEstimate d x := by
  rfl

/-- Nonnegativity of `congruencePrimeRatio d x` for `1 ≤ x`. -/
theorem congruencePrimeRatio_nonneg (d : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ congruencePrimeRatio d x := by
  rw [congruencePrimeRatio_def, congruencePrimeEstimate_def]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  positivity

/-! ### Table 1 Counterexamples and True Largest `𝔸_d`-Primes `≤ 10000` -/

/-- Table 1 (`d = 3`): `10000 ∈ 𝔸_3` is `≤ 10000`, yet `10000 = 4 * 2500` is not prime in `𝔸_3`. -/
theorem table1_not_prime_d3 :
    10000 ∈ congruenceMonoid 3 ∧ 10000 ≤ 10000 ∧ ¬ IsCongruenceMonoidPrime 3 10000 := by
  refine ⟨by norm_num, le_rfl, fun h ↦ ?_⟩
  rcases h.2.2 4 (by norm_num) 2500 (by norm_num) (by norm_num) with h1 | h1 <;> omega

/-- Table 1 (`d = 5`): `9996 ∈ 𝔸_5` is `≤ 10000`, yet `9996 = 6 * 1666` is not prime in `𝔸_5`. -/
theorem table1_not_prime_d5 :
    9996 ∈ congruenceMonoid 5 ∧ 9996 ≤ 10000 ∧ ¬ IsCongruenceMonoidPrime 5 9996 := by
  refine ⟨by norm_num, by omega, fun h ↦ ?_⟩
  rcases h.2.2 6 (by norm_num) 1666 (by norm_num) (by norm_num) with h1 | h1 <;> omega

/-- Table 1 (`d = 9`): `10000 ∈ 𝔸_9` is `≤ 10000`, yet `10000 = 10 * 1000` is not prime in `𝔸_9`. -/
theorem table1_not_prime_d9 :
    10000 ∈ congruenceMonoid 9 ∧ 10000 ≤ 10000 ∧ ¬ IsCongruenceMonoidPrime 9 10000 := by
  refine ⟨by norm_num, le_rfl, fun h ↦ ?_⟩
  rcases h.2.2 10 (by norm_num) 1000 (by norm_num) (by norm_num) with h1 | h1 <;> omega

/-- Table 1 (`d = 11`): `10000 ∈ 𝔸_11` is `≤ 10000`, yet `10000 = 100 * 100` is not prime in
`𝔸_11`. -/
theorem table1_not_prime_d11 :
    10000 ∈ congruenceMonoid 11 ∧ 10000 ≤ 10000 ∧ ¬ IsCongruenceMonoidPrime 11 10000 := by
  refine ⟨by norm_num, le_rfl, fun h ↦ ?_⟩
  rcases h.2.2 100 (by norm_num) 100 (by norm_num) (by norm_num) with h1 | h1 <;> omega

private theorem not_cmp_of_split {d a b m : ℕ} (ha : a ∈ congruenceMonoid d)
    (hb : b ∈ congruenceMonoid d) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : m = a * b) :
    ¬ IsCongruenceMonoidPrime d m := by
  intro hm
  rcases hm.2.2 a ha b hb hab with rfl | rfl
  · exact ha1 rfl
  · exact hb1 rfl

/-- True largest `𝔸_3`-prime `≤ 10000` is `9985 = 5 * 1997`. -/
theorem table1_largestPrime_d3 :
    IsCongruenceMonoidPrime 3 9985 ∧ 9985 ≤ 10000 ∧
      ∀ m, 9985 < m → m ≤ 10000 → ¬ IsCongruenceMonoidPrime 3 m := by
  have hp : IsCongruenceMonoidPrime 3 9985 := by
    rw [show (9985 : ℕ) = 5 * 1997 by norm_num]
    exact isCongruenceMonoidPrime_of_mul_two_primes (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, by omega, fun m hlt hle hm ↦ ?_⟩
  have hmod : m % 3 = 1 := hm.1
  rcases show m = 9988 ∨ m = 9991 ∨ m = 9994 ∨ m = 9997 ∨ m = 10000 by omega with
    rfl | rfl | rfl | rfl | rfl
  · exact not_cmp_of_split (d := 3) (a := 4) (b := 2497)
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) hm
  · exact not_cmp_of_split (d := 3) (a := 97) (b := 103)
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) hm
  · exact not_cmp_of_split (d := 3) (a := 19) (b := 526)
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) hm
  · exact not_cmp_of_split (d := 3) (a := 13) (b := 769)
      (by norm_num) (by norm_num) (by omega) (by omega) (by norm_num) hm
  · exact table1_not_prime_d3.2.2 hm

/-- True largest `𝔸_5`-prime `≤ 10000` is `9991 = 97 * 103`. -/
theorem table1_largestPrime_d5 :
    IsCongruenceMonoidPrime 5 9991 ∧ 9991 ≤ 10000 ∧
      ∀ m, 9991 < m → m ≤ 10000 → ¬ IsCongruenceMonoidPrime 5 m := by
  have hp : IsCongruenceMonoidPrime 5 9991 := by
    rw [show (9991 : ℕ) = 97 * 103 by norm_num]
    exact isCongruenceMonoidPrime_of_mul_two_primes (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, by omega, fun m hlt hle hm ↦ ?_⟩
  have hmod : m % 5 = 1 := hm.1
  have hm9996 : m = 9996 := by omega
  subst hm9996
  exact table1_not_prime_d5.2.2 hm

/-- True largest `𝔸_7`-prime `≤ 10000` is `9997 = 13 * 769`. -/
theorem table1_largestPrime_d7 :
    IsCongruenceMonoidPrime 7 9997 ∧ 9997 ≤ 10000 ∧
      ∀ m, 9997 < m → m ≤ 10000 → ¬ IsCongruenceMonoidPrime 7 m := by
  have hp : IsCongruenceMonoidPrime 7 9997 := by
    rw [show (9997 : ℕ) = 13 * 769 by norm_num]
    exact isCongruenceMonoidPrime_of_mul_two_primes (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, by omega, fun m hlt hle hm ↦ ?_⟩
  have hmod : m % 7 = 1 := hm.1
  omega

/-- True largest `𝔸_9`-prime `≤ 10000` is `9991 = 97 * 103`. -/
theorem table1_largestPrime_d9 :
    IsCongruenceMonoidPrime 9 9991 ∧ 9991 ≤ 10000 ∧
      ∀ m, 9991 < m → m ≤ 10000 → ¬ IsCongruenceMonoidPrime 9 m := by
  have hp : IsCongruenceMonoidPrime 9 9991 := by
    rw [show (9991 : ℕ) = 97 * 103 by norm_num]
    exact isCongruenceMonoidPrime_of_mul_two_primes (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, by omega, fun m hlt hle hm ↦ ?_⟩
  have hmod : m % 9 = 1 := hm.1
  have hm10000 : m = 10000 := by omega
  subst hm10000
  exact table1_not_prime_d9.2.2 hm

/-- True largest `𝔸_11`-prime `≤ 10000` is `9989 = 7 * 1427`. -/
theorem table1_largestPrime_d11 :
    IsCongruenceMonoidPrime 11 9989 ∧ 9989 ≤ 10000 ∧
      ∀ m, 9989 < m → m ≤ 10000 → ¬ IsCongruenceMonoidPrime 11 m := by
  have hp : IsCongruenceMonoidPrime 11 9989 := by
    rw [show (9989 : ℕ) = 7 * 1427 by norm_num]
    exact isCongruenceMonoidPrime_of_mul_two_primes (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, by omega, fun m hlt hle hm ↦ ?_⟩
  have hmod : m % 11 = 1 := hm.1
  have hm10000 : m = 10000 := by omega
  subst hm10000
  exact table1_not_prime_d11.2.2 hm

/-- True largest `𝔸_13`-prime `≤ 10000` is `9998 = 2 * 4999`. -/
theorem table1_largestPrime_d13 :
    IsCongruenceMonoidPrime 13 9998 ∧ 9998 ≤ 10000 ∧
      ∀ m, 9998 < m → m ≤ 10000 → ¬ IsCongruenceMonoidPrime 13 m := by
  have hp : IsCongruenceMonoidPrime 13 9998 := by
    rw [show (9998 : ℕ) = 2 * 4999 by norm_num]
    exact isCongruenceMonoidPrime_of_mul_two_primes (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, by omega, fun m hlt hle hm ↦ ?_⟩
  have hmod : m % 13 = 1 := hm.1
  omega

/-- True largest `𝔸_21`-prime `≤ 10000` is `9997 = 13 * 769`. -/
theorem table1_largestPrime_d21 :
    IsCongruenceMonoidPrime 21 9997 ∧ 9997 ≤ 10000 ∧
      ∀ m, 9997 < m → m ≤ 10000 → ¬ IsCongruenceMonoidPrime 21 m := by
  have hp : IsCongruenceMonoidPrime 21 9997 := by
    rw [show (9997 : ℕ) = 13 * 769 by norm_num]
    exact isCongruenceMonoidPrime_of_mul_two_primes (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, by omega, fun m hlt hle hm ↦ ?_⟩
  have hmod : m % 21 = 1 := hm.1
  omega

/-- True largest `𝔸_50`-prime `≤ 10000` is `9951 = 3 * 31 * 107`. -/
theorem table1_largestPrime_d50 :
    IsCongruenceMonoidPrime 50 9951 ∧ 9951 ≤ 10000 ∧
      ∀ m, 9951 < m → m ≤ 10000 → ¬ IsCongruenceMonoidPrime 50 m := by
  have hp : IsCongruenceMonoidPrime 50 9951 := by
    rw [show (9951 : ℕ) = 3 * 31 * 107 by norm_num]
    exact isCongruenceMonoidPrime_of_mul_three_primes (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, by omega, fun m hlt hle hm ↦ ?_⟩
  have hmod : m % 50 = 1 := hm.1
  omega

end Papers.arxiv_2510_15255
