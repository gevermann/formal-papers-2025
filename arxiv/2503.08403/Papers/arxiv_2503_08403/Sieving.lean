module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Priestley, Petros Wallden, "A
   Practically Scalable Approach to the Closest Vector Problem for Sieving via QAOA with Fixed
   Angles", arXiv:2503.08403, https://arxiv.org/abs/2503.08403, DOI:
   https://doi.org/10.1088/2058-9565/ae4cc6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.SmoothNumbers

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime Factorisation and Sieving via Smooth Relation Pairs

This module formalizes Section 2.1 (`sec:background-factoring-and-sieving`,
`main.tex:132-171`) of Priestley and Wallden (`arXiv:2503.08403`):

* Definition 2.1 (`main.tex:136-138`): integer factorisation (`IsFactorisationSolution`).
* The signed prime basis `P_n = {p_0, p_1, ..., p_n}` (`main.tex:140`) with `p_0 = -1` and `p_i`
  the `i`-th prime (`nthPrime`, `primeBasisElem`).
* Definition 2.2 (`main.tex:142-144`): `p_n`-smooth natural numbers and integers (`IsSmoothNat`,
  `IsSmoothInt`), shown equivalent to Mathlib's `Nat.smoothNumbers`.
* Definition 2.3 (`def:sr-pair`, `eq:sr-pair-criterion`, `main.tex:146-151`): `p_n`-smooth
  relation pairs (`IsSmoothRelationPair`).
* Equations (2)-(4) (`eq:solutions-to-factoring`, `main.tex:155-169`): congruence-of-squares
  reduction from smooth relation pairs to nontrivial factors `gcd(X ± 1, N)` of `N`, together
  with mod-2 linear-algebra existence theorems for `n + 2` pairs unconditionally and `n + 1` pairs
  whenever the prime basis contains a quadratic non-residue modulo some odd prime factor of `N`.
-/

public section

namespace Papers.arxiv_2503_08403

/-! ### Definition 2.1: Integer factorisation problem -/

/-- Definition 2.1 (`main.tex:136-138`): `(p, q)` solves the integer factorisation problem for
`N` when `p` and `q` are primes with `p < q` and `N = p * q`. -/
def IsFactorisationSolution (N p q : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ N = p * q

/-- Any solution of the integer factorisation problem yields a composite integer `N > 2`. -/
theorem isFactorisationSolution_composite_gt_two {N p q : ℕ}
    (h : IsFactorisationSolution N p q) : 2 < N ∧ ¬ Nat.Prime N := by
  rcases h with ⟨hp, hq, hpq, rfl⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hq3 : 3 ≤ q := by omega
  refine ⟨by nlinarith, fun hmul => ?_⟩
  rcases (Nat.prime_mul_iff.mp hmul) with ⟨_, hq1⟩ | ⟨_, hp1⟩
  · exact hq.ne_one hq1
  · exact hp.ne_one hp1

/-- Witness noting that Definition 2.1 (`main.tex:136-138`) requires distinct prime factors:
`N = 9` is an odd composite integer greater than `2` that has no representation `N = p * q`
with primes `p < q`. -/
theorem exists_odd_composite_no_distinct_prime_pair :
    ∃ N : ℕ, Odd N ∧ 2 < N ∧ ¬ Nat.Prime N ∧ ∀ p q, ¬ IsFactorisationSolution N p q := by
  refine ⟨9, ⟨4, rfl⟩, by omega, by decide, fun p q ⟨hp, hq, hpq, h9⟩ => ?_⟩
  have hp3 : p ∣ 3 ^ 2 := ⟨q, by omega⟩
  have hq3 : q ∣ 3 ^ 2 := ⟨p, by linarith⟩
  have hp_eq : p = 3 :=
    (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow hp3)
  have hq_eq : q = 3 :=
    (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hq3)
  omega

/-! ### Prime basis `P_n` and Definition 2.2: Smooth numbers -/

/-- The `(i + 1)`-th prime number (`p_1 = 2`, `p_2 = 3`, ...), zero-indexed via `Nat.nth`. -/
noncomputable def nthPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime i

/-- Every `nthPrime i` is prime. -/
theorem prime_nthPrime (i : ℕ) : Nat.Prime (nthPrime i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

/-- `nthPrime` is strictly increasing. -/
theorem strictMono_nthPrime : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Every `nthPrime i` is at least `2`. -/
theorem two_le_nthPrime (i : ℕ) : 2 ≤ nthPrime i :=
  (prime_nthPrime i).two_le

/-- Every `nthPrime i` is positive. -/
theorem nthPrime_pos (i : ℕ) : 0 < nthPrime i :=
  (prime_nthPrime i).pos

/-- Every `nthPrime i` is nonzero. -/
theorem nthPrime_ne_zero (i : ℕ) : nthPrime i ≠ 0 :=
  (prime_nthPrime i).ne_zero

/-- The first prime (`0`-indexed) is `2`. -/
@[simp]
theorem nthPrime_zero : nthPrime 0 = 2 :=
  Nat.nth_prime_zero_eq_two

/-- The second prime (`0`-indexed) is `3`. -/
@[simp]
theorem nthPrime_one : nthPrime 1 = 3 :=
  Nat.nth_prime_one_eq_three

/-- The signed prime basis element `p_i ∈ P_n` (`main.tex:140`), with `p_0 = -1` and
`p_{i+1} = nthPrime i`. -/
noncomputable def primeBasisElem {n : ℕ} (i : Fin (n + 1)) : ℤ :=
  Fin.cases (-1 : ℤ) (fun j : Fin n => (nthPrime j.val : ℤ)) i

@[simp]
theorem primeBasisElem_zero {n : ℕ} : primeBasisElem (n := n) 0 = -1 := by
  simp [primeBasisElem]

@[simp]
theorem primeBasisElem_succ {n : ℕ} (j : Fin n) :
    primeBasisElem j.succ = (nthPrime j.val : ℤ) := by
  simp [primeBasisElem]

/-- Every element of the signed prime basis `P_n` is nonzero. -/
theorem primeBasisElem_ne_zero {n : ℕ} (i : Fin (n + 1)) : primeBasisElem i ≠ 0 := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp [nthPrime_ne_zero]

/-- Definition 2.2 (`main.tex:142-144`), positive integer form: `m` is `p_n`-smooth when it
factors as a product of powers of the first `n` primes `p_1, ..., p_n`. -/
def IsSmoothNat (n m : ℕ) : Prop :=
  ∃ e : Fin n → ℕ, m = ∏ i : Fin n, nthPrime i.val ^ e i

/-- Definition 2.2 (`main.tex:142-144`), signed integer form: `z` is `p_n`-smooth with respect to
`P_n = {-1, p_1, ..., p_n}` when `z = ∏_{i=0}^n p_i^{e_i}` for `e_i ∈ ℕ`. -/
def IsSmoothInt (n : ℕ) (z : ℤ) : Prop :=
  ∃ e : Fin (n + 1) → ℕ, z = ∏ i : Fin (n + 1), primeBasisElem i ^ e i

/-- Any product of powers of the first `n` primes is `p_n`-smooth. -/
theorem isSmoothNat_of_eq_prod {n m : ℕ} (e : Fin n → ℕ)
    (hm : m = ∏ i : Fin n, nthPrime i.val ^ e i) : IsSmoothNat n m :=
  ⟨e, hm⟩

/-- Every `p_n`-smooth natural number is positive. -/
theorem pos_of_isSmoothNat {n m : ℕ} (hm : IsSmoothNat n m) : 0 < m := by
  rcases hm with ⟨e, rfl⟩
  exact Finset.prod_pos fun i _ => pow_pos (nthPrime_pos i.val) _

/-- `1` is `p_n`-smooth for every `n`. -/
theorem isSmoothNat_one (n : ℕ) : IsSmoothNat n 1 :=
  ⟨fun _ => 0, by simp⟩

/-- Products of `p_n`-smooth natural numbers are `p_n`-smooth. -/
theorem isSmoothNat_mul {n a b : ℕ} (ha : IsSmoothNat n a) (hb : IsSmoothNat n b) :
    IsSmoothNat n (a * b) := by
  rcases ha with ⟨ea, rfl⟩
  rcases hb with ⟨eb, rfl⟩
  refine ⟨fun i => ea i + eb i, ?_⟩
  simp [pow_add, Finset.prod_mul_distrib]

/-- Characterization of `IsSmoothNat`: `m` is `p_n`-smooth if and only if `m ≠ 0` and every prime
divisor of `m` is one of the first `n` primes. -/
theorem isSmoothNat_iff_prime_dvd {n m : ℕ} :
    IsSmoothNat n m ↔ m ≠ 0 ∧ ∀ p : ℕ, p.Prime → p ∣ m → ∃ i : Fin n, nthPrime i.val = p := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨(pos_of_isSmoothNat ⟨e, rfl⟩).ne', fun p hp hdvd => ?_⟩
    have hfin : ∀ (s : Finset (Fin n)), p ∣ ∏ i ∈ s, nthPrime i.val ^ e i →
        ∃ i ∈ s, p ∣ nthPrime i.val ^ e i := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        intro h1
        exact absurd (Nat.le_of_dvd one_pos h1) (by have := hp.two_le; omega)
      | cons a s ha ih =>
        intro hprod
        rw [Finset.prod_cons] at hprod
        rcases hp.dvd_mul.mp hprod with hpa | hps
        · exact ⟨a, Finset.mem_cons_self a s, hpa⟩
        · obtain ⟨i, hi, hpi⟩ := ih hps
          exact ⟨i, Finset.mem_cons_of_mem hi, hpi⟩
    obtain ⟨i, _, hi⟩ := hfin Finset.univ hdvd
    have hp_dvd : p ∣ nthPrime i.val := hp.dvd_of_dvd_pow hi
    have heq : p = nthPrime i.val :=
      (Nat.prime_dvd_prime_iff_eq hp (prime_nthPrime i.val)).mp hp_dvd
    exact ⟨i, heq.symm⟩
  · rintro ⟨hm0, hfac⟩
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm1 : m = 1
      · subst hm1
        exact isSmoothNat_one n
      · have hp : m.minFac.Prime := Nat.minFac_prime hm1
        have hpdvd : m.minFac ∣ m := Nat.minFac_dvd m
        obtain ⟨i, hi⟩ := hfac m.minFac hp hpdvd
        have hq_pos : 0 < m / m.minFac :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpdvd) hp.pos
        have hq_lt : m / m.minFac < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt
        have hq_smooth : IsSmoothNat n (m / m.minFac) :=
          ih (m / m.minFac) hq_lt hq_pos.ne' fun q hq hqdvd =>
            hfac q hq (hqdvd.trans (Nat.div_dvd_of_dvd hpdvd))
        have hp_smooth : IsSmoothNat n m.minFac := by
          refine ⟨fun j => if j = i then 1 else 0, ?_⟩
          simp [hi]
        rw [← Nat.mul_div_cancel' hpdvd]
        exact isSmoothNat_mul hp_smooth hq_smooth

/-- Equivalence between `IsSmoothNat (n + 1)` and Mathlib's `Nat.smoothNumbers (p_{n+1} + 1)`. -/
theorem isSmoothNat_succ_iff_mem_smoothNumbers {n m : ℕ} :
    IsSmoothNat (n + 1) m ↔ m ∈ Nat.smoothNumbers (nthPrime n + 1) := by
  rw [isSmoothNat_iff_prime_dvd, Nat.mem_smoothNumbers']
  constructor
  · rintro ⟨-, h⟩ p hp hdvd
    obtain ⟨i, rfl⟩ := h p hp hdvd
    have hle : nthPrime i.val ≤ nthPrime n :=
      strictMono_nthPrime.monotone (Nat.lt_succ_iff.mp i.isLt)
    omega
  · intro h
    have hm0 : m ≠ 0 := by
      intro hm0
      subst hm0
      have hq := h (nthPrime (n + 1)) (prime_nthPrime (n + 1)) (dvd_zero _)
      have hlt : nthPrime n < nthPrime (n + 1) := strictMono_nthPrime (Nat.lt_succ_self n)
      omega
    refine ⟨hm0, fun p hp hdvd => ?_⟩
    have hlt : p < nthPrime n + 1 := h p hp hdvd
    have hle : p ≤ nthPrime n := Nat.lt_succ_iff.mp hlt
    have hc : Nat.count Nat.Prime p < n + 1 := by
      have hmono : Nat.count Nat.Prime p ≤ Nat.count Nat.Prime (nthPrime n) :=
        Nat.count_monotone Nat.Prime hle
      have hcnt : Nat.count Nat.Prime (nthPrime n) = n :=
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime n
      omega
    refine ⟨⟨Nat.count Nat.Prime p, hc⟩, ?_⟩
    exact Nat.nth_count hp

/-- For `n = 0`, `IsSmoothNat 0 m` holds iff `m = 1` (i.e. `m ∈ Nat.smoothNumbers 1`). -/
theorem isSmoothNat_zero_iff {m : ℕ} : IsSmoothNat 0 m ↔ m ∈ Nat.smoothNumbers 1 := by
  simp [IsSmoothNat, Nat.smoothNumbers_one]

/-- A signed integer `z` is `p_n`-smooth iff `z ≠ 0` and `|z|` is `p_n`-smooth. -/
theorem isSmoothInt_iff {n : ℕ} {z : ℤ} :
    IsSmoothInt n z ↔ z ≠ 0 ∧ IsSmoothNat n z.natAbs := by
  constructor
  · rintro ⟨e, rfl⟩
    rw [Fin.prod_univ_succ]
    simp only [primeBasisElem_zero, primeBasisElem_succ]
    have hprod_pos : (0 : ℤ) < ∏ i : Fin n, (nthPrime i.val : ℤ) ^ e i.succ :=
      Finset.prod_pos fun i _ => pow_pos (Int.natCast_pos.mpr (nthPrime_pos i.val)) _
    have hne : (-1 : ℤ) ^ e 0 * ∏ i : Fin n, (nthPrime i.val : ℤ) ^ e i.succ ≠ 0 :=
      mul_ne_zero (by simp) hprod_pos.ne'
    refine ⟨hne, fun i => e i.succ, ?_⟩
    have hnat :
        ((-1 : ℤ) ^ e 0 * ∏ i : Fin n, (nthPrime i.val : ℤ) ^ e i.succ).natAbs =
          ∏ i : Fin n, nthPrime i.val ^ e i.succ := by
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
      have hcast :
          (∏ i : Fin n, (nthPrime i.val : ℤ) ^ e i.succ) =
            ((∏ i : Fin n, nthPrime i.val ^ e i.succ : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hcast, Int.natAbs_natCast]
    exact hnat
  · rintro ⟨hz0, ⟨e, he⟩⟩
    refine ⟨Fin.cons (if z < 0 then 1 else 0) e, ?_⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, primeBasisElem_zero, primeBasisElem_succ]
    have hcast :
        (∏ i : Fin n, (nthPrime i.val : ℤ) ^ e i) = (z.natAbs : ℤ) := by
      rw [he]; push_cast; rfl
    rw [hcast]
    split_ifs with hneg
    · rw [pow_one, Int.ofNat_natAbs_of_nonpos hneg.le]; ring
    · rw [pow_zero, one_mul, Int.natAbs_of_nonneg (not_lt.mp hneg)]

/-! ### Definition 2.3: Smooth relation pairs (sr-pairs) -/

/-- Definition 2.3 (`def:sr-pair`, `eq:sr-pair-criterion`, `main.tex:146-151`): `(u, v)` is a
`p_n`-smooth relation pair for `N` when `u` and `v` are `p_n`-smooth natural numbers and
`u - v * N` is a `p_n`-smooth signed integer. -/
def IsSmoothRelationPair (n N u v : ℕ) : Prop :=
  IsSmoothNat n u ∧ IsSmoothNat n v ∧ IsSmoothInt n ((u : ℤ) - (v : ℤ) * (N : ℤ))

/-- Constructor for `IsSmoothRelationPair` from its three smoothness conditions. -/
theorem isSmoothRelationPair_of_smooth {n N u v : ℕ}
    (hu : IsSmoothNat n u) (hv : IsSmoothNat n v)
    (hsub : IsSmoothInt n ((u : ℤ) - (v : ℤ) * (N : ℤ))) :
    IsSmoothRelationPair n N u v :=
  ⟨hu, hv, hsub⟩

/-- Explicit exponent characterization of `IsSmoothRelationPair`, matching Eq. (1)
(`eq:sr-pair-criterion`, `main.tex:148-150`). -/
theorem isSmoothRelationPair_iff {n N u v : ℕ} :
    IsSmoothRelationPair n N u v ↔
      IsSmoothNat n v ∧
        ∃ (e : Fin n → ℕ) (e' : Fin (n + 1) → ℕ),
          u = ∏ i : Fin n, nthPrime i.val ^ e i ∧
          (u : ℤ) - (v : ℤ) * (N : ℤ) =
            ∏ i : Fin (n + 1), primeBasisElem i ^ e' i := by
  constructor
  · rintro ⟨⟨e, hu⟩, hv, ⟨e', hsub⟩⟩
    exact ⟨hv, e, e', hu, hsub⟩
  · rintro ⟨hv, e, e', hu, hsub⟩
    exact ⟨⟨e, hu⟩, hv, ⟨e', hsub⟩⟩

/-! ### Equations (2)-(4): Factoring reduction via smooth relation pairs -/

/-- The signed prime basis element `p_i` viewed as a unit in `(ZMod N)ˣ` when `gcd(p_k, N) = 1`
for all `k = 1, ..., n`. -/
noncomputable def primeBasisUnit {n : ℕ} (N : ℕ)
    (hcop : ∀ j : Fin n, Nat.Coprime (nthPrime j.val) N) (i : Fin (n + 1)) : (ZMod N)ˣ :=
  Fin.cases (-1 : (ZMod N)ˣ) (fun j : Fin n => ZMod.unitOfCoprime (nthPrime j.val) (hcop j)) i

@[simp]
theorem coe_primeBasisUnit {n : ℕ} (N : ℕ)
    (hcop : ∀ j : Fin n, Nat.Coprime (nthPrime j.val) N) (i : Fin (n + 1)) :
    ((primeBasisUnit N hcop i : (ZMod N)ˣ) : ZMod N) = (primeBasisElem i : ZMod N) := by
  refine Fin.cases ?_ ?_ i
  · simp [primeBasisUnit]
  · intro j
    simp [primeBasisUnit, ZMod.coe_unitOfCoprime]

/-- Extend a prime-exponent vector `e : Fin n → ℕ` (for `p_1, ..., p_n`) to `Fin (n + 1) → ℕ`
by setting the exponent of `p_0 = -1` to `0`. -/
def extendExp {n : ℕ} (e : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  Fin.cases 0 e i

@[simp]
theorem extendExp_zero {n : ℕ} (e : Fin n → ℕ) : extendExp e 0 = 0 := by
  simp [extendExp]

@[simp]
theorem extendExp_succ {n : ℕ} (e : Fin n → ℕ) (j : Fin n) : extendExp e j.succ = e j := by
  simp [extendExp]

/-- Equation (2) (`main.tex:155-158`): for any smooth relation pair `(u, v)` with exponents
`e : Fin n → ℕ` (extended by `e_0 = 0`) and `e' : Fin (n + 1) → ℕ`, the signed prime product
`∏_{i=0}^n p_i^{e'_i - e_i}` equals `1` in `(ZMod N)ˣ`. -/
theorem sr_pair_quotient_mod_eq_one {n N u v : ℕ}
    (hcop : ∀ j : Fin n, Nat.Coprime (nthPrime j.val) N)
    {e : Fin n → ℕ} {e' : Fin (n + 1) → ℕ}
    (hu : u = ∏ j : Fin n, nthPrime j.val ^ e j)
    (hsub : (u : ℤ) - (v : ℤ) * (N : ℤ) = ∏ i : Fin (n + 1), primeBasisElem i ^ e' i) :
    ∏ i : Fin (n + 1),
        (primeBasisUnit N hcop i) ^ ((e' i : ℤ) - (extendExp e i : ℤ)) = 1 := by
  let U : (ZMod N)ˣ := ∏ i : Fin (n + 1), primeBasisUnit N hcop i ^ (extendExp e i)
  let V : (ZMod N)ˣ := ∏ i : Fin (n + 1), primeBasisUnit N hcop i ^ (e' i)
  have hprod :
      ∏ i : Fin (n + 1),
          (primeBasisUnit N hcop i) ^ ((e' i : ℤ) - (extendExp e i : ℤ)) = V * U⁻¹ := by
    simp only [zpow_sub, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_inv_distrib, V, U]
  rw [hprod, mul_inv_eq_one]
  apply Units.ext
  have hV : (V : ZMod N) = (((u : ℤ) - (v : ℤ) * (N : ℤ) : ℤ) : ZMod N) := by
    have hsub_mod := congrArg (Int.cast : ℤ → ZMod N) hsub
    rw [hsub_mod]
    simp only [V]
    push_cast
    simp [coe_primeBasisUnit]
  have hU : (U : ZMod N) = (u : ZMod N) := by
    have hu_mod := congrArg (Nat.cast : ℕ → ZMod N) hu
    rw [hu_mod]
    simp only [U, Fin.prod_univ_succ, extendExp_zero, extendExp_succ, pow_zero, one_mul]
    push_cast
    simp [coe_primeBasisUnit]
  rw [hV, hU]
  simp

/-- Equations (3)-(4) (`eq:solutions-to-factoring`, `main.tex:159-166`): given `m` smooth relation
pairs and any binary vector `t : Fin m → Bool` solving the mod-2 linear system
`∑_j t_j (e'_{i,j} - e_{i,j}) ≡ 0 (mod 2)` for `i = 0, ..., n`, the element
`X = ∏_{i=0}^n p_i^{(1/2) ∑_j t_j (e'_{i,j} - e_{i,j})} ∈ (ZMod N)ˣ` satisfies `X^2 = 1` in
`ZMod N`. -/
theorem diff_of_squares_of_mod_two_solution {n m N : ℕ}
    (hcop : ∀ j : Fin n, Nat.Coprime (nthPrime j.val) N)
    {u v : Fin m → ℕ} {e : Fin m → Fin n → ℕ} {e' : Fin m → Fin (n + 1) → ℕ}
    (hu : ∀ j : Fin m, u j = ∏ i : Fin n, nthPrime i.val ^ e j i)
    (hsub : ∀ j : Fin m,
      (u j : ℤ) - (v j : ℤ) * (N : ℤ) = ∏ i : Fin (n + 1), primeBasisElem i ^ e' j i)
    (t : Fin m → Bool)
    (ht : ∀ i : Fin (n + 1),
      (2 : ℤ) ∣ ∑ j : Fin m,
        (if t j then (1 : ℤ) else 0) * ((e' j i : ℤ) - (extendExp (e j) i : ℤ))) :
    let X : (ZMod N)ˣ := ∏ i : Fin (n + 1),
      (primeBasisUnit N hcop i) ^
        ((∑ j : Fin m,
          (if t j then (1 : ℤ) else 0) * ((e' j i : ℤ) - (extendExp (e j) i : ℤ))) / 2)
    (X : ZMod N) ^ 2 = 1 := by
  intro X
  have hXsq : X ^ 2 = 1 := by
    have hpow : X ^ 2 = ∏ i : Fin (n + 1),
        (primeBasisUnit N hcop i) ^
          (∑ j : Fin m,
            (if t j then (1 : ℤ) else 0) * ((e' j i : ℤ) - (extendExp (e j) i : ℤ))) := by
      simp only [X, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      rcases ht i with ⟨k, hk⟩
      have hdiv : (2 * k) / 2 = k := Int.mul_ediv_cancel_left k (by norm_num)
      rw [hk, hdiv]
      ring
    rw [hpow]
    calc
      ∏ i : Fin (n + 1),
          (primeBasisUnit N hcop i) ^
            (∑ j : Fin m,
              (if t j then (1 : ℤ) else 0) * ((e' j i : ℤ) - (extendExp (e j) i : ℤ)))
        = ∏ i : Fin (n + 1), ∏ j : Fin m,
            (primeBasisUnit N hcop i) ^
              ((if t j then (1 : ℤ) else 0) * ((e' j i : ℤ) - (extendExp (e j) i : ℤ))) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          have hzsum : ∀ (s : Finset (Fin m)) (g : Fin m → ℤ),
              (primeBasisUnit N hcop i) ^ (∑ j ∈ s, g j) =
                ∏ j ∈ s, (primeBasisUnit N hcop i) ^ (g j) := by
            intro s g
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, ih]
          exact hzsum Finset.univ _
      _ = ∏ j : Fin m, ∏ i : Fin (n + 1),
            (primeBasisUnit N hcop i) ^
              ((if t j then (1 : ℤ) else 0) * ((e' j i : ℤ) - (extendExp (e j) i : ℤ))) :=
          Finset.prod_comm
      _ = ∏ j : Fin m, (1 : (ZMod N)ˣ) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases htj : t j = true
          · simp only [htj, ↓reduceIte, one_mul]
            exact sr_pair_quotient_mod_eq_one hcop (hu j) (hsub j)
          · simp [htj]
      _ = 1 := Finset.prod_const_one
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hXsq

/-- Fermat's difference-of-squares factoring step (`main.tex:168`): if `N > 1`, `N ∣ X^2 - 1`,
and `X ≢ ±1 (mod N)`, then both `gcd(X - 1, N)` and `gcd(X + 1, N)` are nontrivial divisors of
`N`. Moreover, when `N` is odd, they are coprime and their product equals `N`. -/
theorem nontrivial_factors_of_sq_mod_eq_one {N : ℕ} {X : ℤ} (hN : 1 < N)
    (hsq : (N : ℤ) ∣ X ^ 2 - 1) (hne1 : ¬ (N : ℤ) ∣ X - 1) (hne2 : ¬ (N : ℤ) ∣ X + 1) :
    let d₁ := Int.gcd (X - 1) N
    let d₂ := Int.gcd (X + 1) N
    (1 < d₁ ∧ d₁ < N ∧ d₁ ∣ N) ∧ (1 < d₂ ∧ d₂ < N ∧ d₂ ∣ N) ∧
      (Odd N → Nat.Coprime d₁ d₂ ∧ d₁ * d₂ = N) := by
  intro d₁ d₂
  have hd₁_dvd : d₁ ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (X - 1) (N : ℤ))
  have hd₂_dvd : d₂ ∣ N := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (X + 1) (N : ℤ))
  have hprod_dvd : (N : ℤ) ∣ (X - 1) * (X + 1) := by
    have : (X - 1) * (X + 1) = X ^ 2 - 1 := by ring
    rwa [this]
  have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁_dvd (by omega)
  have hd₁_lt : d₁ < N := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd₁_dvd) fun heq => hne1 ?_
    simpa [d₁, heq] using Int.gcd_dvd_left (X - 1) (N : ℤ)
  have hd₂_lt : d₂ < N := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd₂_dvd) fun heq => hne2 ?_
    simpa [d₂, heq] using Int.gcd_dvd_left (X + 1) (N : ℤ)
  have hd₁_gt : 1 < d₁ := by
    by_contra hle
    have hd1_eq : d₁ = 1 := by omega
    have hcop : IsCoprime (N : ℤ) (X - 1) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [d₁, Int.gcd_comm] using hd1_eq
    exact hne2 (hcop.dvd_of_dvd_mul_left hprod_dvd)
  have hd₂_gt : 1 < d₂ := by
    by_contra hle
    have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂_dvd (by omega)
    have hd2_eq : d₂ = 1 := by omega
    have hcop : IsCoprime (N : ℤ) (X + 1) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [d₂, Int.gcd_comm] using hd2_eq
    exact hne1 (hcop.dvd_of_dvd_mul_right hprod_dvd)
  refine ⟨⟨hd₁_gt, hd₁_lt, hd₁_dvd⟩, ⟨hd₂_gt, hd₂_lt, hd₂_dvd⟩, fun hodd => ?_⟩
  have hcop12 : Nat.Coprime d₁ d₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd d₁ d₂
    have hg_d1 : (g : ℤ) ∣ X - 1 :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d₁ d₂)).trans
        (Int.gcd_dvd_left (X - 1) (N : ℤ))
    have hg_d2 : (g : ℤ) ∣ X + 1 :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d₁ d₂)).trans
        (Int.gcd_dvd_left (X + 1) (N : ℤ))
    have hg_two : (g : ℤ) ∣ 2 := by
      have : (2 : ℤ) = (X + 1) - (X - 1) := by ring
      rw [this]
      exact dvd_sub hg_d2 hg_d1
    have hg_two_nat : g ∣ 2 := Int.natCast_dvd_natCast.mp hg_two
    have hg_N : g ∣ N := (Nat.gcd_dvd_left d₁ d₂).trans hd₁_dvd
    have hg_le : g ≤ 2 := Nat.le_of_dvd (by omega) hg_two_nat
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_N (by omega)
    have hg_ne2 : g ≠ 2 := by
      intro h2
      rw [h2] at hg_N
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hg_N)
    omega
  refine ⟨hcop12, Nat.dvd_antisymm (hcop12.mul_dvd_of_dvd_of_dvd hd₁_dvd hd₂_dvd) ?_⟩
  -- Write `N = d₁ * m` and `X - 1 = d₁ * y`; then `gcd(m, y) = 1`, so `m ∣ X + 1`, hence `m ∣ d₂`.
  obtain ⟨m, hm⟩ := hd₁_dvd
  obtain ⟨y, hy⟩ := Int.gcd_dvd_left (X - 1) (N : ℤ)
  have hcop_my : IsCoprime (m : ℤ) y := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    set g := Int.gcd (m : ℤ) y
    have hg_m : (g : ℤ) ∣ (m : ℤ) := Int.gcd_dvd_left (m : ℤ) y
    have hg_y : (g : ℤ) ∣ y := Int.gcd_dvd_right (m : ℤ) y
    have hdg_N : ((d₁ * g : ℕ) : ℤ) ∣ (N : ℤ) := by
      rw [hm]; push_cast; exact mul_dvd_mul_left (d₁ : ℤ) hg_m
    have hdg_X : ((d₁ * g : ℕ) : ℤ) ∣ X - 1 := by
      rw [hy]; push_cast; exact mul_dvd_mul_left (d₁ : ℤ) hg_y
    have hdg_d1 : d₁ * g ∣ d₁ := Int.dvd_gcd hdg_X hdg_N
    have hdg_le : d₁ * g ≤ d₁ := Nat.le_of_dvd hd₁_pos hdg_d1
    have hg_pos : 0 < g := by
      have hm_pos : 0 < m := by nlinarith
      exact Nat.pos_of_dvd_of_pos (Int.natCast_dvd_natCast.mp hg_m) hm_pos
    nlinarith
  have hm_dvd_prod : (m : ℤ) ∣ y * (X + 1) := by
    have hNeq : (N : ℤ) = (d₁ : ℤ) * (m : ℤ) := by exact_mod_cast hm
    have hXeq : (X - 1) * (X + 1) = (d₁ : ℤ) * (y * (X + 1)) := by
      rw [hy]; ring
    rw [hNeq, hXeq] at hprod_dvd
    exact (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hd₁_pos.ne')).mp hprod_dvd
  have hm_dvd_Xplus : (m : ℤ) ∣ X + 1 := hcop_my.dvd_of_dvd_mul_left hm_dvd_prod
  have hm_dvd_N : (m : ℤ) ∣ (N : ℤ) := by
    rw [hm]; push_cast; exact dvd_mul_left (m : ℤ) (d₁ : ℤ)
  have hm_dvd_d2 : m ∣ d₂ := Int.dvd_gcd hm_dvd_Xplus hm_dvd_N
  rw [hm]
  exact Nat.mul_dvd_mul_left d₁ hm_dvd_d2

/-- When `N = p * q` is an odd semiprime (`p < q` prime), a nontrivial square root `X` of `1`
modulo `N` recovers `(p, q)` as `(min d₁ d₂, max d₁ d₂)`. -/
theorem semiprime_solution_of_sq_mod_eq_one {N p q : ℕ} {X : ℤ}
    (hsol : IsFactorisationSolution N p q) (hodd : Odd N)
    (hsq : (N : ℤ) ∣ X ^ 2 - 1) (hne1 : ¬ (N : ℤ) ∣ X - 1) (hne2 : ¬ (N : ℤ) ∣ X + 1) :
    let d₁ := Int.gcd (X - 1) N
    let d₂ := Int.gcd (X + 1) N
    IsFactorisationSolution N (min d₁ d₂) (max d₁ d₂) := by
  intro d₁ d₂
  have hNgt : 1 < N := by
    have := (isFactorisationSolution_composite_gt_two hsol).1
    omega
  obtain ⟨⟨hd1_gt, hd1_lt, hd1_dvd⟩, ⟨hd2_gt, hd2_lt, _⟩, hmul⟩ :=
    nontrivial_factors_of_sq_mod_eq_one hNgt hsq hne1 hne2
  obtain ⟨-, hprod⟩ := hmul hodd
  rcases hsol with ⟨hp, hq, hpq, hNpq⟩
  have hcases : (d₁ = p ∧ d₂ = q) ∨ (d₁ = q ∧ d₂ = p) := by
    have hd1_dvd' : d₁ ∣ p * q := hNpq ▸ hd1_dvd
    have hprod' : d₁ * d₂ = p * q := hNpq ▸ hprod
    have hd1_lt' : d₁ < p * q := hNpq ▸ hd1_lt
    by_cases hpd : p ∣ d₁
    · obtain ⟨k, hd1_eq⟩ := hpd
      have hk_dvd : k ∣ q := by
        rw [hd1_eq] at hd1_dvd'
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd1_dvd'
      rcases (Nat.dvd_prime hq).mp hk_dvd with rfl | rfl
      · rw [mul_one] at hd1_eq
        rw [hd1_eq] at hprod'
        exact Or.inl ⟨hd1_eq, Nat.eq_of_mul_eq_mul_left hp.pos hprod'⟩
      · omega
    · have hcop_pd : Nat.Coprime p d₁ := (hp.coprime_iff_not_dvd).mpr hpd
      have hd1_q : d₁ ∣ q := hcop_pd.symm.dvd_of_dvd_mul_left hd1_dvd'
      rcases (Nat.dvd_prime hq).mp hd1_q with hd1_1 | hd1_eq_q
      · omega
      · rw [hd1_eq_q] at hprod'
        have hd2_p : d₂ = p := Nat.eq_of_mul_eq_mul_left hq.pos (by linarith)
        exact Or.inr ⟨hd1_eq_q, hd2_p⟩
  rcases hcases with ⟨hd1_p, hd2_q⟩ | ⟨hd1_q, hd2_p⟩
  · rw [hd1_p, hd2_q, min_eq_left hpq.le, max_eq_right hpq.le]
    exact ⟨hp, hq, hpq, hNpq⟩
  · rw [hd1_q, hd2_p, min_eq_right hpq.le, max_eq_left hpq.le]
    exact ⟨hp, hq, hpq, hNpq⟩

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hlt : x.val < 2 := ZMod.val_lt x
  have hcast : ((x.val : ℕ) : ZMod 2) = x := ZMod.natCast_zmod_val x
  interval_cases h : x.val
  · left; simpa using hcast.symm
  · right; simpa using hcast.symm

/-- Unconditional existence of a nonzero mod-2 solution (`eq:solutions-to-factoring`) whenever
`n + 2` smooth relation pairs are available over the `(n + 1)`-element signed prime basis `P_n`. -/
theorem exists_nontrivial_mod_two_solution_of_add_two (n : ℕ)
    (M : Fin (n + 1) → Fin (n + 2) → ℤ) :
    ∃ t : Fin (n + 2) → Bool, (∃ j, t j = true) ∧
      ∀ i : Fin (n + 1), (2 : ℤ) ∣ ∑ j : Fin (n + 2), (if t j then (1 : ℤ) else 0) * M i j := by
  let f : (Fin (n + 2) → ZMod 2) → (Fin (n + 1) → ZMod 2) :=
    fun v i => ∑ j : Fin (n + 2), v j * (M i j : ZMod 2)
  have hcard : Fintype.card (Fin (n + 1) → ZMod 2) < Fintype.card (Fin (n + 2) → ZMod 2) := by
    simp [pow_succ]
  have hnotinj : ¬ Function.Injective f := fun hinj =>
    (Fintype.card_le_of_injective f hinj).not_gt hcard
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨v₁, v₂, hfeq, hvne⟩ := hnotinj
  let w : Fin (n + 2) → ZMod 2 := fun j => v₁ j - v₂ j
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hvne
  have hfw : ∀ i : Fin (n + 1), ∑ j : Fin (n + 2), w j * (M i j : ZMod 2) = 0 := by
    intro i
    have hi : f v₁ i = f v₂ i := congrFun hfeq i
    calc
      ∑ j : Fin (n + 2), w j * (M i j : ZMod 2)
        = ∑ j : Fin (n + 2), (v₁ j * (M i j : ZMod 2) - v₂ j * (M i j : ZMod 2)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [w, sub_mul]
      _ = f v₁ i - f v₂ i := by rw [Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hi
  refine ⟨fun j => decide (w j = 1), ?_, ?_⟩
  · by_contra hno
    push Not at hno
    apply hw0
    ext j
    have h0 : w j ≠ 1 := by simpa using hno j
    rcases zmod2_eq_zero_or_one (w j) with h | h
    · exact h
    · exact absurd h h0
  · intro i
    change ((2 : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast :
        ((∑ j : Fin (n + 2),
          (if decide (w j = 1) then (1 : ℤ) else 0) * M i j : ℤ) : ZMod 2) =
          ∑ j : Fin (n + 2), w j * (M i j : ZMod 2) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rcases zmod2_eq_zero_or_one (w j) with h | h <;> simp [h]
    rw [hcast, hfw i]

/-- Existence of a nonzero mod-2 solution from just `n + 1` smooth relation pairs (matching
`main.tex:155-162`) whenever some element `p_k ∈ P_n` is a quadratic non-residue modulo a prime
divisor `q` of `N`: the Legendre character imposes a nontrivial parity constraint on every
smooth relation pair, restricting all exponent vectors modulo `2` to a hyperplane of size `2^n`. -/
theorem exists_nontrivial_mod_two_solution_of_not_isSquare {n N q : ℕ}
    (hq : Nat.Prime q) (hqN : q ∣ N)
    (hcop : ∀ j : Fin n, Nat.Coprime (nthPrime j.val) N)
    {u v : Fin (n + 1) → ℕ} {e : Fin (n + 1) → Fin n → ℕ}
    {e' : Fin (n + 1) → Fin (n + 1) → ℕ}
    (hu : ∀ j : Fin (n + 1), u j = ∏ i : Fin n, nthPrime i.val ^ e j i)
    (hsub : ∀ j : Fin (n + 1),
      (u j : ℤ) - (v j : ℤ) * (N : ℤ) = ∏ i : Fin (n + 1), primeBasisElem i ^ e' j i)
    {k : Fin (n + 1)} (hnsq : ¬ IsSquare (primeBasisElem k : ZMod q)) :
    ∃ t : Fin (n + 1) → Bool, (∃ j, t j = true) ∧
      ∀ i : Fin (n + 1),
        (2 : ℤ) ∣ ∑ j : Fin (n + 1),
          (if t j then (1 : ℤ) else 0) * ((e' j i : ℤ) - (extendExp (e j) i : ℤ)) := by
  have : Fact q.Prime := ⟨hq⟩
  let χ : Fin (n + 1) → ZMod 2 :=
    fun i => if IsSquare (primeBasisElem i : ZMod q) then 0 else 1
  have hχk : χ k = 1 := by simp [χ, hnsq]
  have hp_ne0 : ∀ i : Fin (n + 1), (primeBasisElem i : ZMod q) ≠ 0 := by
    intro i
    refine Fin.cases ?_ ?_ i
    · intro h0
      simp at h0
    · intro j h0
      have hq_dvd : q ∣ nthPrime j.val := by
        simpa [ZMod.natCast_eq_zero_iff] using h0
      have hcop_q : Nat.Coprime (nthPrime j.val) q := (hcop j).coprime_dvd_right hqN
      have hq1 : q ∣ 1 := by
        rw [← hcop_q.gcd_eq_one]
        exact Nat.dvd_gcd hq_dvd dvd_rfl
      exact hq.not_dvd_one hq1
  have hleg_eq : ∀ i : Fin (n + 1),
      legendreSym q (primeBasisElem i) = (-1 : ℤ) ^ (χ i).val := by
    intro i
    have hne : (primeBasisElem i : ZMod q) ≠ 0 := hp_ne0 i
    by_cases hsq : IsSquare (primeBasisElem i : ZMod q)
    · simp only [χ, hsq, ↓reduceIte, ZMod.val_zero, pow_zero]
      exact (legendreSym.eq_one_iff q hne).mpr hsq
    · simp only [χ, hsq, ↓reduceIte, ZMod.val_one, pow_one]
      exact (legendreSym.eq_neg_one_iff q).mpr hsq
  have hparity : ∀ j : Fin (n + 1),
      ∑ i : Fin (n + 1),
        χ i * (((e' j i : ℤ) - (extendExp (e j) i : ℤ) : ℤ) : ZMod 2) = 0 := by
    intro j
    have hmod_q :
        ∏ i : Fin (n + 1), (primeBasisElem i : ZMod q) ^ e' j i =
          ∏ i : Fin (n + 1), (primeBasisElem i : ZMod q) ^ (extendExp (e j) i) := by
      have h1 : (((u j : ℤ) - (v j : ℤ) * (N : ℤ) : ℤ) : ZMod q) = (u j : ZMod q) := by
        have hNq : (N : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hqN
        simp [hNq]
      have hL :
          ∏ i : Fin (n + 1), (primeBasisElem i : ZMod q) ^ e' j i =
            (((u j : ℤ) - (v j : ℤ) * (N : ℤ) : ℤ) : ZMod q) := by
        have hsub_q := congrArg (Int.cast : ℤ → ZMod q) (hsub j)
        rw [hsub_q]; push_cast; rfl
      have hR :
          ∏ i : Fin (n + 1), (primeBasisElem i : ZMod q) ^ (extendExp (e j) i) =
            (u j : ZMod q) := by
        have hu_q := congrArg (Nat.cast : ℕ → ZMod q) (hu j)
        rw [hu_q, Fin.prod_univ_succ]
        simp only [extendExp_zero, extendExp_succ, pow_zero, one_mul, primeBasisElem_succ]
        push_cast; rfl
      rw [hL, hR, h1]
    have hleg_eq_prod :
        ∏ i : Fin (n + 1), legendreSym q (primeBasisElem i) ^ e' j i =
          ∏ i : Fin (n + 1), legendreSym q (primeBasisElem i) ^ (extendExp (e j) i) := by
      have hmap : ∀ a : Fin (n + 1) → ℕ,
          ∏ i : Fin (n + 1), legendreSym q (primeBasisElem i) ^ a i =
            quadraticChar (ZMod q) (∏ i : Fin (n + 1), (primeBasisElem i : ZMod q) ^ a i) := by
        intro a
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow]
        rfl
      rw [hmap, hmap, hmod_q]
    have hneg1 :
        (-1 : ℤ) ^ (∑ i : Fin (n + 1), (χ i).val * e' j i) =
          (-1 : ℤ) ^ (∑ i : Fin (n + 1), (χ i).val * extendExp (e j) i) := by
      have hside : ∀ a : Fin (n + 1) → ℕ,
          ∏ i : Fin (n + 1), legendreSym q (primeBasisElem i) ^ a i =
            (-1 : ℤ) ^ (∑ i : Fin (n + 1), (χ i).val * a i) := by
        intro a
        rw [Finset.prod_congr rfl fun i _ => by rw [hleg_eq i, ← pow_mul],
          Finset.prod_pow_eq_pow_sum]
      rw [← hside, ← hside]
      exact hleg_eq_prod
    have hmod2 :
        (∑ i : Fin (n + 1), (χ i).val * e' j i) % 2 =
          (∑ i : Fin (n + 1), (χ i).val * extendExp (e j) i) % 2 := by
      have hpow_mod : ∀ a : ℕ, (-1 : ℤ) ^ a = (-1 : ℤ) ^ (a % 2) := fun a => by
        conv_lhs => rw [← Nat.div_add_mod a 2]
        rw [pow_add, pow_mul]
        norm_num
      have hneg1' :
          (-1 : ℤ) ^ ((∑ i : Fin (n + 1), (χ i).val * e' j i) % 2) =
            (-1 : ℤ) ^ ((∑ i : Fin (n + 1), (χ i).val * extendExp (e j) i) % 2) := by
        rw [← hpow_mod, ← hpow_mod]
        exact hneg1
      have h1 : (∑ i : Fin (n + 1), (χ i).val * e' j i) % 2 = 0 ∨
          (∑ i : Fin (n + 1), (χ i).val * e' j i) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have h2 : (∑ i : Fin (n + 1), (χ i).val * extendExp (e j) i) % 2 = 0 ∨
          (∑ i : Fin (n + 1), (χ i).val * extendExp (e j) i) % 2 = 1 :=
        Nat.mod_two_eq_zero_or_one _
      rcases h1 with ha | ha <;> rcases h2 with hb | hb <;> rw [ha, hb] at hneg1' ⊢ <;>
        norm_num at hneg1'
    have hzeq :
        ((∑ i : Fin (n + 1), (χ i).val * e' j i : ℕ) : ZMod 2) =
          ((∑ i : Fin (n + 1), (χ i).val * extendExp (e j) i : ℕ) : ZMod 2) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact hmod2
    have hL :
        ((∑ i : Fin (n + 1), (χ i).val * e' j i : ℕ) : ZMod 2) =
          ∑ i : Fin (n + 1), χ i * (e' j i : ZMod 2) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hR :
        ((∑ i : Fin (n + 1), (χ i).val * extendExp (e j) i : ℕ) : ZMod 2) =
          ∑ i : Fin (n + 1), χ i * (extendExp (e j) i : ZMod 2) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hL, hR] at hzeq
    have hsub0 :
        ∑ i : Fin (n + 1), χ i * (((e' j i : ℤ) - (extendExp (e j) i : ℤ) : ℤ) : ZMod 2) =
          (∑ i : Fin (n + 1), χ i * (e' j i : ZMod 2)) -
            (∑ i : Fin (n + 1), χ i * (extendExp (e j) i : ZMod 2)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [hsub0, hzeq, sub_self]
  let M : Fin (n + 1) → Fin (n + 1) → ℤ :=
    fun i j => (e' j i : ℤ) - (extendExp (e j) i : ℤ)
  let H := { y : Fin (n + 1) → ZMod 2 // ∑ i : Fin (n + 1), χ i * y i = 0 }
  let f : (Fin (n + 1) → ZMod 2) → H :=
    fun v => ⟨fun i => ∑ j : Fin (n + 1), v j * (M i j : ZMod 2), by
      calc
        ∑ i : Fin (n + 1), χ i * ∑ j : Fin (n + 1), v j * (M i j : ZMod 2)
          = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), v j * (χ i * (M i j : ZMod 2)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ j : Fin (n + 1), v j * ∑ i : Fin (n + 1), χ i * (M i j : ZMod 2) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        _ = ∑ j : Fin (n + 1), v j * 0 := by
            refine Finset.sum_congr rfl fun j _ => by rw [hparity j]
        _ = 0 := by simp⟩
  let proj : H → ({ i : Fin (n + 1) // i ≠ k } → ZMod 2) := fun y i => y.1 i.1
  have hproj_inj : Function.Injective proj := by
    intro y₁ y₂ hEq
    apply Subtype.ext
    funext i
    by_cases hik : i = k
    · rw [hik]
      have hsum1 := y₁.2
      have hsum2 := y₂.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hχk, one_mul] at hsum1 hsum2
      have herase :
          ∑ j ∈ Finset.univ.erase k, χ j * y₁.1 j = ∑ j ∈ Finset.univ.erase k, χ j * y₂.1 j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
        have := congrFun hEq ⟨j, hjk⟩
        simp only [proj] at this
        rw [this]
      rw [herase] at hsum1
      exact add_right_cancel (hsum1.trans hsum2.symm)
    · exact congrFun hEq ⟨i, hik⟩
  have hcardH : Fintype.card H ≤ 2 ^ n := by
    calc
      Fintype.card H ≤ Fintype.card ({ i : Fin (n + 1) // i ≠ k } → ZMod 2) :=
        Fintype.card_le_of_injective proj hproj_inj
      _ = 2 ^ Fintype.card { i : Fin (n + 1) // i ≠ k } := by simp
      _ = 2 ^ n := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
        simp
  have hcard_lt : Fintype.card H < Fintype.card (Fin (n + 1) → ZMod 2) := by
    have hdom : Fintype.card (Fin (n + 1) → ZMod 2) = 2 ^ (n + 1) := by simp
    rw [hdom]
    have hpow : 2 ^ n < 2 ^ (n + 1) := by
      rw [pow_succ]
      have : 0 < 2 ^ n := by positivity
      omega
    exact lt_of_le_of_lt hcardH hpow
  have hnotinj : ¬ Function.Injective f := fun hinj =>
    (Fintype.card_le_of_injective f hinj).not_gt hcard_lt
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨v₁, v₂, hfeq, hvne⟩ := hnotinj
  let w : Fin (n + 1) → ZMod 2 := fun j => v₁ j - v₂ j
  have hw0 : w ≠ 0 := sub_ne_zero.mpr hvne
  have hfw : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), w j * (M i j : ZMod 2) = 0 := by
    intro i
    have hi : (f v₁).1 i = (f v₂).1 i := congrFun (congrArg Subtype.val hfeq) i
    calc
      ∑ j : Fin (n + 1), w j * (M i j : ZMod 2)
        = ∑ j : Fin (n + 1), (v₁ j * (M i j : ZMod 2) - v₂ j * (M i j : ZMod 2)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [w, sub_mul]
      _ = (f v₁).1 i - (f v₂).1 i := by rw [Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hi
  refine ⟨fun j => decide (w j = 1), ?_, ?_⟩
  · by_contra hno
    push Not at hno
    apply hw0
    ext j
    have h0 : w j ≠ 1 := by simpa using hno j
    rcases zmod2_eq_zero_or_one (w j) with h | h
    · exact h
    · exact absurd h h0
  · intro i
    change ((2 : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcast :
        ((∑ j : Fin (n + 1),
          (if decide (w j = 1) then (1 : ℤ) else 0) * M i j : ℤ) : ZMod 2) =
          ∑ j : Fin (n + 1), w j * (M i j : ZMod 2) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rcases zmod2_eq_zero_or_one (w j) with h | h <;> simp [h]
    rw [hcast, hfw i]

/-! ### Non-degenerate witness: factoring `N = 35 = 5 * 7` via `3`-smooth relation pairs -/

/-- Non-degenerate witness for Section 2.1: on `N = 35 = 5 * 7` with prime basis
`P_2 = {-1, 2, 3}`, `(32, 1)` and `(27, 1)` are `p_2`-smooth relation pairs (`32 - 35 = -3`,
`27 - 35 = -8`) whose mod-2 combination yields `X = 6` (`6^2 ≡ 1 (mod 35)`), recovering the
prime factors `gcd(6 - 1, 35) = 5` and `gcd(6 + 1, 35) = 7`. -/
theorem sieving_nonvacuity_witness_35 :
    IsSmoothRelationPair 2 35 32 1 ∧
      IsSmoothRelationPair 2 35 27 1 ∧
      IsFactorisationSolution 35 (min (Int.gcd (6 - 1) 35) (Int.gcd (6 + 1) 35))
        (max (Int.gcd (6 - 1) 35) (Int.gcd (6 + 1) 35)) := by
  have hp0 : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two
  have hp1 : nthPrime 1 = 3 := Nat.nth_prime_one_eq_three
  have he1 : primeBasisElem (n := 2) 1 = 2 := by
    simpa [hp0] using primeBasisElem_succ (n := 2) (0 : Fin 2)
  have he2 : primeBasisElem (n := 2) 2 = 3 := by
    simpa [hp1] using primeBasisElem_succ (n := 2) (1 : Fin 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [isSmoothRelationPair_iff]
    refine ⟨isSmoothNat_one 2, ![5, 0], ![1, 0, 1], ?_, ?_⟩
    · simp [Fin.prod_univ_two, hp0]
    · simp [Fin.prod_univ_three, he2]
  · rw [isSmoothRelationPair_iff]
    refine ⟨isSmoothNat_one 2, ![0, 3], ![1, 3, 0], ?_, ?_⟩
    · simp [Fin.prod_univ_two, hp1]
    · simp [Fin.prod_univ_three, he1]
  · refine semiprime_solution_of_sq_mod_eq_one (N := 35) (p := 5) (q := 7) (X := 6)
      ⟨by decide, by decide, by omega, by norm_num⟩ ⟨17, rfl⟩ ?_ ?_ ?_
    · norm_num
    · omega
    · omega

end Papers.arxiv_2503_08403
