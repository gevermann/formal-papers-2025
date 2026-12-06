module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Sarkar, Kalyan Hansda, Makhan Maji,
   "Linear Codes Derived from the Structure of Unit Graphs Over $\mathbb{Z}_n$",
   arXiv:2503.03421 (v1), https://arxiv.org/abs/2503.03421. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.UnitGraph
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Preliminaries for Unit Graphs Over $\mathbb{Z}_n$

This module formalizes the ring-theoretic and number-theoretic preliminaries from Section 1 of
Sarkar, Hansda, and Maji, *"Linear Codes Derived from the Structure of Unit Graphs Over
$\mathbb{Z}_n$"* (`arXiv:2503.03421v1`):

1. **Units in prime-power residue rings**: characterization of units in `ZMod (p ^ n)` for `n ≥ 1`
   and closure under adding a unit and a non-unit.
2. **Chinese Remainder Theorem for ideals**: the diagonal evaluation homomorphism into a product of
   quotient rings, its kernel as the infimum of ideals, and the quotient ring isomorphism under
   pairwise comaximality.
3. **Prime-power decompositions of `ZMod n` and `unitGraph (ZMod n)`**: ring isomorphisms and
   induced unit-graph isomorphisms for products of distinct prime powers and for the split between
   odd prime powers and a power of `2`, together with constructive prime-power factorization
   existence theorems for arbitrary positive odd and even integers.

## Main results

* `Papers.arxiv_2503_03421.isUnit_zmod_prime_pow_iff`
* `Papers.arxiv_2503_03421.unit_add_nonUnit_isUnit`
* `Papers.arxiv_2503_03421.nonUnit_add_unit_isUnit`
* `Papers.arxiv_2503_03421.crtPiHom`
* `Papers.arxiv_2503_03421.crtPiHom_apply`
* `Papers.arxiv_2503_03421.ker_crtPiHom`
* `Papers.arxiv_2503_03421.crtQuotientEquiv`
* `Papers.arxiv_2503_03421.crtQuotientEquiv_mk`
* `Papers.arxiv_2503_03421.crtQuotientEquiv_mk_apply`
* `Papers.arxiv_2503_03421.zmodEquivPiPrimePow`
* `Papers.arxiv_2503_03421.zmodEquivPiPrimePow_apply`
* `Papers.arxiv_2503_03421.unitGraphZModEquivPiPrimePow`
* `Papers.arxiv_2503_03421.unitGraphZModEquivPiPrimePow_apply`
* `Papers.arxiv_2503_03421.exists_odd_prime_pow_factorization`
* `Papers.arxiv_2503_03421.exists_odd_even_prime_pow_factorization`
* `Papers.arxiv_2503_03421.zmodEquivPiOddProdTwoPow`
* `Papers.arxiv_2503_03421.zmodEquivPiOddProdTwoPow_fst`
* `Papers.arxiv_2503_03421.zmodEquivPiOddProdTwoPow_snd`
* `Papers.arxiv_2503_03421.unitGraphZModEquivPiOddProdTwoPow`
* `Papers.arxiv_2503_03421.unitGraphZModEquivPiOddProdTwoPow_apply`

## Source correspondence

`Apurba_1.tex` (Section 1):
* Lemma 1.1: `isUnit_zmod_prime_pow_iff`, `unit_add_nonUnit_isUnit`,
  `nonUnit_add_unit_isUnit`.
* Theorem 1.2 (i)--(ii): `crtPiHom`, `crtPiHom_apply`, `ker_crtPiHom`,
  `crtQuotientEquiv`, `crtQuotientEquiv_mk`, `crtQuotientEquiv_mk_apply`.
* Prime-power direct-sum decomposition of $\mathbb{Z}_n$: `zmodEquivPiPrimePow`,
  `zmodEquivPiPrimePow_apply`, `unitGraphZModEquivPiPrimePow`,
  `unitGraphZModEquivPiPrimePow_apply`, `exists_odd_prime_pow_factorization`,
  `exists_odd_even_prime_pow_factorization`, `zmodEquivPiOddProdTwoPow`,
  `zmodEquivPiOddProdTwoPow_fst`, `zmodEquivPiOddProdTwoPow_snd`,
  `unitGraphZModEquivPiOddProdTwoPow`, `unitGraphZModEquivPiOddProdTwoPow_apply`.
-/

public section

namespace Papers.arxiv_2503_03421

open SimpleGraph

/-! ### Units in Prime-Power Residue Rings -/

section PrimePowerUnits

/-- For a prime `p` and exponent `n ≥ 1`, an element `a : ZMod (p ^ n)` is a unit if and only if
`p` does not divide its canonical natural-number representative `a.val`. -/
theorem isUnit_zmod_prime_pow_iff {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (a : ZMod (p ^ n)) : IsUnit a ↔ ¬ p ∣ a.val := by
  have hne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hiff : IsUnit (a.val : ZMod (p ^ n)) ↔ ¬ p ∣ a.val :=
    ZMod.isUnit_natCast_iff_not_dvd_pow hp hn
  rwa [ZMod.natCast_zmod_val] at hiff

/-- In `ZMod (p ^ n)` for a prime `p`, the sum of a unit and a non-unit is always a unit. -/
theorem unit_add_nonUnit_isUnit {p n : ℕ} (hp : p.Prime) {a b : ZMod (p ^ n)}
    (ha : IsUnit a) (hb : ¬ IsUnit b) : IsUnit (a + b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (ZMod (p ^ 0)) := by
      rw [pow_zero]
      infer_instance
    rw [Subsingleton.elim b 1] at hb
    exact absurd isUnit_one hb
  · have hne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    have ha_ndvd : ¬ p ∣ a.val := (isUnit_zmod_prime_pow_iff hp hn a).mp ha
    have hb_dvd : p ∣ b.val := by
      by_contra hnot
      exact hb ((isUnit_zmod_prime_pow_iff hp hn b).mpr hnot)
    refine (isUnit_zmod_prime_pow_iff hp hn (a + b)).mpr ?_
    intro hab_dvd
    rw [ZMod.val_add] at hab_dvd
    have hpn_dvd : p ∣ p ^ n := dvd_pow_self p hn.ne'
    have hmod_dvd : p ∣ (a.val + b.val) % p ^ n + p ^ n * ((a.val + b.val) / p ^ n) :=
      dvd_add hab_dvd (dvd_mul_of_dvd_left hpn_dvd _)
    rw [Nat.mod_add_div] at hmod_dvd
    exact ha_ndvd ((Nat.dvd_add_left hb_dvd).mp hmod_dvd)

/-- In `ZMod (p ^ n)` for a prime `p`, the sum of a non-unit and a unit is always a unit. -/
theorem nonUnit_add_unit_isUnit {p n : ℕ} (hp : p.Prime) {a b : ZMod (p ^ n)}
    (ha : ¬ IsUnit a) (hb : IsUnit b) : IsUnit (a + b) := by
  rw [add_comm]
  exact unit_add_nonUnit_isUnit hp hb ha

end PrimePowerUnits

/-! ### Chinese Remainder Theorem for Ideals -/

section ChineseRemainderIdeals

/-- The diagonal ring homomorphism from a commutative ring `R` to the product of quotient rings
`∀ i, R ⧸ A i` induced by a family of ideals `A : ι → Ideal R`. -/
@[expose, nolint defsWithUnderscore]
def crtPiHom {R : Type*} [CommRing R] {ι : Type*} (A : ι → Ideal R) :
    R →+* ∀ i, R ⧸ A i :=
  RingHom.pi fun i ↦ Ideal.Quotient.mk (A i)

/-- Coordinate evaluation of `crtPiHom`. -/
@[simp]
theorem crtPiHom_apply {R : Type*} [CommRing R] {ι : Type*} (A : ι → Ideal R)
    (r : R) (i : ι) : crtPiHom A r i = Ideal.Quotient.mk (A i) r :=
  rfl

/-- The kernel of `crtPiHom A` is the intersection `⨅ i, A i` of the ideals `A i`. -/
theorem ker_crtPiHom {R : Type*} [CommRing R] {ι : Type*} (A : ι → Ideal R) :
    RingHom.ker (crtPiHom A) = ⨅ i, A i := by
  ext r
  rw [RingHom.mem_ker, funext_iff, Ideal.mem_iInf]
  simp only [crtPiHom_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]

/-- For a finite family of pairwise comaximal ideals `A : ι → Ideal R` (satisfying
`A i ⊔ A j = ⊤` for `i ≠ j`), the canonical ring isomorphism `(R ⧸ ⨅ i, A i) ≃+* ∀ i, R ⧸ A i`.
-/
@[expose, nolint defsWithUnderscore]
noncomputable def crtQuotientEquiv {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    (A : ι → Ideal R) (hcop : Pairwise fun i j ↦ A i ⊔ A j = ⊤) :
    (R ⧸ ⨅ i, A i) ≃+* ∀ i, R ⧸ A i :=
  Ideal.quotientInfRingEquivPiQuotient A fun _ _ hij ↦
    Ideal.isCoprime_iff_sup_eq.mpr (hcop hij)

/-- Action of `crtQuotientEquiv` on cosets `Ideal.Quotient.mk (⨅ i, A i) r`. -/
@[simp]
theorem crtQuotientEquiv_mk {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    (A : ι → Ideal R) (hcop : Pairwise fun i j ↦ A i ⊔ A j = ⊤) (r : R) :
    crtQuotientEquiv A hcop (Ideal.Quotient.mk (⨅ i, A i) r) = crtPiHom A r :=
  rfl

/-- Coordinatewise action of `crtQuotientEquiv` on cosets. -/
theorem crtQuotientEquiv_mk_apply {R : Type*} [CommRing R] {ι : Type*} [Finite ι]
    (A : ι → Ideal R) (hcop : Pairwise fun i j ↦ A i ⊔ A j = ⊤) (r : R) (i : ι) :
    crtQuotientEquiv A hcop (Ideal.Quotient.mk (⨅ i, A i) r) i = Ideal.Quotient.mk (A i) r :=
  rfl

end ChineseRemainderIdeals

/-! ### Prime-Power Decomposition of $\mathbb{Z}_n$ and Its Unit Graph -/

section PrimePowerDecomposition

/-- Ring isomorphism between `ZMod (∏ i, p i ^ n i)` and `∀ i, ZMod (p i ^ n i)` when
`p : Fin r → ℕ` is a family of pairwise distinct primes. -/
@[nolint defsWithUnderscore]
noncomputable def zmodEquivPiPrimePow {r : ℕ} {p n : Fin r → ℕ} (hp : ∀ i, (p i).Prime)
    (hpair : Pairwise fun i j ↦ p i ≠ p j) :
    ZMod (∏ i, p i ^ n i) ≃+* ∀ i, ZMod (p i ^ n i) :=
  ZMod.prodEquivPi (fun i ↦ p i ^ n i) fun i j hij ↦
    Nat.Coprime.pow (n i) (n j) ((Nat.coprime_primes (hp i) (hp j)).mpr (hpair hij))

/-- Coordinate projection of `zmodEquivPiPrimePow` matches the canonical residue reduction map. -/
@[simp]
theorem zmodEquivPiPrimePow_apply {r : ℕ} {p n : Fin r → ℕ} (hp : ∀ i, (p i).Prime)
    (hpair : Pairwise fun i j ↦ p i ≠ p j) (a : ZMod (∏ i, p i ^ n i)) (i : Fin r) :
    zmodEquivPiPrimePow hp hpair a i =
      ZMod.castHom (Finset.dvd_prod_of_mem (fun j ↦ p j ^ n j) (Finset.mem_univ i))
        (ZMod (p i ^ n i)) a :=
  ZMod.prodEquivPi_apply (fun j ↦ p j ^ n j) _ a i

/-- Graph isomorphism between `unitGraph (ZMod (∏ i, p i ^ n i))` and
`unitGraph (∀ i, ZMod (p i ^ n i))` for pairwise distinct primes `p i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitGraphZModEquivPiPrimePow {r : ℕ} {p n : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j) :
    unitGraph (ZMod (∏ i, p i ^ n i)) ≃g unitGraph (∀ i, ZMod (p i ^ n i)) :=
  unitGraphIsoOfRingEquiv (zmodEquivPiPrimePow hp hpair)

/-- Underlying vertex map of `unitGraphZModEquivPiPrimePow`. -/
@[simp]
theorem unitGraphZModEquivPiPrimePow_apply {r : ℕ} {p n : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (a : ZMod (∏ i, p i ^ n i)) :
    unitGraphZModEquivPiPrimePow hp hpair a = zmodEquivPiPrimePow hp hpair a :=
  rfl

/-- Every odd positive natural number `n` factors as a product `∏ i, p i ^ m i` of positive
powers of pairwise distinct odd primes. -/
theorem exists_odd_prime_pow_factorization {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    ∃ (r : ℕ) (p m : Fin r → ℕ),
      (∀ i, (p i).Prime ∧ Odd (p i)) ∧
      (∀ i, 1 ≤ m i) ∧
      Pairwise (fun i j ↦ p i ≠ p j) ∧
      n = ∏ i, p i ^ m i := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let e : n.primeFactors ≃ Fin n.primeFactors.card := Finset.equivFin n.primeFactors
  let p : Fin n.primeFactors.card → ℕ := fun i ↦ (e.symm i).1
  let m : Fin n.primeFactors.card → ℕ := fun i ↦ n.factorization (p i)
  refine ⟨n.primeFactors.card, p, m, ?_, ?_, ?_, ?_⟩
  · intro i
    have hmem : p i ∈ n.primeFactors := (e.symm i).2
    have hprime : (p i).Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : p i ∣ n := Nat.dvd_of_mem_primeFactors hmem
    refine ⟨hprime, Nat.not_even_iff_odd.mp fun heven ↦ ?_⟩
    obtain ⟨k, hk⟩ := hdvd
    exact Nat.not_even_iff_odd.mpr hodd (hk ▸ heven.mul_right k)
  · intro i
    have hmem : p i ∈ n.primeFactors := (e.symm i).2
    have hprime : (p i).Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : p i ∣ n := Nat.dvd_of_mem_primeFactors hmem
    exact Nat.Prime.factorization_pos_of_dvd hprime hn0 hdvd
  · intro i j hij hpij
    exact hij (e.symm.injective (Subtype.ext hpij))
  · calc
      n = ∏ q : n.primeFactors, (q : ℕ) ^ n.factorization q :=
        Nat.prod_primeFactors_coe_pow_factorization hn0
      _ = ∏ i, p i ^ m i :=
        (Fintype.prod_equiv e.symm
          (fun i ↦ (e.symm i : ℕ) ^ n.factorization (e.symm i))
          (fun q ↦ (q : ℕ) ^ n.factorization q) (fun _ ↦ rfl)).symm

/-- Every even positive natural number `n` factors as `(∏ i, p i ^ m i) * 2 ^ k` with `k ≥ 1`,
pairwise distinct odd primes `p i`, and positive exponents `m i ≥ 1`. -/
theorem exists_odd_even_prime_pow_factorization {n : ℕ} (hn : 1 ≤ n) (heven : Even n) :
    ∃ (r : ℕ) (p m : Fin r → ℕ) (k : ℕ),
      1 ≤ k ∧
      (∀ i, (p i).Prime ∧ Odd (p i)) ∧
      (∀ i, 1 ≤ m i) ∧
      Pairwise (fun i j ↦ p i ≠ p j) ∧
      n = (∏ i, p i ^ m i) * 2 ^ k := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let k : ℕ := n.factorization 2
  have hk : 1 ≤ k :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (even_iff_two_dvd.mp heven)
  let q : ℕ := ordCompl[2] n
  have hq1 : 1 ≤ q := Nat.ordCompl_pos 2 hn0
  have hq_not_dvd : ¬ 2 ∣ q := Nat.not_dvd_ordCompl Nat.prime_two hn0
  have hq_odd : Odd q :=
    Nat.not_even_iff_odd.mp fun hq_even ↦ hq_not_dvd (even_iff_two_dvd.mp hq_even)
  obtain ⟨r, p, m, hpm, hm1, hpair, hq_eq⟩ := exists_odd_prime_pow_factorization hq1 hq_odd
  refine ⟨r, p, m, k, hk, hpm, hm1, hpair, ?_⟩
  calc
    n = 2 ^ k * q := (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
    _ = q * 2 ^ k := mul_comm (2 ^ k) q
    _ = (∏ i, p i ^ m i) * 2 ^ k := by rw [hq_eq]

/-- Ring isomorphism between `ZMod ((∏ i, p i ^ n i) * 2 ^ m)` and
`(∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m)` when `p : Fin r → ℕ` is a family of pairwise distinct
odd primes. -/
@[nolint defsWithUnderscore]
noncomputable def zmodEquivPiOddProdTwoPow {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j) :
    ZMod ((∏ i, p i ^ n i) * 2 ^ m) ≃+* (∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m) :=
  have hcop : Nat.Coprime (∏ i, p i ^ n i) (2 ^ m) := by
    refine Finset.prod_induction (fun i ↦ p i ^ n i) (fun x ↦ Nat.Coprime x (2 ^ m))
      (fun _ _ ha hb ↦ ha.mul_left hb) (Nat.coprime_one_left _) fun i _ ↦ ?_
    exact Nat.Coprime.pow (n i) m (hp i).2.coprime_two_right
  (ZMod.chineseRemainder hcop).trans
    (RingEquiv.prodCongr (zmodEquivPiPrimePow (fun i ↦ (hp i).1) hpair)
      (RingEquiv.refl (ZMod (2 ^ m))))

/-- First-component projection of `zmodEquivPiOddProdTwoPow` onto the odd prime-power factor
rings. -/
@[simp]
theorem zmodEquivPiOddProdTwoPow_fst {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (a : ZMod ((∏ i, p i ^ n i) * 2 ^ m)) (i : Fin r) :
    (zmodEquivPiOddProdTwoPow hp hpair a).1 i =
      ZMod.castHom
        ((Finset.dvd_prod_of_mem (fun j ↦ p j ^ n j) (Finset.mem_univ i)).trans
          (dvd_mul_right _ _))
        (ZMod (p i ^ n i)) a := by
  have h :
      (Pi.evalRingHom (fun j ↦ ZMod (p j ^ n j)) i).comp
          ((RingHom.fst ((j : Fin r) → ZMod (p j ^ n j)) (ZMod (2 ^ m))).comp
            (zmodEquivPiOddProdTwoPow (m := m) hp hpair).toRingHom) =
        ZMod.castHom
          ((Finset.dvd_prod_of_mem (fun j ↦ p j ^ n j) (Finset.mem_univ i)).trans
            (dvd_mul_right (∏ j, p j ^ n j) (2 ^ m)))
          (ZMod (p i ^ n i)) :=
    Subsingleton.elim _ _
  exact RingHom.congr_fun h a

/-- Second-component projection of `zmodEquivPiOddProdTwoPow` onto the `2`-power factor ring. -/
@[simp]
theorem zmodEquivPiOddProdTwoPow_snd {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (a : ZMod ((∏ i, p i ^ n i) * 2 ^ m)) :
    (zmodEquivPiOddProdTwoPow hp hpair a).2 =
      ZMod.castHom (dvd_mul_left (2 ^ m) (∏ i, p i ^ n i)) (ZMod (2 ^ m)) a := by
  have h :
      (RingHom.snd _ (ZMod (2 ^ m))).comp (zmodEquivPiOddProdTwoPow hp hpair).toRingHom =
        ZMod.castHom (dvd_mul_left (2 ^ m) (∏ i, p i ^ n i)) (ZMod (2 ^ m)) :=
    Subsingleton.elim _ _
  exact RingHom.congr_fun h a

/-- Graph isomorphism between `unitGraph (ZMod ((∏ i, p i ^ n i) * 2 ^ m))` and
`unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m))` for pairwise distinct odd primes `p i`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unitGraphZModEquivPiOddProdTwoPow {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j) :
    unitGraph (ZMod ((∏ i, p i ^ n i) * 2 ^ m)) ≃g
      unitGraph ((∀ i, ZMod (p i ^ n i)) × ZMod (2 ^ m)) :=
  unitGraphIsoOfRingEquiv (zmodEquivPiOddProdTwoPow hp hpair)

/-- Underlying vertex map of `unitGraphZModEquivPiOddProdTwoPow`. -/
@[simp]
theorem unitGraphZModEquivPiOddProdTwoPow_apply {r : ℕ} {p n : Fin r → ℕ} {m : ℕ}
    (hp : ∀ i, (p i).Prime ∧ Odd (p i)) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (a : ZMod ((∏ i, p i ^ n i) * 2 ^ m)) :
    unitGraphZModEquivPiOddProdTwoPow hp hpair a = zmodEquivPiOddProdTwoPow hp hpair a :=
  rfl

end PrimePowerDecomposition

end Papers.arxiv_2503_03421
