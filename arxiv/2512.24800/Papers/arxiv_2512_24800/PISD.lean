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

public import Papers.arxiv_2512_24800.Defs
public import Papers.arxiv_2512_24800.LocalizationAndRadical
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# `S`-Primary Ideals in Principal Ideal Semidomains

Characterization and structural properties of `S`-primary ideals, their radicals, and their
`S`-radicals in principal ideal semidomains (PISDs), together with concrete semiring models
`(ℕ, gcd, ·)` and `(ℕ, +, ·)`, formalized from Section 3 ("S-Primary ideals in PISD") of
`main.tex` (`arXiv:2512.24800v1`) under standard Lean axioms.

## Main declarations

* PISD arithmetic and prime sets: `Irreducible.prime_of_pisd`, `Ideal.IsPrime.isMaximal_of_pisd`,
  `exists_irreducible_pow_of_isPrimary_pisd`, `pisdPrimes`, `pisdPrimes_def`, `mem_pisdPrimes_iff`,
  `pisdPrimesMeeting`, `pisdPrimesMeeting_def`, `mem_pisdPrimesMeeting_iff`,
  `mem_pisdPrimesMeeting_iff_exists_dvd`, `pisdPrimesMeeting_subset`.
* Concrete PISD `(ℕ, gcd, ·)`: `GcdNat` (with `GcdNat.zero_val`, `GcdNat.one_val`,
  `GcdNat.add_val`, `GcdNat.mul_val`, `GcdNat.pow_val`), `GcdNat.instCommSemiring`,
  `GcdNat.instNontrivial`, `GcdNat.instNoZeroDivisors`, `GcdNat.instIsCancelMulZero`,
  `GcdNat.instIsDomain`, `GcdNat.instIsPrincipalIdealRing`, `GcdNat.dvd_iff`, `GcdNat.isUnit_iff`,
  `GcdNat.irreducible_iff`.
* Classification of nonzero `S`-primary ideals in a PISD:
  `isSPrimary_iff_exists_irreducible_pow_pisd`, `isSPrime_span_mul_irreducible_pisd`,
  `pisdPrimesMeeting_gcdNat_powers_three`, `isSPrimary_gcdNat_powers_three_iff`,
  `isSPrimary_gcdNat_witness`.
* `S`-maximality of the radical of a nonzero `S`-primary ideal and counterexamples:
  `IsSPrimary.isSMaximal_radical_pisd`, `not_isSMaximal_bot_radical_gcdNat`,
  `not_exists_irreducible_pow_bot_gcdNat`, `radical_span_nine_mul_twentyfive_gcdNat_ne`.
* `S`-radical in a PISD: `pisdSRadical`, `pisdSRadical_def`, `mem_pisdSRadical_iff`,
  `sRadical_span_mul_irreducible_pow`, `pisdSRadical_span_mul_irreducible_pow`,
  `IsSPrimary.isPrime_sRadical_pisd`, `IsSPrimary.isMaximal_sRadical_pisd`.
* `S`-`k`-primarity from `S`-`k`-primality of the radical and `(ℕ, +, ·)` counterexample:
  `IsPrimary.isSKPrimary_of_isSKPrime_radical_pisd`,
  `IsPrimary.isSKPPrimary_of_isSKPrime_radical_pisd`, `oddNatSubmonoid`, `oddNatSubmonoid_def`,
  `mem_oddNatSubmonoid_iff`, `evenGeFourIdeal`, `evenGeFourIdeal_def`, `mem_evenGeFourIdeal_iff`,
  `not_isPrincipalIdealRing_nat`, `evenGeFourIdeal_radical`, `isSKPrime_span_two_oddNatSubmonoid`,
  `not_isSubtractive_evenGeFourIdeal`, `not_isPrimary_evenGeFourIdeal`,
  `isSPrimary_evenGeFourIdeal_oddNatSubmonoid`, `not_isSKPrimary_evenGeFourIdeal_oddNatSubmonoid`.

## Source correspondence

* `arXiv:2512.24800v1` (`main.tex`, Section 3, lines 520–691):
  - PISD preliminaries and prime sets (lines 522–548): `Irreducible.prime_of_pisd`,
    `Ideal.IsPrime.isMaximal_of_pisd`, `exists_irreducible_pow_of_isPrimary_pisd`,
    `pisdPrimes`, `pisdPrimes_def`, `mem_pisdPrimes_iff`, `pisdPrimesMeeting`,
    `pisdPrimesMeeting_def`, `mem_pisdPrimesMeeting_iff`, `mem_pisdPrimesMeeting_iff_exists_dvd`,
    `pisdPrimesMeeting_subset`.
  - Example 3.1 (lines 529–531): `GcdNat` (with `GcdNat.zero_val`, `GcdNat.one_val`,
    `GcdNat.add_val`, `GcdNat.mul_val`, `GcdNat.pow_val`), `GcdNat.instCommSemiring`,
    `GcdNat.instNontrivial`, `GcdNat.instNoZeroDivisors`, `GcdNat.instIsCancelMulZero`,
    `GcdNat.instIsDomain`, `GcdNat.instIsPrincipalIdealRing`, `GcdNat.dvd_iff`,
    `GcdNat.isUnit_iff`, `GcdNat.irreducible_iff`.
  - Theorem 3.3 (lines 549–595): `isSPrimary_iff_exists_irreducible_pow_pisd`,
    `isSPrime_span_mul_irreducible_pisd`, and zero-ideal counterexample
    `not_exists_irreducible_pow_bot_gcdNat`.
  - Example 3.4 (lines 597–611): `pisdPrimesMeeting_gcdNat_powers_three`,
    `isSPrimary_gcdNat_powers_three_iff`, `isSPrimary_gcdNat_witness`.
  - Theorem 3.5 (lines 613–646): `IsSPrimary.isSMaximal_radical_pisd`, together with
    counterexamples `not_isSMaximal_bot_radical_gcdNat` and
    `radical_span_nine_mul_twentyfive_gcdNat_ne`.
  - Proposition 3.6 (lines 648–665): `pisdSRadical`, `pisdSRadical_def`, `mem_pisdSRadical_iff`,
    `sRadical_span_mul_irreducible_pow`, `pisdSRadical_span_mul_irreducible_pow`,
    `IsSPrimary.isPrime_sRadical_pisd`.
  - Proposition 3.7 (lines 666–672): `IsSPrimary.isMaximal_sRadical_pisd`.
  - Proposition 3.8 and example (lines 674–691): `IsPrimary.isSKPrimary_of_isSKPrime_radical_pisd`,
    `IsPrimary.isSKPPrimary_of_isSKPrime_radical_pisd`, `oddNatSubmonoid`, `oddNatSubmonoid_def`,
    `mem_oddNatSubmonoid_iff`, `evenGeFourIdeal`, `evenGeFourIdeal_def`,
    `mem_evenGeFourIdeal_iff`, `not_isPrincipalIdealRing_nat`, `evenGeFourIdeal_radical`,
    `isSKPrime_span_two_oddNatSubmonoid`, `not_isSubtractive_evenGeFourIdeal`,
    `not_isPrimary_evenGeFourIdeal`, `isSPrimary_evenGeFourIdeal_oddNatSubmonoid`,
    `not_isSKPrimary_evenGeFourIdeal_oddNatSubmonoid`.

## Formalization notes

* Theorem 3.3 (`main.tex:552–558`) states that an ideal `A` of a PISD `R` is `S`-primary iff
  `A = (v p^n)` with `p ∈ 𝐏 \ 𝐏_S` and `(v) ∩ S ≠ ∅`, omitting `A ≠ ⊥` (assumed in the proof
  at `main.tex:562`). Whenever `0 ∉ S`, `⊥` is `S`-primary, whereas `(v) ∩ S ≠ ∅` forces `v ≠ 0`
  and `p ∈ 𝐏` forces `p ≠ 0`, so `v * p ^ n ≠ 0` in the domain `R`; in `GcdNat` with
  `S = Submonoid.powers ⟨3⟩`, `⊥` is `S`-primary yet has no such representation
  (`not_exists_irreducible_pow_bot_gcdNat`). Hence `isSPrimary_iff_exists_irreducible_pow_pisd`
  includes `(hA0 : A ≠ ⊥)` (and `1 ≤ n` matching positive `n ∈ ℕ`).
* Theorem 3.5 (`main.tex:615`) likewise omits `A ≠ ⊥` (assumed tacitly at `main.tex:623`); in
  `GcdNat` with `S = Submonoid.powers ⟨3⟩`, `⊥` is `S`-primary while `⊥.radical = ⊥` is not
  `S`-maximal (`not_isSMaximal_bot_radical_gcdNat`). Hence `IsSPrimary.isSMaximal_radical_pisd`
  includes `(hA0 : A ≠ ⊥)`.
* Line 625 in the proof of Theorem 3.5 (`main.tex:619–646`) claims `\sqrt{(v p^k)} = (v p)`
  for `A = (v p^k)`; this fails whenever `v` is not squarefree, for instance `v = 9`, `p = 5`,
  `k = 2` in `GcdNat`, where `(span {⟨9 * 5 ^ 2⟩}).radical = span {⟨15⟩} ≠ span {⟨9 * 5⟩}`
  (`radical_span_nine_mul_twentyfive_gcdNat_ne`). Replacing `(v)` with its radical `(v₀)` yields
  `A.radical = span {v₀ * p}` with `¬ Disjoint (span {v₀} : Set R) S`, restoring the proof of
  `IsSPrimary.isSMaximal_radical_pisd`.
* In the non-PISD example on `(ℕ, +, ·)` (`main.tex:681–691`), `evenGeFourIdeal` (`2ℕ \ {2}`)
  is `oddNatSubmonoid`-primary (`isSPrimary_evenGeFourIdeal_oddNatSubmonoid`), its radical
  `span {2}` is `oddNatSubmonoid`-`k`-prime (`isSKPrime_span_two_oddNatSubmonoid`), and
  `evenGeFourIdeal` fails to be subtractive (`not_isSubtractive_evenGeFourIdeal`) and therefore
  fails to be `oddNatSubmonoid`-`k`-primary (`not_isSKPrimary_evenGeFourIdeal_oddNatSubmonoid`).
-/

public section

namespace Papers.arxiv_2512_24800

open _root_.Ideal

/-! ### Principal ideal semidomain arithmetic and prime sets -/

section PISDArithmetic

variable {R : Type*} [CommSemiring R] [IsPrincipalIdealRing R]

/-- In a principal ideal semidomain, every irreducible element is prime. -/
theorem Irreducible.prime_of_pisd {p : R} (hp : Irreducible p) : Prime p := by
  refine ⟨hp.ne_zero, hp.not_isUnit, fun a b hab ↦ ?_⟩
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (span ({p, a} : Set R))
  have hp_mem : p ∈ span ({d} : Set R) := by
    change p ∈ R ∙ d
    rw [← hd]
    exact subset_span (Set.mem_insert p {a})
  obtain ⟨c, hc⟩ := mem_span_singleton.mp hp_mem
  rcases hp.isUnit_or_isUnit hc with hdu | hcu
  · refine Or.inr ?_
    obtain ⟨v, hv⟩ := hdu.exists_left_inv
    have h1 : (1 : R) ∈ span ({p, a} : Set R) := by
      rw [hd]
      exact Submodule.mem_span_singleton.mpr ⟨v, hv⟩
    obtain ⟨u, w, huw⟩ := mem_span_pair.mp h1
    obtain ⟨q, hq⟩ := hab
    refine ⟨u * b + w * q, ?_⟩
    calc b = 1 * b := (one_mul b).symm
      _ = (u * p + w * a) * b := by rw [huw]
      _ = p * (u * b) + w * (a * b) := by ring
      _ = p * (u * b) + w * (p * q) := by rw [hq]
      _ = p * (u * b + w * q) := by ring
  · refine Or.inl ?_
    have ha_mem : a ∈ span ({d} : Set R) := by
      change a ∈ R ∙ d
      rw [← hd]
      exact subset_span (Set.mem_insert_of_mem p (Set.mem_singleton a))
    obtain ⟨u, hu⟩ : c ∣ 1 := hcu.dvd
    have hpd : p ∣ d := ⟨u, by
      calc d = d * 1 := (mul_one d).symm
        _ = d * (c * u) := by rw [hu]
        _ = (d * c) * u := by ring
        _ = p * u := by rw [hc]⟩
    exact dvd_trans hpd (mem_span_singleton.mp ha_mem)

/-- In a principal ideal semidomain, every nonzero prime ideal is maximal. -/
theorem Ideal.IsPrime.isMaximal_of_pisd [IsDomain R] {P : Ideal R} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    P.IsMaximal := by
  have hp : Prime (Submodule.IsPrincipal.generator P) :=
    Submodule.IsPrincipal.prime_generator_of_isPrime P hP0
  rw [← Ideal.span_singleton_generator P]
  exact PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible

private lemma exists_pow_mul_not_dvd_of_irreducible [IsDomain R] {p : R} (hp : Irreducible p) :
    ∀ x : R, x ≠ 0 → ∃ (n : ℕ) (u : R), x = p ^ n * u ∧ ¬ p ∣ u := by
  intro x
  refine WellFounded.induction wellFounded_dvdNotUnit
    (C := fun y ↦ y ≠ 0 → ∃ (n : ℕ) (u : R), y = p ^ n * u ∧ ¬ p ∣ u)
    x fun x ih hx0 ↦ ?_
  by_cases hpx : p ∣ x
  · obtain ⟨y, rfl⟩ := hpx
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hx0
    have hdvd : DvdNotUnit y (p * y) := ⟨hy0, p, hp.not_isUnit, mul_comm p y⟩
    obtain ⟨n, u, rfl, hpu⟩ := ih y hdvd hy0
    exact ⟨n + 1, u, by rw [pow_succ']; ring, hpu⟩
  · exact ⟨0, x, by simp, hpx⟩

/-- In a principal ideal semidomain, every nonzero primary ideal is generated by a positive power
`p ^ n` (`1 ≤ n`) of an irreducible element `p`. -/
theorem exists_irreducible_pow_of_isPrimary_pisd [IsDomain R] {Q : Ideal R}
    (hQ : Q.IsPrimary) (hQ0 : Q ≠ ⊥) :
    ∃ (p : R) (n : ℕ), Irreducible p ∧ 1 ≤ n ∧ Q = span {p ^ n} := by
  obtain ⟨q, rfl⟩ := IsPrincipalIdealRing.principal Q
  have hq0 : q ≠ 0 := fun h ↦ hQ0 (by rw [h, span_singleton_eq_bot])
  have hqu : ¬ IsUnit q := fun hu ↦ hQ.ne_top (span_singleton_eq_top.mpr hu)
  obtain ⟨p, hp, hpq⟩ := WfDvdMonoid.exists_irreducible_factor hqu hq0
  obtain ⟨n, u, rfl, hpu⟩ := exists_pow_mul_not_dvd_of_irreducible hp q hq0
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [pow_zero, one_mul] at hpq; exact False.elim (hpu hpq)
    · exact hpos
  have hmem : p ^ n * u ∈ span ({p ^ n * u} : Set R) := mem_span_singleton_self _
  rcases (isPrimary_iff.mp hQ).2 hmem with hpn | hu_rad
  · obtain ⟨c, hc⟩ := mem_span_singleton.mp hpn
    have hpn0 : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
    have huc : u * c = 1 := mul_left_cancel₀ hpn0 (by
      calc p ^ n * (u * c) = (p ^ n * u) * c := by ring
        _ = p ^ n := hc.symm
        _ = p ^ n * 1 := (mul_one _).symm)
    have hu_unit : IsUnit u := isUnit_of_dvd_one ⟨c, huc.symm⟩
    refine ⟨p, n, hp, hn1, le_antisymm ?_ ?_⟩
    · rw [span_singleton_le_iff_mem, mem_span_singleton]
      exact ⟨u, rfl⟩
    · rw [span_singleton_le_iff_mem, mem_span_singleton]
      obtain ⟨w, hw⟩ := hu_unit.exists_left_inv
      exact ⟨w, by calc p ^ n = 1 * p ^ n := (one_mul _).symm
        _ = (w * u) * p ^ n := by rw [hw]
        _ = (p ^ n * u) * w := by ring⟩
  · obtain ⟨k, hk⟩ := mem_radical_iff.mp hu_rad
    have hquk : p ∣ u ^ k := dvd_trans hpq (mem_span_singleton.mp hk)
    exact False.elim (hpu ((Irreducible.prime_of_pisd hp).dvd_of_dvd_pow hquk))

end PISDArithmetic

section PISDPrimes

/-- The set `𝐏` of irreducible elements of a commutative semiring `R`. -/
@[expose] def pisdPrimes (R : Type*) [CommSemiring R] : Set R := {p : R | Irreducible p}

/-- Definitional expansion of `pisdPrimes`. -/
theorem pisdPrimes_def (R : Type*) [CommSemiring R] : pisdPrimes R = {p : R | Irreducible p} := rfl

/-- The set `𝐏_S` of irreducible elements `p` of `R` whose principal ideal `(p)` meets `S`. -/
@[expose] def pisdPrimesMeeting (R : Type*) [CommSemiring R] (S : Submonoid R) : Set R :=
  {p : R | Irreducible p ∧ ¬ Disjoint (span {p} : Set R) S}

/-- Definitional expansion of `pisdPrimesMeeting`. -/
theorem pisdPrimesMeeting_def (R : Type*) [CommSemiring R] (S : Submonoid R) :
    pisdPrimesMeeting R S = {p : R | Irreducible p ∧ ¬ Disjoint (span {p} : Set R) S} := rfl

variable {R : Type*} [CommSemiring R]

/-- Simplification characterization of membership in `pisdPrimes`. -/
@[simp, grind =] theorem mem_pisdPrimes_iff {p : R} :
    p ∈ pisdPrimes R ↔ Irreducible p := Iff.rfl

/-- Equivalence characterization of membership in `pisdPrimesMeeting`. -/
@[grind =] theorem mem_pisdPrimesMeeting_iff {S : Submonoid R} {p : R} :
    p ∈ pisdPrimesMeeting R S ↔ Irreducible p ∧ ¬ Disjoint (span {p} : Set R) S := Iff.rfl

/-- An irreducible element `p` belongs to `pisdPrimesMeeting R S` iff `p` divides some `s ∈ S`. -/
theorem mem_pisdPrimesMeeting_iff_exists_dvd {S : Submonoid R} {p : R} :
    p ∈ pisdPrimesMeeting R S ↔ Irreducible p ∧ ∃ s ∈ S, p ∣ s := by
  simp only [mem_pisdPrimesMeeting_iff, Set.not_disjoint_iff, SetLike.mem_coe,
    mem_span_singleton]
  exact and_congr_right fun _ ↦ ⟨fun ⟨s, hps, hsS⟩ ↦ ⟨s, hsS, hps⟩,
    fun ⟨s, hsS, hps⟩ ↦ ⟨s, hps, hsS⟩⟩

/-- Every element of `pisdPrimesMeeting R S` belongs to `pisdPrimes R`. -/
theorem pisdPrimesMeeting_subset (S : Submonoid R) :
    pisdPrimesMeeting R S ⊆ pisdPrimes R := fun _ hp ↦ hp.1

end PISDPrimes

/-! ### The principal ideal semidomain `(ℕ, gcd, ·)` -/

section GcdNatModel

/-- The commutative semiring `(ℕ, gcd, ·)` whose addition is `Nat.gcd` (with additive identity `0`)
and whose multiplication is ordinary natural-number multiplication (with multiplicative identity
`1`). -/
@[ext]
structure GcdNat where
  /-- The underlying natural number. -/
  val : ℕ
deriving DecidableEq

namespace GcdNat

instance : Zero GcdNat := ⟨⟨0⟩⟩
instance : One GcdNat := ⟨⟨1⟩⟩
instance : Add GcdNat := ⟨fun a b ↦ ⟨Nat.gcd a.val b.val⟩⟩
instance : Mul GcdNat := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩

@[simp] theorem zero_val : (0 : GcdNat).val = 0 := rfl
@[simp] theorem one_val : (1 : GcdNat).val = 1 := rfl
@[simp] theorem add_val (a b : GcdNat) : (a + b).val = Nat.gcd a.val b.val := rfl
@[simp] theorem mul_val (a b : GcdNat) : (a * b).val = a.val * b.val := rfl

instance instCommSemiring : CommSemiring GcdNat where
  add_assoc a b c := by ext; exact Nat.gcd_assoc a.val b.val c.val
  zero_add a := by ext; exact Nat.gcd_zero_left a.val
  add_zero a := by ext; exact Nat.gcd_zero_right a.val
  add_comm a b := by ext; exact Nat.gcd_comm a.val b.val
  nsmul := nsmulRec
  left_distrib a b c := by
    ext
    change a.val * Nat.gcd b.val c.val = Nat.gcd (a.val * b.val) (a.val * c.val)
    rw [Nat.mul_comm a.val (Nat.gcd b.val c.val), Nat.mul_comm a.val b.val,
      Nat.mul_comm a.val c.val]
    exact (Nat.gcd_mul_right b.val a.val c.val).symm
  right_distrib a b c := by
    ext
    exact (Nat.gcd_mul_right a.val c.val b.val).symm
  zero_mul a := by ext; exact Nat.zero_mul a.val
  mul_zero a := by ext; exact Nat.mul_zero a.val
  mul_assoc a b c := by ext; exact Nat.mul_assoc a.val b.val c.val
  one_mul a := by ext; exact Nat.one_mul a.val
  mul_one a := by ext; exact Nat.mul_one a.val
  mul_comm a b := by ext; exact Nat.mul_comm a.val b.val
  natCast n := ⟨if n = 0 then 0 else 1⟩
  natCast_zero := rfl
  natCast_succ n := by
    ext
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]

@[simp] theorem pow_val (a : GcdNat) (n : ℕ) : (a ^ n).val = a.val ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, mul_val, ih]

instance instNontrivial : Nontrivial GcdNat := ⟨⟨0, 1, by decide⟩⟩

instance instNoZeroDivisors : NoZeroDivisors GcdNat where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hval : a.val * b.val = 0 := congrArg GcdNat.val h
    rcases Nat.mul_eq_zero.mp hval with ha | hb
    · exact Or.inl (GcdNat.ext ha)
    · exact Or.inr (GcdNat.ext hb)

instance instIsCancelMulZero : IsCancelMulZero GcdNat where
  mul_left_cancel_of_ne_zero := fun ha _ _ h ↦ GcdNat.ext
    (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun h0 ↦ ha (GcdNat.ext h0))
      (congrArg GcdNat.val h))
  mul_right_cancel_of_ne_zero := fun hb _ _ h ↦ GcdNat.ext
    (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fun h0 ↦ hb (GcdNat.ext h0))
      (congrArg GcdNat.val h))

instance instIsDomain : IsDomain GcdNat := {}

/-- Divisibility in `GcdNat` coincides with divisibility of underlying natural numbers. -/
theorem dvd_iff (a b : GcdNat) : a ∣ b ↔ a.val ∣ b.val :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.val, congrArg GcdNat.val hc⟩,
   fun ⟨c, hc⟩ ↦ ⟨⟨c⟩, GcdNat.ext hc⟩⟩

/-- The only unit of `GcdNat` is `1`. -/
theorem isUnit_iff (a : GcdNat) : IsUnit a ↔ a = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h ▸ isUnit_one⟩
  have h1 : u.val.val * u.inv.val = 1 := congrArg GcdNat.val u.val_inv
  rw [← hu]
  exact GcdNat.ext (Nat.eq_one_of_mul_eq_one_right h1)

/-- An element of `GcdNat` is irreducible if and only if its underlying natural number is prime. -/
theorem irreducible_iff (p : GcdNat) : Irreducible p ↔ p.val.Prime := by
  rw [_root_.irreducible_iff]
  constructor
  · rintro ⟨hp1, hmul⟩
    rw [isUnit_iff] at hp1
    have hp1' : p.val ≠ 1 := fun h ↦ hp1 (GcdNat.ext h)
    have hp0 : p.val ≠ 0 := fun h ↦ by
      have h0 := hmul (a := 0) (b := 0) (GcdNat.ext (by simp [h]))
      rw [isUnit_iff] at h0
      rcases h0 with h0 | h0 <;> exact absurd (congrArg GcdNat.val h0) (by decide)
    refine Nat.prime_def.mpr ⟨by omega, fun m ⟨k, hk⟩ ↦ ?_⟩
    have hmk := hmul (a := ⟨m⟩) (b := ⟨k⟩) (GcdNat.ext hk)
    rw [isUnit_iff, isUnit_iff] at hmk
    rcases hmk with hm1 | hk1
    · exact Or.inl (congrArg GcdNat.val hm1)
    · refine Or.inr ?_
      have hk1' : k = 1 := congrArg GcdNat.val hk1
      rw [hk, hk1', Nat.mul_one]
  · intro hp
    rw [isUnit_iff]
    refine ⟨fun h1 ↦ hp.ne_one (congrArg GcdNat.val h1), fun {a b} hab ↦ ?_⟩
    rw [isUnit_iff, isUnit_iff]
    have hval : p.val = a.val * b.val := congrArg GcdNat.val hab
    rcases hp.eq_one_or_self_of_dvd a.val ⟨b.val, hval⟩ with ha1 | hap
    · exact Or.inl (GcdNat.ext ha1)
    · refine Or.inr (GcdNat.ext ?_)
      have hp0 : p.val ≠ 0 := hp.ne_zero
      have hval' : p.val * b.val = p.val * 1 := by rw [← hap, ← hval, mul_one, hap]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0) hval'

/-- Every ideal of `GcdNat` is principal (`GcdNat` is a principal ideal semidomain). -/
instance instIsPrincipalIdealRing : IsPrincipalIdealRing GcdNat where
  principal I := by
    classical
    by_cases hbot : I = ⊥
    · subst hbot; exact ⟨⟨0, by simp⟩⟩
    · have hne : ∃ n : ℕ, ⟨n⟩ ∈ I ∧ 0 < n := by
        obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        refine ⟨x.val, hxI, Nat.pos_of_ne_zero fun h0 ↦ hx0 (GcdNat.ext h0)⟩
      let d := Nat.find hne
      obtain ⟨hdI, hdpos⟩ := Nat.find_spec hne
      refine ⟨⟨⟨d⟩, le_antisymm (fun x hx ↦ ?_) ((span_singleton_le_iff_mem I).mpr hdI)⟩⟩
      by_cases hx0 : x = 0
      · subst hx0; exact zero_mem _
      · have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 ↦ hx0 (GcdNat.ext h0)
        let g := Nat.gcd d x.val
        have hgI : ⟨g⟩ ∈ I := I.add_mem hdI hx
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_left x.val hdpos
        have hd_le_g : d ≤ g := Nat.not_lt.mp (Nat.find_min hne · ⟨hgI, hgpos⟩)
        have hg_le_d : g ≤ d := Nat.gcd_le_left x.val hdpos
        have hgd : g = d := Nat.le_antisymm hg_le_d hd_le_g
        rw [mem_span_singleton, dvd_iff]
        exact hgd ▸ Nat.gcd_dvd_right d x.val

end GcdNat

end GcdNatModel

/-! ### Characterization of `S`-primary ideals in a PISD -/

section PISDCharacterization

private lemma not_dvd_of_mem_pisdPrimes_diff {R : Type*} [CommSemiring R] {S : Submonoid R} {p : R}
    (hp : p ∈ pisdPrimes R \ pisdPrimesMeeting R S) {s : R} (hs : s ∈ S) : ¬ p ∣ s := fun hps ↦
  hp.2 (mem_pisdPrimesMeeting_iff_exists_dvd.mpr ⟨hp.1, s, hs, hps⟩)

private lemma pow_dvd_of_pow_dvd_mul_of_not_dvd {R : Type*} [CommSemiring R] [IsDomain R]
    {p a b : R} (hp : Prime p) (hpb : ¬ p ∣ b) :
    ∀ n : ℕ, p ^ n ∣ a * b → p ^ n ∣ a
  | 0, _ => by rw [pow_zero]; exact one_dvd a
  | n + 1, h => by
    have hpa : p ∣ a :=
      (hp.dvd_mul.mp (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero n)) h)).resolve_right hpb
    obtain ⟨a', rfl⟩ := hpa
    have h' : p ^ n ∣ a' * b := (mul_dvd_mul_iff_left hp.ne_zero).mp (by
      calc p * p ^ n = p ^ (n + 1) := (pow_succ' p n).symm
        _ ∣ (p * a') * b := h
        _ = p * (a' * b) := by ring)
    exact pow_succ' p n ▸ mul_dvd_mul_left p (pow_dvd_of_pow_dvd_mul_of_not_dvd hp hpb n h')

variable {R : Type*} [CommSemiring R] [IsPrincipalIdealRing R]

private lemma isPrimary_span_irreducible_pow [IsDomain R] {p : R} (hp : Irreducible p) {n : ℕ}
    (hn : 1 ≤ n) : (span ({p ^ n} : Set R)).IsPrimary := by
  have hprime : Prime p := Irreducible.prime_of_pisd hp
  refine isPrimary_iff.mpr ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : p ∣ 1 := dvd_trans (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hn))
      (mem_span_singleton.mp (htop ▸ Submodule.mem_top))
    exact hp.not_isUnit (isUnit_of_dvd_one h1)
  · rw [mem_span_singleton] at hab ⊢
    by_cases hpb : p ∣ b
    · exact Or.inr (mem_radical_iff.mpr ⟨n, mem_span_singleton.mpr (pow_dvd_pow_of_dvd hpb n)⟩)
    · exact Or.inl (pow_dvd_of_pow_dvd_mul_of_not_dvd hprime hpb n hab)

/-- **Characterization of nonzero `S`-primary ideals in a PISD.** A nonzero ideal `A` of a
principal ideal semidomain `R` is `S`-primary if and only if `A = span {v * p ^ n}` for some
`p ∈ pisdPrimes R \ pisdPrimesMeeting R S`, `v : R` with `¬ Disjoint (span {v} : Set R) S`, and
`1 ≤ n`. -/
theorem isSPrimary_iff_exists_irreducible_pow_pisd [IsDomain R] {S : Submonoid R} {A : Ideal R}
    (hA0 : A ≠ ⊥) :
    IsSPrimary A S ↔
      ∃ (p v : R) (n : ℕ), p ∈ pisdPrimes R \ pisdPrimesMeeting R S ∧
        ¬ Disjoint (span {v} : Set R) S ∧ 1 ≤ n ∧ A = span {v * p ^ n} := by
  constructor
  · intro hA
    obtain ⟨q, rfl⟩ := IsPrincipalIdealRing.principal A
    have hq0 : q ≠ 0 := fun h ↦ hA0 (by rw [h, span_singleton_eq_bot])
    obtain ⟨s, hs, hcol⟩ := (isSPrimary_iff_exists_colon_isPrimary hA.disjoint).mp hA
    have hcol0 : (span ({q} : Set R)).colon {s} ≠ ⊥ := fun hbot ↦
      hq0 (span_singleton_eq_bot.mp (le_bot_iff.mp (hbot ▸ le_colon)))
    obtain ⟨p, n, hp, hn1, hcol_eq⟩ := exists_irreducible_pow_of_isPrimary_pisd hcol hcol0
    have hq_mem : q ∈ span ({p ^ n} : Set R) := hcol_eq ▸ le_colon (mem_span_singleton_self q)
    obtain ⟨v, rfl⟩ := mem_span_singleton.mp hq_mem
    have hpn_mem : p ^ n ∈ (span ({p ^ n * v} : Set R)).colon {s} :=
      hcol_eq ▸ mem_span_singleton_self (p ^ n)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_span_singleton] at hpn_mem
    obtain ⟨q', hq'⟩ := hpn_mem
    have hpn0 : p ^ n ≠ 0 := pow_ne_zero n hp.ne_zero
    have hs_eq : s = v * q' := mul_left_cancel₀ hpn0 (by
      calc p ^ n * s = (p ^ n * v) * q' := hq'
        _ = p ^ n * (v * q') := by ring)
    refine ⟨p, v, n, ⟨hp, fun hpS ↦ ?_⟩, ?_, hn1, by rw [mul_comm]⟩
    · obtain ⟨_, s', hs', hps'⟩ := mem_pisdPrimesMeeting_iff_exists_dvd.mp hpS
      obtain ⟨c, hc⟩ := pow_dvd_pow_of_dvd hps' n
      have hmemA : s * s' ^ n ∈ span ({p ^ n * v} : Set R) :=
        mem_span_singleton.mpr ⟨q' * c, by
          calc s * s' ^ n = (v * q') * (p ^ n * c) := by rw [hs_eq, hc]
            _ = (p ^ n * v) * (q' * c) := by ring⟩
      exact Set.disjoint_left.mp hA.disjoint hmemA (S.mul_mem hs (S.pow_mem hs' n))
    · exact Set.not_disjoint_iff.mpr ⟨s, mem_span_singleton.mpr ⟨q', hs_eq⟩, hs⟩
  · rintro ⟨p, v, n, hp, hv, hn1, rfl⟩
    have hprime : Prime p := Irreducible.prime_of_pisd hp.1
    obtain ⟨s, hsv, hs⟩ := Set.not_disjoint_iff.mp hv
    obtain ⟨v₀, rfl⟩ := mem_span_singleton.mp hsv
    have hps : ¬ p ∣ v * v₀ := not_dvd_of_mem_pisdPrimes_diff hp hs
    have hpv₀ : ¬ p ∣ v₀ := fun h ↦ hps (dvd_mul_of_dvd_right h v)
    have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hps
    have hdisj : Disjoint (span ({v * p ^ n} : Set R) : Set R) S := by
      refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
      have hpx : p ∣ x := dvd_trans
        (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hn1)) v)
        (mem_span_singleton.mp hx)
      exact not_dvd_of_mem_pisdPrimes_diff hp hxS hpx
    refine (isSPrimary_iff_exists_colon_isPrimary hdisj).mpr ⟨v * v₀, hs, ?_⟩
    have hcol_eq : (span ({v * p ^ n} : Set R)).colon {v * v₀} = span {p ^ n} := by
      refine le_antisymm (fun x hx ↦ ?_) ?_
      · rw [Submodule.mem_colon_singleton, smul_eq_mul, mem_span_singleton] at hx
        obtain ⟨c, hc⟩ := hx
        have hdvd : p ^ n ∣ x * v₀ := ⟨c, mul_left_cancel₀ hv0 (by
          calc v * (x * v₀) = x * (v * v₀) := by ring
            _ = (v * p ^ n) * c := hc
            _ = v * (p ^ n * c) := by ring)⟩
        exact mem_span_singleton.mpr (pow_dvd_of_pow_dvd_mul_of_not_dvd hprime hpv₀ n hdvd)
      · rw [span_singleton_le_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul,
          mem_span_singleton]
        exact ⟨v₀, by ring⟩
    rw [hcol_eq]
    exact isPrimary_span_irreducible_pow hp.1 hn1

/-- Specialization `n = 1`: if `p ∈ pisdPrimes R \ pisdPrimesMeeting R S` and
`¬ Disjoint (span {v} : Set R) S`, then `span {v * p}` is `S`-prime. -/
theorem isSPrime_span_mul_irreducible_pisd {S : Submonoid R} {p v : R}
    (hp : p ∈ pisdPrimes R \ pisdPrimesMeeting R S) (hv : ¬ Disjoint (span {v} : Set R) S) :
    IsSPrime (span ({v * p} : Set R)) S := by
  have hprime : Prime p := Irreducible.prime_of_pisd hp.1
  obtain ⟨s, hsv, hs⟩ := Set.not_disjoint_iff.mp hv
  obtain ⟨v₀, rfl⟩ := mem_span_singleton.mp hsv
  refine ⟨Set.disjoint_left.mpr fun x hx hxS ↦ not_dvd_of_mem_pisdPrimes_diff hp hxS
    (dvd_trans (dvd_mul_left p v) (mem_span_singleton.mp hx)), v * v₀, hs, fun a b hab ↦ ?_⟩
  rw [mem_span_singleton] at hab
  rcases hprime.dvd_mul.mp (dvd_trans (dvd_mul_left p v) hab) with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact Or.inl (mem_span_singleton.mpr ⟨v₀ * c, by ring⟩)
  · exact Or.inr (mem_span_singleton.mpr ⟨v₀ * c, by ring⟩)

end PISDCharacterization

/-! ### `S`-primary ideals in `(ℕ, gcd, ·)` for `S = {3^k}` -/

section GcdNatExample

/-- In `GcdNat`, the only irreducible element dividing a power of `3` is `⟨3⟩`. -/
theorem pisdPrimesMeeting_gcdNat_powers_three :
    pisdPrimesMeeting GcdNat (Submonoid.powers (⟨3⟩ : GcdNat)) = {⟨3⟩} := by
  ext p
  rw [mem_pisdPrimesMeeting_iff_exists_dvd, GcdNat.irreducible_iff, Set.mem_singleton_iff]
  simp only [Submonoid.mem_powers_iff, GcdNat.dvd_iff]
  refine ⟨fun ⟨hp, _, ⟨k, rfl⟩, hpk⟩ ↦ ?_, fun h ↦ ?_⟩
  · simp only [GcdNat.pow_val] at hpk
    have hdvd3 : p.val ∣ 3 := hp.dvd_of_dvd_pow hpk
    exact GcdNat.ext ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hdvd3)
  · subst h
    exact ⟨by decide, ⟨3⟩, ⟨1, pow_one _⟩, dvd_rfl⟩

/-- Nonzero `(Submonoid.powers ⟨3⟩)`-primary ideals of `GcdNat` are precisely the principal ideals
`span {⟨3 ^ l * p ^ k⟩}` with `p` prime, `p ≠ 3`, and `1 ≤ k`. -/
theorem isSPrimary_gcdNat_powers_three_iff {A : Ideal GcdNat} (hA0 : A ≠ ⊥) :
    IsSPrimary A (Submonoid.powers (⟨3⟩ : GcdNat)) ↔
      ∃ (p l k : ℕ), p.Prime ∧ p ≠ 3 ∧ 1 ≤ k ∧ A = span {⟨3 ^ l * p ^ k⟩} := by
  rw [isSPrimary_iff_exists_irreducible_pow_pisd hA0, pisdPrimesMeeting_gcdNat_powers_three]
  constructor
  · rintro ⟨q, v, k, ⟨hq, hq3⟩, hv, hk1, rfl⟩
    rw [mem_pisdPrimes_iff, GcdNat.irreducible_iff] at hq
    rw [Set.mem_singleton_iff, GcdNat.ext_iff] at hq3
    obtain ⟨s, hsv, hs⟩ := Set.not_disjoint_iff.mp hv
    rw [SetLike.mem_coe, mem_span_singleton, GcdNat.dvd_iff] at hsv
    rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hs
    obtain ⟨r, rfl⟩ := hs
    simp only [GcdNat.pow_val] at hsv
    obtain ⟨l, _, hvl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hsv
    refine ⟨q.val, l, k, hq, hq3, hk1, ?_⟩
    congr 2; ext; simp [hvl]
  · rintro ⟨p, l, k, hp, hp3, hk1, rfl⟩
    refine ⟨⟨p⟩, ⟨3 ^ l⟩, k, ⟨(GcdNat.irreducible_iff ⟨p⟩).mpr hp, ?_⟩, ?_, hk1, ?_⟩
    · rw [Set.mem_singleton_iff, GcdNat.ext_iff]; exact hp3
    · refine Set.not_disjoint_iff.mpr ⟨⟨3 ^ l⟩, mem_span_singleton_self _, ⟨l, ?_⟩⟩
      ext; simp
    · congr 2; ext; simp

end GcdNatExample

/-! ### `S`-maximality of the radical of a nonzero `S`-primary ideal and counterexamples -/

section RadicalSMaximal

variable {R : Type*} [CommSemiring R] [IsPrincipalIdealRing R]

private lemma radical_span_mul_irreducible_pow {S : Submonoid R} {p v v₀ : R} {k : ℕ}
    (hp : p ∈ pisdPrimes R \ pisdPrimesMeeting R S) (hv : ¬ Disjoint (span {v} : Set R) S)
    (hk : 1 ≤ k) (hv₀ : (span ({v} : Set R)).radical = span {v₀}) :
    (span ({v * p ^ k} : Set R)).radical = span {v₀ * p} := by
  have hprime : Prime p := Irreducible.prime_of_pisd hp.1
  obtain ⟨s, hsv, hs⟩ := Set.not_disjoint_iff.mp hv
  have hv₀_mem : v₀ ∈ (span ({v} : Set R)).radical := hv₀ ▸ mem_span_singleton_self v₀
  obtain ⟨m, hm⟩ := mem_radical_iff.mp hv₀_mem
  rw [mem_span_singleton] at hm
  have hvs : v ∣ s := mem_span_singleton.mp hsv
  have hv₀v : v₀ ∣ v := mem_span_singleton.mp (hv₀ ▸ le_radical (mem_span_singleton_self v))
  have hpv₀ : ¬ p ∣ v₀ := fun h ↦ not_dvd_of_mem_pisdPrimes_diff hp hs
    (dvd_trans h (dvd_trans hv₀v hvs))
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨r, hr⟩ := mem_radical_iff.mp hx
    rw [mem_span_singleton] at hr ⊢
    have hvxr : v ∣ x ^ r := dvd_trans (dvd_mul_right v (p ^ k)) hr
    have hpxr : p ∣ x ^ r := dvd_trans
      (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk)) v) hr
    have hv₀x : v₀ ∣ x := mem_span_singleton.mp
      (hv₀ ▸ mem_radical_iff.mpr ⟨r, mem_span_singleton.mpr hvxr⟩)
    have hpx : p ∣ x := hprime.dvd_of_dvd_pow hpxr
    obtain ⟨y, rfl⟩ := hv₀x
    obtain ⟨z, hz⟩ := (hprime.dvd_mul.mp hpx).resolve_left hpv₀
    exact ⟨z, by rw [hz]; ring⟩
  · rw [span_singleton_le_iff_mem]
    refine mem_radical_iff.mpr ⟨max m k, mem_span_singleton.mpr ?_⟩
    rw [mul_pow]
    refine mul_dvd_mul ?_ (pow_dvd_pow p (le_max_right m k))
    exact dvd_trans hm (pow_dvd_pow v₀ (le_max_left m k))

/-- In a principal ideal semidomain, the radical of every nonzero `S`-primary ideal is
`S`-maximal. -/
theorem IsSPrimary.isSMaximal_radical_pisd [IsDomain R] {S : Submonoid R} {A : Ideal R}
    (hA : IsSPrimary A S) (hA0 : A ≠ ⊥) : IsSMaximal A.radical S := by
  obtain ⟨p, v, k, hp, hv, hk, rfl⟩ := (isSPrimary_iff_exists_irreducible_pow_pisd hA0).mp hA
  have hprime : Prime p := Irreducible.prime_of_pisd hp.1
  obtain ⟨v₀, hv₀⟩ := IsPrincipalIdealRing.principal (span ({v} : Set R)).radical
  have hrad : (span ({v * p ^ k} : Set R)).radical = span {v₀ * p} :=
    radical_span_mul_irreducible_pow hp hv hk hv₀
  have hv₀_disj : ¬ Disjoint (span ({v₀} : Set R) : Set R) S := by
    obtain ⟨s, hsv, hs⟩ := Set.not_disjoint_iff.mp hv
    refine Set.not_disjoint_iff.mpr ⟨s, ?_, hs⟩
    change s ∈ R ∙ v₀
    rw [← hv₀]
    exact le_radical hsv
  obtain ⟨t, htv₀, htS⟩ := Set.not_disjoint_iff.mp hv₀_disj
  obtain ⟨u, htu⟩ := mem_span_singleton.mp htv₀
  refine ⟨hA.isSPrime_radical.disjoint, t, htS, fun I hle ↦ ?_⟩
  rw [hrad] at hle
  obtain ⟨x, rfl⟩ := IsPrincipalIdealRing.principal I
  have hxv₀p : x ∣ v₀ * p := mem_span_singleton.mp (hle (mem_span_singleton_self (v₀ * p)))
  obtain ⟨y, hy⟩ := hxv₀p
  have hpxy : p ∣ x * y := ⟨v₀, by rw [← hy]; ring⟩
  rcases hprime.dvd_mul.mp hpxy with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · refine Or.inl fun z hz ↦ ?_
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
    rw [hrad, mem_span_singleton]
    exact ⟨u * x' * c, by rw [htu]; ring⟩
  · refine Or.inr (Set.not_disjoint_iff.mpr ⟨t, mem_span_singleton.mpr ?_, htS⟩)
    have hp0 : p ≠ 0 := hp.1.ne_zero
    have hv₀_eq : v₀ = x * y' := mul_left_cancel₀ hp0 (by
      calc p * v₀ = v₀ * p := by ring
        _ = x * (p * y') := hy
        _ = p * (x * y') := by ring)
    exact ⟨y' * u, by rw [htu, hv₀_eq]; ring⟩

/-- Counterexample showing `A ≠ ⊥` is required for `IsSPrimary.isSMaximal_radical_pisd`: in
`GcdNat` with `S = Submonoid.powers ⟨3⟩`, `⊥` is `S`-primary, yet `⊥.radical` is not
`S`-maximal. -/
theorem not_isSMaximal_bot_radical_gcdNat :
    IsSPrimary (⊥ : Ideal GcdNat) (Submonoid.powers (⟨3⟩ : GcdNat)) ∧
      ¬ IsSMaximal (⊥ : Ideal GcdNat).radical (Submonoid.powers (⟨3⟩ : GcdNat)) := by
  refine ⟨⟨Set.disjoint_left.mpr fun x hx hxS ↦ ?_, 1, Submonoid.one_mem _, fun a b hab ↦ ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS
    obtain ⟨n, hn⟩ := hxS
    have h0 : (3 : ℕ) ^ n = 0 := by
      have := congrArg GcdNat.val (hn.trans hx)
      simp at this
    exact pow_ne_zero n (by decide) h0
  · rw [Submodule.mem_bot, mul_eq_zero] at hab
    rcases hab with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
  · rintro ⟨_, s, hs, hmax⟩
    rw [Submonoid.mem_powers_iff] at hs
    obtain ⟨n, rfl⟩ := hs
    have hle : (⊥ : Ideal GcdNat).radical ≤ span ({⟨5⟩} : Set GcdNat) := by
      rw [radical_bot_of_isReduced]; exact bot_le
    rcases hmax (span ({⟨5⟩} : Set GcdNat)) hle with hsub | hndisj
    · have h0 := hsub ⟨5⟩ (mem_span_singleton_self _)
      rw [radical_bot_of_isReduced, Submodule.mem_bot] at h0
      have hval : (3 : ℕ) ^ n * 5 = 0 := by
        have := congrArg GcdNat.val h0
        simp at this
      exact mul_ne_zero (pow_ne_zero n (by decide)) (by decide) hval
    · obtain ⟨x, hx5, hxS⟩ := Set.not_disjoint_iff.mp hndisj
      rw [SetLike.mem_coe, mem_span_singleton, GcdNat.dvd_iff] at hx5
      rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS
      obtain ⟨m, rfl⟩ := hxS
      simp only [GcdNat.pow_val] at hx5
      have h5 : (5 : ℕ) ∣ 3 := (by decide : Nat.Prime 5).dvd_of_dvd_pow hx5
      omega

/-- Counterexample showing `A ≠ ⊥` is required for `isSPrimary_iff_exists_irreducible_pow_pisd`
(omitted in `main.tex:552–558`): in `GcdNat` with `S = Submonoid.powers ⟨3⟩`, `⊥` is
`S`-primary, yet cannot be written as `span {v * p ^ n}` with
`p ∈ pisdPrimes GcdNat \ pisdPrimesMeeting GcdNat S` and `¬ Disjoint (span {v} : Set GcdNat) S`. -/
theorem not_exists_irreducible_pow_bot_gcdNat :
    IsSPrimary (⊥ : Ideal GcdNat) (Submonoid.powers (⟨3⟩ : GcdNat)) ∧
      ¬ ∃ (p v : GcdNat) (n : ℕ),
        p ∈ pisdPrimes GcdNat \ pisdPrimesMeeting GcdNat (Submonoid.powers (⟨3⟩ : GcdNat)) ∧
        ¬ Disjoint (span {v} : Set GcdNat) (Submonoid.powers (⟨3⟩ : GcdNat)) ∧
        (⊥ : Ideal GcdNat) = span {v * p ^ n} := by
  refine ⟨not_isSMaximal_bot_radical_gcdNat.1, ?_⟩
  rintro ⟨p, v, n, hp, hv, hbot⟩
  obtain ⟨s, hsv, hs⟩ := Set.not_disjoint_iff.mp hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [SetLike.mem_coe, span_singleton_zero, Submodule.mem_bot] at hsv
    exact Set.disjoint_left.mp not_isSMaximal_bot_radical_gcdNat.1.disjoint
      (hsv ▸ Submodule.zero_mem _) hs
  have hmul0 : v * p ^ n ≠ 0 := mul_ne_zero hv0 (pow_ne_zero n hp.1.ne_zero)
  have hmem : v * p ^ n ∈ (⊥ : Ideal GcdNat) := hbot ▸ mem_span_singleton_self (v * p ^ n)
  rw [Submodule.mem_bot] at hmem
  exact hmul0 hmem

/-- Counterexample showing `\sqrt{(v p^k)}` need not equal `(v p)` in a PISD: in `GcdNat`,
`(span {⟨9 * 5 ^ 2⟩}).radical = span {⟨15⟩} ≠ span {⟨9 * 5⟩}`. -/
theorem radical_span_nine_mul_twentyfive_gcdNat_ne :
    (span ({⟨9 * 5 ^ 2⟩} : Set GcdNat)).radical = span {⟨15⟩} ∧
      (span ({⟨9 * 5 ^ 2⟩} : Set GcdNat)).radical ≠ span {⟨9 * 5⟩} := by
  have hrad : (span ({⟨9 * 5 ^ 2⟩} : Set GcdNat)).radical = span {⟨15⟩} := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨m, hm⟩ := mem_radical_iff.mp hx
      rw [mem_span_singleton, GcdNat.dvd_iff] at hm ⊢
      simp only [GcdNat.pow_val] at hm
      have h3 : 3 ∣ x.val := (by decide : Nat.Prime 3).dvd_of_dvd_pow
        (dvd_trans (⟨3 * 5 ^ 2, by norm_num⟩ : 3 ∣ 9 * 5 ^ 2) hm)
      have h5 : 5 ∣ x.val := (by decide : Nat.Prime 5).dvd_of_dvd_pow
        (dvd_trans (⟨9 * 5, by norm_num⟩ : 5 ∣ 9 * 5 ^ 2) hm)
      obtain ⟨a, ha⟩ := h3
      obtain ⟨b, hb⟩ := h5
      refine ⟨a / 5, ?_⟩
      change x.val = 15 * (a / 5)
      omega
    · rw [span_singleton_le_iff_mem]
      refine mem_radical_iff.mpr ⟨2, mem_span_singleton.mpr ?_⟩
      rw [GcdNat.dvd_iff, GcdNat.pow_val]
      exact ⟨1, by norm_num⟩
  refine ⟨hrad, fun heq ↦ ?_⟩
  have h15 : (⟨15⟩ : GcdNat) ∈ span ({⟨9 * 5⟩} : Set GcdNat) := by
    rw [← heq, hrad]
    exact mem_span_singleton_self (⟨15⟩ : GcdNat)
  rw [mem_span_singleton, GcdNat.dvd_iff] at h15
  obtain ⟨k, hk⟩ := h15
  change 15 = 9 * 5 * k at hk
  omega

end RadicalSMaximal

/-! ### The `S`-radical of ideals in a PISD -/

section SRadiCalPISD

/-- Compatibility abbreviation for the `S`-radical `sRadical` in a PISD. -/
abbrev pisdSRadical {R : Type*} [CommSemiring R] (S : Submonoid R) (I : Ideal R) : Ideal R :=
  sRadical S I

/-- Definitional expansion of `pisdSRadical`. -/
theorem pisdSRadical_def {R : Type*} [CommSemiring R] (S : Submonoid R) (I : Ideal R) :
    (pisdSRadical S I : Set R) = {a : R | ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I} := rfl

/-- Simplification characterization of membership in `pisdSRadical`. -/
theorem mem_pisdSRadical_iff {R : Type*} [CommSemiring R]
    {S : Submonoid R} {I : Ideal R} {a : R} :
    a ∈ pisdSRadical S I ↔ ∃ s ∈ S, ∃ n : ℕ, s * a ^ n ∈ I := Iff.rfl

variable {R : Type*} [CommSemiring R] [IsPrincipalIdealRing R]

/-- In a PISD, `sRadical S (span {v * p ^ k}) = span {p}` whenever `1 ≤ k`,
`p ∈ pisdPrimes R \ pisdPrimesMeeting R S`, and `¬ Disjoint (span {v} : Set R) S`. -/
theorem sRadical_span_mul_irreducible_pow {S : Submonoid R} {p v : R} {k : ℕ}
    (hp : p ∈ pisdPrimes R \ pisdPrimesMeeting R S) (hv : ¬ Disjoint (span {v} : Set R) S)
    (hk : 1 ≤ k) :
    sRadical S (span ({v * p ^ k} : Set R)) = span {p} := by
  have hprime : Prime p := Irreducible.prime_of_pisd hp.1
  obtain ⟨s, hsv, hs⟩ := Set.not_disjoint_iff.mp hv
  obtain ⟨v₀, rfl⟩ := mem_span_singleton.mp hsv
  refine le_antisymm (fun a ha ↦ ?_) ?_
  · obtain ⟨t, ht, n, hta⟩ := mem_sRadical_iff.mp ha
    rw [mem_span_singleton] at hta ⊢
    have hpt : p ∣ t * a ^ n := dvd_trans
      (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk)) v) hta
    have hpa : p ∣ a ^ n := (hprime.dvd_mul.mp hpt).resolve_left
      (not_dvd_of_mem_pisdPrimes_diff hp ht)
    exact hprime.dvd_of_dvd_pow hpa
  · rw [span_singleton_le_iff_mem, mem_sRadical_iff]
    exact ⟨v * v₀, hs, k, mem_span_singleton.mpr ⟨v₀, by ring⟩⟩

/-- Compatibility theorem for `sRadical_span_mul_irreducible_pow`. -/
theorem pisdSRadical_span_mul_irreducible_pow {S : Submonoid R} {p v : R} {k : ℕ}
    (hp : p ∈ pisdPrimes R \ pisdPrimesMeeting R S) (hv : ¬ Disjoint (span {v} : Set R) S)
    (hk : 1 ≤ k) :
    sRadical S (span ({v * p ^ k} : Set R)) = span {p} :=
  sRadical_span_mul_irreducible_pow hp hv hk

/-- In a principal ideal semidomain, the `S`-radical of every `S`-primary ideal is a prime
ideal. -/
theorem IsSPrimary.isPrime_sRadical_pisd [IsDomain R] {S : Submonoid R} {A : Ideal R}
    (hA : IsSPrimary A S) : (sRadical S A).IsPrime := by
  by_cases hA0 : A = ⊥
  · subst hA0
    have hbot : sRadical S (⊥ : Ideal R) = ⊥ := by
      refine le_antisymm (fun a ha ↦ ?_) bot_le
      obtain ⟨s, hs, n, hsa⟩ := mem_sRadical_iff.mp ha
      rw [Submodule.mem_bot, mul_eq_zero] at hsa
      have hs0 : s ≠ 0 := fun h ↦ Set.disjoint_left.mp hA.disjoint (h ▸ zero_mem _) hs
      rw [Submodule.mem_bot]
      by_contra ha0
      exact pow_ne_zero n ha0 (hsa.resolve_left hs0)
    rw [hbot]
    exact (isPrime_iff).mpr ⟨bot_ne_top, fun {a b} hab ↦ by
      rw [Submodule.mem_bot, mul_eq_zero] at hab
      exact hab.imp (by simp) (by simp)⟩
  · obtain ⟨p, v, k, hp, hv, hk, rfl⟩ := (isSPrimary_iff_exists_irreducible_pow_pisd hA0).mp hA
    rw [sRadical_span_mul_irreducible_pow hp hv hk]
    exact (span_singleton_prime hp.1.ne_zero).mpr (Irreducible.prime_of_pisd hp.1)

/-- In a principal ideal semidomain, the `S`-radical of every nonzero `S`-primary ideal is a
maximal ideal. -/
theorem IsSPrimary.isMaximal_sRadical_pisd [IsDomain R] {S : Submonoid R} {A : Ideal R}
    (hA : IsSPrimary A S) (hA0 : A ≠ ⊥) : (sRadical S A).IsMaximal := by
  obtain ⟨p, v, k, hp, hv, hk, rfl⟩ := (isSPrimary_iff_exists_irreducible_pow_pisd hA0).mp hA
  rw [sRadical_span_mul_irreducible_pow hp hv hk]
  exact PrincipalIdealRing.isMaximal_of_irreducible hp.1

end SRadiCalPISD

/-! ### `S`-`k`-primarity in a PISD and counterexample on `(ℕ, +, ·)` -/

section SKPrimaryPISD

private lemma isSubtractive_span_irreducible_pow {R : Type*} [CommSemiring R] [IsDomain R]
    {p : R} (hp0 : p ≠ 0) (hp : (span ({p} : Set R)).IsSubtractive) :
    ∀ n : ℕ, (span ({p ^ n} : Set R)).IsSubtractive
  | 0 => by
    rw [pow_zero, span_singleton_one]
    exact isSubtractive_iff.mpr fun _ _ _ _ ↦ Submodule.mem_top
  | n + 1 => by
    have ihn := isSubtractive_span_irreducible_pow hp0 hp n
    refine isSubtractive_iff.mpr fun a b hab hb ↦ ?_
    have hab1 : a + b ∈ span ({p} : Set R) :=
      span_singleton_le_span_singleton.mpr (dvd_pow_self p (Nat.succ_ne_zero n)) hab
    have hb1 : b ∈ span ({p} : Set R) :=
      span_singleton_le_span_singleton.mpr (dvd_pow_self p (Nat.succ_ne_zero n)) hb
    obtain ⟨a', rfl⟩ := mem_span_singleton.mp (hp.mem_of_add_mem hab1 hb1)
    obtain ⟨b', rfl⟩ := mem_span_singleton.mp hb
    rw [mem_span_singleton] at hab ⊢
    have hdvd : p ^ n ∣ a' + p ^ n * b' := (mul_dvd_mul_iff_left hp0).mp (by
      calc p * p ^ n = p ^ (n + 1) := (pow_succ' p n).symm
        _ ∣ p * a' + p ^ (n + 1) * b' := hab
        _ = p * (a' + p ^ n * b') := by rw [pow_succ']; ring)
    have ha' : a' ∈ span ({p ^ n} : Set R) := ihn.mem_of_add_mem
      (mem_span_singleton.mpr hdvd) (mem_span_singleton.mpr (dvd_mul_right (p ^ n) b'))
    obtain ⟨c, rfl⟩ := mem_span_singleton.mp ha'
    exact ⟨c, by rw [pow_succ']; ring⟩

/-- In a principal ideal semidomain, if a primary ideal `A` is disjoint from `S` and its radical
`A.radical` is `S`-`k`-prime, then `A` is `S`-`k`-primary. -/
theorem IsPrimary.isSKPrimary_of_isSKPrime_radical_pisd {R : Type*} [CommSemiring R] [IsDomain R]
    [IsPrincipalIdealRing R] {S : Submonoid R} {A : Ideal R}
    (hA : A.IsPrimary) (hdisj : Disjoint (A : Set R) S) (hP : IsSKPrime A.radical S) :
    IsSKPrimary A S := by
  refine ⟨?_, IsPrimary.isSPrimary hA hdisj⟩
  by_cases hA0 : A = ⊥
  · subst hA0; exact inferInstance
  · obtain ⟨p, n, hp, hn1, hAeq⟩ := exists_irreducible_pow_of_isPrimary_pisd hA hA0
    subst hAeq
    have hprime : Prime p := Irreducible.prime_of_pisd hp
    have hrad : (span ({p ^ n} : Set R)).radical = span {p} := by
      refine le_antisymm (fun x hx ↦ ?_) ?_
      · obtain ⟨m, hm⟩ := mem_radical_iff.mp hx
        rw [mem_span_singleton] at hm ⊢
        exact hprime.dvd_of_dvd_pow
          (dvd_trans (dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hn1)) hm)
      · rw [span_singleton_le_iff_mem]
        exact mem_radical_iff.mpr ⟨n, mem_span_singleton_self (p ^ n)⟩
    have hp_sub : (span ({p} : Set R)).IsSubtractive := hrad ▸ hP.isSubtractive
    exact isSubtractive_span_irreducible_pow hp.ne_zero hp_sub n

/-- In a principal ideal semidomain, if a primary ideal `A` is disjoint from `S` and
`P = A.radical` is `S`-`k`-prime, then `A` is `S`-`k`-`P`-primary. -/
theorem IsPrimary.isSKPPrimary_of_isSKPrime_radical_pisd {R : Type*} [CommSemiring R] [IsDomain R]
    [IsPrincipalIdealRing R] {S : Submonoid R} {A : Ideal R}
    (hA : A.IsPrimary) (hdisj : Disjoint (A : Set R) S) (hP : IsSKPrime A.radical S) :
    IsSKPPrimary A S A.radical :=
  ⟨IsPrimary.isSKPrimary_of_isSKPrime_radical_pisd hA hdisj hP, rfl⟩

/-- The multiplicative submonoid `{2n + 1 : n ∈ ℕ}` of odd natural numbers in `(ℕ, +, ·)`. -/
@[expose] def oddNatSubmonoid : Submonoid ℕ where
  carrier := {n : ℕ | Odd n}
  one_mem' := by decide
  mul_mem' ha hb := ha.mul hb

/-- Definitional expansion of `oddNatSubmonoid`. -/
theorem oddNatSubmonoid_def : (oddNatSubmonoid : Set ℕ) = {n : ℕ | Odd n} := rfl

/-- Simplification characterization of membership in `oddNatSubmonoid`. -/
@[simp, grind =] theorem mem_oddNatSubmonoid_iff {n : ℕ} : n ∈ oddNatSubmonoid ↔ Odd n := Iff.rfl

/-- The ideal `2ℕ \ {2} = {n ∈ ℕ | n = 0 ∨ (2 ∣ n ∧ 4 ≤ n)}` in `(ℕ, +, ·)`. -/
@[expose] def evenGeFourIdeal : Ideal ℕ where
  carrier := {n : ℕ | n = 0 ∨ (2 ∣ n ∧ 4 ≤ n)}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨h2a, h4a⟩ <;> rcases hb with rfl | ⟨h2b, h4b⟩
    · exact Or.inl rfl
    · rw [zero_add]; exact Or.inr ⟨h2b, h4b⟩
    · rw [add_zero]; exact Or.inr ⟨h2a, h4a⟩
    · exact Or.inr ⟨dvd_add h2a h2b, by omega⟩
  smul_mem' r {a} ha := by
    rw [smul_eq_mul]
    rcases ha with rfl | ⟨h2a, h4a⟩
    · exact Or.inl (mul_zero r)
    · rcases Nat.eq_zero_or_pos r with rfl | hr
      · exact Or.inl (zero_mul a)
      · exact Or.inr ⟨dvd_mul_of_dvd_right h2a r, by nlinarith⟩

/-- Definitional expansion of `evenGeFourIdeal`. -/
theorem evenGeFourIdeal_def :
    (evenGeFourIdeal : Set ℕ) = {n : ℕ | n = 0 ∨ (2 ∣ n ∧ 4 ≤ n)} := rfl

/-- Equivalence characterization of membership in `evenGeFourIdeal`. -/
@[grind =] theorem mem_evenGeFourIdeal_iff {n : ℕ} :
    n ∈ evenGeFourIdeal ↔ n = 0 ∨ (2 ∣ n ∧ 4 ≤ n) := Iff.rfl

/-- The semiring `(ℕ, +, ·)` is not a principal ideal semidomain (`evenGeFourIdeal` is not
principal). -/
theorem not_isPrincipalIdealRing_nat : ¬ IsPrincipalIdealRing ℕ := by
  intro h
  obtain ⟨d, hd⟩ := h.principal evenGeFourIdeal
  have h4 : d ∣ 4 := mem_span_singleton.mp (by
    change (4 : ℕ) ∈ ℕ ∙ d
    rw [← hd]
    exact mem_evenGeFourIdeal_iff.mpr (Or.inr ⟨⟨2, by norm_num⟩, by norm_num⟩))
  have h6 : d ∣ 6 := mem_span_singleton.mp (by
    change (6 : ℕ) ∈ ℕ ∙ d
    rw [← hd]
    exact mem_evenGeFourIdeal_iff.mpr (Or.inr ⟨⟨3, by norm_num⟩, by norm_num⟩))
  have hd2 : d ∣ 2 := by
    have : d ∣ 6 - 4 := Nat.dvd_sub h6 h4
    simpa using this
  have h2mem : (2 : ℕ) ∈ evenGeFourIdeal := by
    rw [hd]
    obtain ⟨k, hk⟩ := hd2
    exact Submodule.mem_span_singleton.mpr ⟨k, by rw [smul_eq_mul, mul_comm, ← hk]⟩
  rw [mem_evenGeFourIdeal_iff] at h2mem
  omega

/-- The radical of `evenGeFourIdeal` in `(ℕ, +, ·)` is `Ideal.span {2}`. -/
theorem evenGeFourIdeal_radical : evenGeFourIdeal.radical = span {(2 : ℕ)} := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨n, hn⟩ := mem_radical_iff.mp hx
    rw [mem_evenGeFourIdeal_iff] at hn
    rw [mem_span_singleton]
    rcases hn with h0 | ⟨h2, _⟩
    · by_cases hx0 : x = 0
      · subst hx0; exact dvd_zero 2
      · exact False.elim (pow_ne_zero n hx0 h0)
    · exact Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  · rw [span_singleton_le_iff_mem]
    refine mem_radical_iff.mpr ⟨2, mem_evenGeFourIdeal_iff.mpr ?_⟩
    exact Or.inr ⟨⟨2, by norm_num⟩, by norm_num⟩

/-- In `(ℕ, +, ·)`, `Ideal.span {2}` is `oddNatSubmonoid`-`k`-prime. -/
theorem isSKPrime_span_two_oddNatSubmonoid :
    IsSKPrime (span {(2 : ℕ)}) oddNatSubmonoid := by
  refine ⟨inferInstance, Set.disjoint_left.mpr fun x hx hxS ↦ ?_, 1,
    oddNatSubmonoid.one_mem, fun a b hab ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_span_singleton] at hx
    rw [SetLike.mem_coe, mem_oddNatSubmonoid_iff] at hxS
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨m, hm⟩ := hxS
    omega
  · rw [mem_span_singleton] at hab
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hab with ha | hb
    · exact Or.inl (mem_span_singleton.mpr (dvd_mul_of_dvd_right ha 1))
    · exact Or.inr (mem_span_singleton.mpr (dvd_mul_of_dvd_right hb 1))

/-- In `(ℕ, +, ·)`, `evenGeFourIdeal` is not subtractive (`2 + 4 = 6` and `4` belong to
`evenGeFourIdeal`, while `2` does not). -/
theorem not_isSubtractive_evenGeFourIdeal : ¬ evenGeFourIdeal.IsSubtractive := by
  intro h
  have h2 : (2 : ℕ) ∈ evenGeFourIdeal := h.mem_of_add_mem
    (mem_evenGeFourIdeal_iff.mpr (Or.inr ⟨⟨3, by norm_num⟩, by norm_num⟩) :
      (2 + 4 : ℕ) ∈ evenGeFourIdeal)
    (mem_evenGeFourIdeal_iff.mpr (Or.inr ⟨⟨2, by norm_num⟩, by norm_num⟩))
  rw [mem_evenGeFourIdeal_iff] at h2
  omega

/-- In `(ℕ, +, ·)`, `evenGeFourIdeal` is not primary (`2 * 3 = 6 ∈ evenGeFourIdeal`, while
`2 ∉ evenGeFourIdeal` and `3 ∉ evenGeFourIdeal.radical`). -/
theorem not_isPrimary_evenGeFourIdeal : ¬ evenGeFourIdeal.IsPrimary := by
  intro h
  have hmul : (2 * 3 : ℕ) ∈ evenGeFourIdeal :=
    mem_evenGeFourIdeal_iff.mpr (Or.inr ⟨⟨3, by norm_num⟩, by norm_num⟩)
  rcases (isPrimary_iff.mp h).2 hmul with h2 | h3
  · rw [mem_evenGeFourIdeal_iff] at h2; omega
  · rw [evenGeFourIdeal_radical, mem_span_singleton] at h3
    obtain ⟨k, hk⟩ := h3
    omega

/-- In `(ℕ, +, ·)`, `evenGeFourIdeal` is `oddNatSubmonoid`-primary (despite not being primary or
`oddNatSubmonoid`-`k`-primary). -/
theorem isSPrimary_evenGeFourIdeal_oddNatSubmonoid :
    IsSPrimary evenGeFourIdeal oddNatSubmonoid := by
  refine ⟨Set.disjoint_left.mpr fun x hx hxS ↦ ?_, 3, ⟨1, by norm_num⟩, fun a b hab ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_evenGeFourIdeal_iff] at hx
    rw [SetLike.mem_coe, mem_oddNatSubmonoid_iff] at hxS
    rcases hxS with ⟨m, rfl⟩
    rcases hx with h0 | ⟨⟨k, hk⟩, _⟩ <;> omega
  · rw [mem_evenGeFourIdeal_iff] at hab
    have h2ab : 2 ∣ a * b := by
      rcases hab with h0 | ⟨h2, _⟩
      · exact h0 ▸ dvd_zero 2
      · exact h2
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2ab with h2a | h2b
    · refine Or.inl (mem_evenGeFourIdeal_iff.mpr ?_)
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact Or.inl rfl
      · exact Or.inr ⟨dvd_mul_of_dvd_right h2a 3, by omega⟩
    · refine Or.inr ?_
      rw [evenGeFourIdeal_radical, mem_span_singleton]
      exact dvd_mul_of_dvd_right h2b 3

/-- In `(ℕ, +, ·)`, `evenGeFourIdeal` is not `oddNatSubmonoid`-`k`-primary, witnessing that the
conclusion of Proposition 3.8 (`main.tex:674–676`) fails on `ℕ`. -/
theorem not_isSKPrimary_evenGeFourIdeal_oddNatSubmonoid :
    ¬ IsSKPrimary evenGeFourIdeal oddNatSubmonoid :=
  fun h ↦ not_isSubtractive_evenGeFourIdeal h.isSubtractive

/-- Non-degenerate positive witness on the non-ring PISD `GcdNat`: for `S = Submonoid.powers ⟨3⟩`,
`A = span {⟨3 * 5 ^ 2⟩}` is nonzero `S`-primary with `S`-maximal radical and maximal `S`-radical,
and `Q = span {⟨25⟩}` is primary, disjoint from `S`, with `S`-`k`-prime radical `span {⟨5⟩}`,
hence `S`-`k`-primary. -/
theorem isSPrimary_gcdNat_witness :
    let S : Submonoid GcdNat := Submonoid.powers (⟨3⟩ : GcdNat)
    let A : Ideal GcdNat := span {(⟨3 * 5 ^ 2⟩ : GcdNat)}
    let Q : Ideal GcdNat := span {(⟨25⟩ : GcdNat)}
    A ≠ ⊥ ∧ IsSPrimary A S ∧ IsSMaximal A.radical S ∧ (sRadical S A).IsMaximal ∧
      IsSKPPrimary Q S (span {(⟨5⟩ : GcdNat)}) := by
  intro S A Q
  have hA0 : A ≠ ⊥ := fun hbot ↦ by
    have hmem : (⟨3 * 5 ^ 2⟩ : GcdNat) ∈ (⊥ : Ideal GcdNat) :=
      hbot ▸ mem_span_singleton_self _
    rw [Submodule.mem_bot] at hmem
    exact absurd (congrArg GcdNat.val hmem) (by decide)
  have hAS : IsSPrimary A S := (isSPrimary_gcdNat_powers_three_iff hA0).mpr
    ⟨5, 1, 2, by decide, by decide, by omega, by congr 2⟩
  have h5_irred : Irreducible (⟨5⟩ : GcdNat) := (GcdNat.irreducible_iff ⟨5⟩).mpr (by decide)
  have hQ_prim : Q.IsPrimary := by
    have hQ_eq : Q = span {((⟨5⟩ : GcdNat) ^ 2)} := by congr 2
    rw [hQ_eq]
    exact isPrimary_span_irreducible_pow h5_irred (by omega)
  have hQ_disj : Disjoint (Q : Set GcdNat) S := by
    refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    rw [SetLike.mem_coe, mem_span_singleton, GcdNat.dvd_iff] at hx
    rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS
    obtain ⟨n, rfl⟩ := hxS
    simp only [GcdNat.pow_val] at hx
    have h53 : 5 ∣ 3 := (by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans ⟨5, by norm_num⟩ hx)
    omega
  have hQ_rad : Q.radical = span {(⟨5⟩ : GcdNat)} := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨n, hn⟩ := mem_radical_iff.mp hx
      rw [mem_span_singleton, GcdNat.dvd_iff, GcdNat.pow_val] at hn
      rw [mem_span_singleton, GcdNat.dvd_iff]
      exact (by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans ⟨5, by norm_num⟩ hn)
    · rw [span_singleton_le_iff_mem]
      exact mem_radical_iff.mpr
        ⟨2, mem_span_singleton.mpr (by rw [GcdNat.dvd_iff, GcdNat.pow_val]; decide)⟩
  have h5_sub : (span {(⟨5⟩ : GcdNat)}).IsSubtractive := by
    refine isSubtractive_iff.mpr fun x y hxy _ ↦ ?_
    rw [mem_span_singleton, GcdNat.dvd_iff] at hxy ⊢
    rw [GcdNat.add_val] at hxy
    exact dvd_trans hxy (Nat.gcd_dvd_left x.val y.val)
  have h5_disj : Disjoint (span {(⟨5⟩ : GcdNat)} : Set GcdNat) S := by
    refine Set.disjoint_left.mpr fun x hx hxS ↦ ?_
    rw [SetLike.mem_coe, mem_span_singleton, GcdNat.dvd_iff] at hx
    rw [SetLike.mem_coe, Submonoid.mem_powers_iff] at hxS
    obtain ⟨n, rfl⟩ := hxS
    simp only [GcdNat.pow_val] at hx
    have h53 : 5 ∣ 3 := (by decide : Nat.Prime 5).dvd_of_dvd_pow hx
    omega
  have h5_prime : (span {(⟨5⟩ : GcdNat)}).IsPrime :=
    (span_singleton_prime (by decide)).mpr (Irreducible.prime_of_pisd h5_irred)
  have hP5 : IsSKPrime Q.radical S :=
    ⟨hQ_rad ▸ h5_sub, IsPrime.isSPrime (hQ_rad ▸ h5_prime) (hQ_rad ▸ h5_disj)⟩
  exact ⟨hA0, hAS, hAS.isSMaximal_radical_pisd hA0, hAS.isMaximal_sRadical_pisd hA0,
    hQ_rad ▸ IsPrimary.isSKPPrimary_of_isSKPrime_radical_pisd hQ_prim hQ_disj hP5⟩

end SKPrimaryPISD

end Papers.arxiv_2512_24800
