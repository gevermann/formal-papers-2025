module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Fernández Rúa, Elías
   Fernández-Combarro Álvarez, "A semifield of order 128 and fractional dimension $\frac{7}{3}$
   relative to one of its subsemifields", arXiv:2504.03033 (v1),
   https://arxiv.org/abs/2504.03033v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Division
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.StdBasis

/-!
# Finite Semifields, Subsemifields, and Standard Bases of Matrices

This module formalizes the foundational definitions and Proposition 1 (`\label{matrices}`,
citing Hentzel and Rúa 2007, Proposition 3) of Rúa and Combarro (`arXiv:2504.03033v1`),
relating finite unital semifields of prime-power order to cubical arrays (3-cubes) and standard
bases of invertible matrices over the prime field.

## Main declarations

- `Papers.arxiv_2504_03033.IsProperSemifield`: predicate stating that a unital nonassociative
  division ring fails associativity.
- `Papers.arxiv_2504_03033.Subsemifield`: a unital subring of a unital nonassociative division
  ring that is itself a unital nonassociative division ring under the restricted operations.
- `Papers.arxiv_2504_03033.relativeDim` and `Papers.arxiv_2504_03033.IsFractionalDim`:
  rational relative dimension `n / m` of a semifield of order `p ^ n` over a subsemifield of order
  `p ^ m`, and non-integrality thereof.
- `Papers.arxiv_2504_03033.IsStandardBasis`: standard basis of `7 × 7` matrices over `ZMod 2`.
- `Papers.arxiv_2504_03033.exists_standardBasis_of_card_eq`: existence of a standard basis of
  invertible matrices representing left multiplication on any finite semifield of order `2 ^ 7`.
- `Papers.arxiv_2504_03033.SemifieldOfMatrices`: construction of a finite semifield of order
  `2 ^ 7` from any standard basis of `7 × 7` matrices over `ZMod 2`.

## Source correspondence

- Section 1 (`main.tex`, lines 26–33): finite semifields, subsemifields, relative dimension `n / m`,
  proper semifields, and integer-dimension property for finite fields.
- Section 2, Proposition 1 (`\label{matrices}`, `main.tex`, lines 35–56): cubical arrays and
  standard bases of `7 × 7` matrices over `𝔽₂` for semifields of order `2 ^ 7`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2504_03033

open scoped BigOperators

public section

section Definitions

/-- A unital nonassociative division ring `S` is a *proper semifield* if its multiplication is
not associative. -/
@[expose]
def IsProperSemifield (S : Type*) [NonAssocRing S] : Prop :=
  NonAssocRing.IsDivisionRing S ∧ ¬ ∀ a b c : S, (a * b) * c = a * (b * c)

/-- A *subsemifield* `T` of a unital nonassociative division ring `S` is a subset containing `0`
and `1`, closed under addition, negation, and multiplication, such that `T` with the induced
operations is itself a unital nonassociative division ring. -/
structure Subsemifield (S : Type*) [NonAssocRing S] [NonAssocRing.IsDivisionRing S] where
  /-- The underlying carrier set of the subsemifield. -/
  carrier : Set S
  /-- The subsemifield contains `0`. -/
  zero_mem' : (0 : S) ∈ carrier
  /-- The subsemifield contains `1`. -/
  one_mem' : (1 : S) ∈ carrier
  /-- The subsemifield is closed under addition. -/
  add_mem' : ∀ {a b : S}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- The subsemifield is closed under negation. -/
  neg_mem' : ∀ {a : S}, a ∈ carrier → -a ∈ carrier
  /-- The subsemifield is closed under multiplication. -/
  mul_mem' : ∀ {a b : S}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Left multiplication by any nonzero element of `T` is surjective onto `T`. -/
  surj_mul_left' : ∀ {a b : S}, a ∈ carrier → a ≠ 0 → b ∈ carrier →
    ∃ x ∈ carrier, a * x = b
  /-- Right multiplication by any nonzero element of `T` is surjective onto `T`. -/
  surj_mul_right' : ∀ {a b : S}, a ∈ carrier → a ≠ 0 → b ∈ carrier →
    ∃ x ∈ carrier, x * a = b

attribute [ext] Subsemifield

namespace Subsemifield

variable {S : Type*} [NonAssocRing S] [NonAssocRing.IsDivisionRing S]

instance : SetLike (Subsemifield S) S where
  coe T := T.carrier
  coe_injective p q h := by cases p; cases q; congr

@[simp]
theorem mem_carrier {T : Subsemifield S} {x : S} : x ∈ T.carrier ↔ x ∈ T := Iff.rfl

theorem zero_mem (T : Subsemifield S) : (0 : S) ∈ T := T.zero_mem'

theorem one_mem (T : Subsemifield S) : (1 : S) ∈ T := T.one_mem'

theorem add_mem (T : Subsemifield S) {a b : S} (ha : a ∈ T) (hb : b ∈ T) : a + b ∈ T :=
  T.add_mem' ha hb

theorem neg_mem (T : Subsemifield S) {a : S} (ha : a ∈ T) : -a ∈ T :=
  T.neg_mem' ha

theorem sub_mem (T : Subsemifield S) {a b : S} (ha : a ∈ T) (hb : b ∈ T) : a - b ∈ T := by
  rw [sub_eq_add_neg]
  exact T.add_mem ha (T.neg_mem hb)

theorem mul_mem (T : Subsemifield S) {a b : S} (ha : a ∈ T) (hb : b ∈ T) : a * b ∈ T :=
  T.mul_mem' ha hb

instance instNonAssocRing (T : Subsemifield S) : NonAssocRing T where
  add a b := ⟨a.1 + b.1, T.add_mem a.2 b.2⟩
  zero := ⟨0, T.zero_mem⟩
  neg a := ⟨-a.1, T.neg_mem a.2⟩
  sub a b := ⟨a.1 - b.1, T.sub_mem a.2 b.2⟩
  nsmul n a := ⟨n • a.1, by
    induction n with
    | zero => simpa using T.zero_mem
    | succ k ih =>
      rw [succ_nsmul]
      exact T.add_mem ih a.2⟩
  zsmul z a := ⟨z • a.1, by
    cases z with
    | ofNat n =>
      simpa using (show n • a.1 ∈ T by
        induction n with
        | zero => simpa using T.zero_mem
        | succ k ih =>
          rw [succ_nsmul]
          exact T.add_mem ih a.2)
    | negSucc n =>
      rw [negSucc_zsmul]
      exact T.neg_mem (by
        induction n + 1 with
        | zero => simpa using T.zero_mem
        | succ k ih =>
          rw [succ_nsmul]
          exact T.add_mem ih a.2)⟩
  mul a b := ⟨a.1 * b.1, T.mul_mem a.2 b.2⟩
  one := ⟨1, T.one_mem⟩
  natCast n := ⟨(n : S), by
    induction n with
    | zero => simpa using T.zero_mem
    | succ k ih =>
      rw [Nat.cast_succ]
      exact T.add_mem ih T.one_mem⟩
  intCast z := ⟨(z : S), by
    cases z with
    | ofNat n =>
      simpa using (show ((n : ℕ) : S) ∈ T by
        induction n with
        | zero => simpa using T.zero_mem
        | succ k ih =>
          rw [Nat.cast_succ]
          exact T.add_mem ih T.one_mem)
    | negSucc n =>
      rw [Int.cast_negSucc]
      exact T.neg_mem (by
        induction n + 1 with
        | zero => simpa using T.zero_mem
        | succ k ih =>
          rw [Nat.cast_succ]
          exact T.add_mem ih T.one_mem)⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul_zero a := Subtype.ext (zero_nsmul a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  zsmul_zero' a := Subtype.ext (zero_zsmul a.1)
  zsmul_succ' n a := Subtype.ext (by
    change (Int.ofNat n.succ) • a.1 = (Int.ofNat n) • a.1 + a.1
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n a := Subtype.ext (by
    change (Int.negSucc n) • a.1 = -((Int.ofNat n.succ) • a.1)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  left_distrib a b c := Subtype.ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (right_distrib a.1 b.1 c.1)
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  natCast_zero := Subtype.ext Nat.cast_zero
  natCast_succ n := Subtype.ext (Nat.cast_succ n)
  intCast_ofNat n := Subtype.ext (Int.cast_natCast n)
  intCast_negSucc n := Subtype.ext (Int.cast_negSucc n)

instance instIsDivisionRing (T : Subsemifield S) : NonAssocRing.IsDivisionRing T where
  exists_pair_ne := ⟨⟨0, T.zero_mem⟩, ⟨1, T.one_mem⟩, fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩
  bijective_mul_left a ha := by
    have ha0 : a.1 ≠ 0 := fun h ↦ ha (Subtype.ext h)
    refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
    · have h1 : a.1 * x.1 = a.1 * y.1 := congrArg Subtype.val hxy
      exact Subtype.ext ((NonAssocRing.IsLeftDivisionRing.bijective_mul_left a.1 ha0).1 h1)
    · obtain ⟨x, hxT, hx⟩ := T.surj_mul_left' a.2 ha0 b.2
      exact ⟨⟨x, hxT⟩, Subtype.ext hx⟩
  bijective_mul_right a ha := by
    have ha0 : a.1 ≠ 0 := fun h ↦ ha (Subtype.ext h)
    refine ⟨fun x y hxy ↦ ?_, fun b ↦ ?_⟩
    · have h1 : x.1 * a.1 = y.1 * a.1 := congrArg Subtype.val hxy
      exact Subtype.ext ((NonAssocRing.IsRightDivisionRing.bijective_mul_right a.1 ha0).1 h1)
    · obtain ⟨x, hxT, hx⟩ := T.surj_mul_right' a.2 ha0 b.2
      exact ⟨⟨x, hxT⟩, Subtype.ext hx⟩

/-- Construct a `Subsemifield S` from a finite subset closed under `0, 1, +, -, *` (surjectivity
of left and right multiplication holds automatically on finite subsets without zero divisors). -/
@[expose]
def ofFinite
    (carrier : Set S) (hfin : carrier.Finite)
    (h0 : (0 : S) ∈ carrier) (h1 : (1 : S) ∈ carrier)
    (hadd : ∀ {a b : S}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier)
    (hneg : ∀ {a : S}, a ∈ carrier → -a ∈ carrier)
    (hmul : ∀ {a b : S}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier) :
    Subsemifield S where
  carrier := carrier
  zero_mem' := h0
  one_mem' := h1
  add_mem' := hadd
  neg_mem' := hneg
  mul_mem' := hmul
  surj_mul_left' {a b} ha ha0 hb := by
    have : Fintype carrier := hfin.fintype
    let f : carrier → carrier := fun x ↦ ⟨a * x.1, hmul ha x.2⟩
    have hinj : Function.Injective f := fun x y hxy ↦ by
      have h1 : a * x.1 = a * y.1 := congrArg Subtype.val hxy
      exact Subtype.ext ((NonAssocRing.IsLeftDivisionRing.bijective_mul_left a ha0).1 h1)
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨b, hb⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  surj_mul_right' {a b} ha ha0 hb := by
    have : Fintype carrier := hfin.fintype
    let f : carrier → carrier := fun x ↦ ⟨x.1 * a, hmul x.2 ha⟩
    have hinj : Function.Injective f := fun x y hxy ↦ by
      have h1 : x.1 * a = y.1 * a := congrArg Subtype.val hxy
      exact Subtype.ext ((NonAssocRing.IsRightDivisionRing.bijective_mul_right a ha0).1 h1)
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.mp hinj) ⟨b, hb⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩

@[simp]
theorem ofFinite_carrier
    (carrier : Set S) (hfin : carrier.Finite)
    (h0 : (0 : S) ∈ carrier) (h1 : (1 : S) ∈ carrier)
    (hadd : ∀ {a b : S}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier)
    (hneg : ∀ {a : S}, a ∈ carrier → -a ∈ carrier)
    (hmul : ∀ {a b : S}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier) :
    (ofFinite carrier hfin h0 h1 hadd hneg hmul).carrier = carrier := by
  simp [ofFinite]

end Subsemifield

/-- The rational *relative dimension* `n / m` of a semifield `S` of order `p ^ n` with respect to
a subsemifield `T` of order `p ^ m` (Section 1, `main.tex` line 28). -/
@[expose]
def relativeDim (n m : ℕ) : ℚ :=
  (n : ℚ) / (m : ℚ)

/-- A relative dimension `n / m` (`m ≠ 0`) is *fractional* when it is not an integer. -/
def IsFractionalDim (n m : ℕ) : Prop :=
  m ≠ 0 ∧ relativeDim n m ∉ Set.range (Int.cast : ℤ → ℚ)

theorem isFractionalDim_iff_not_dvd {n m : ℕ} (hm : m ≠ 0) :
    IsFractionalDim n m ↔ ¬ m ∣ n := by
  refine ⟨fun ⟨_, hnotint⟩ hdvd ↦ ?_, fun hndvd ↦ ⟨hm, ?_⟩⟩
  · obtain ⟨k, rfl⟩ := hdvd
    apply hnotint
    refine ⟨(k : ℤ), ?_⟩
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp [relativeDim, mul_div_cancel_left₀ _ hm0]
  · rintro ⟨z, hz⟩
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hmul : (n : ℚ) = (z : ℚ) * (m : ℚ) := by
      have h1 := congrArg (· * (m : ℚ)) hz
      dsimp only [relativeDim] at h1
      rw [div_mul_cancel₀ _ hm0] at h1
      exact h1.symm
    have hz_nonneg : (0 : ℤ) ≤ z := by
      have hnonneg : (0 : ℚ) ≤ (z : ℚ) * (m : ℚ) := by
        rw [← hmul]
        exact Nat.cast_nonneg n
      have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hz0 : (0 : ℚ) ≤ (z : ℚ) := nonneg_of_mul_nonneg_left hnonneg hmpos
      exact_mod_cast hz0
    lift z to ℕ using hz_nonneg
    have hnat : n = z * m := by exact_mod_cast hmul
    exact hndvd ⟨z, by linarith⟩

private lemma finrank_dvd_of_card_pow
    {S T : Type*} [Field S] [Finite S] [Field T] [Finite T] [Algebra T S]
    {p n m : ℕ} [hp : Fact p.Prime] [CharP S p] [CharP T p]
    (hS : Nat.card S = p ^ n) (hT : Nat.card T = p ^ m) :
    m ∣ n := by
  let _ : Algebra (ZMod p) S := ZMod.algebra S p
  let _ : Algebra (ZMod p) T := ZMod.algebra T p
  have : IsScalarTower (ZMod p) T S := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hfinS : Module.finrank (ZMod p) S = n := by
    have h1 := FiniteField.pow_finrank_eq_natCard p S
    rw [hS] at h1
    exact Nat.pow_right_injective hp.out.one_lt h1
  have hfinT : Module.finrank (ZMod p) T = m := by
    have h1 := FiniteField.pow_finrank_eq_natCard p T
    rw [hT] at h1
    exact Nat.pow_right_injective hp.out.one_lt h1
  have hmul := Module.finrank_mul_finrank (ZMod p) T S
  rw [hfinT, hfinS] at hmul
  exact ⟨Module.finrank T S, hmul.symm⟩

/-- **Finite-field contrast (Section 1, `main.tex` line 28)**: when `S` is a finite field of order
`p ^ n` and `T` is a subfield of `S` of order `p ^ m`, the dimension `n / m` is always an integer
(`m ∣ n`). -/
theorem finiteField_subfield_relativeDim_not_fractional
    {S T : Type*} [Field S] [Finite S] [Field T] [Finite T] [Algebra T S]
    {p n m : ℕ} [hp : Fact p.Prime] (hm : m ≠ 0)
    (hS : Nat.card S = p ^ n) (hT : Nat.card T = p ^ m) :
    ¬ IsFractionalDim n m := by
  rw [isFractionalDim_iff_not_dvd hm, not_not]
  have : Fintype S := Fintype.ofFinite S
  have : Fintype T := Fintype.ofFinite T
  obtain ⟨q, hcharS, k, hq_prime, hcardS_q⟩ := FiniteField.card' S
  have hpq : p = q := by
    have heq : p ^ n = q ^ (k : ℕ) := by
      rw [← hS, Nat.card_eq_fintype_card, hcardS_q]
    have hdvd : p ∣ q ^ (k : ℕ) := heq ▸ dvd_pow_self p (by
      intro hn
      subst hn
      rw [pow_zero] at heq
      have h1 : 1 < q ^ (k : ℕ) := one_lt_pow₀ hq_prime.one_lt k.ne_zero
      omega)
    exact (hq_prime.dvd_iff_eq hp.out.ne_one).mp (hp.out.prime.dvd_of_dvd_pow hdvd) |>.symm
  subst hpq
  have hcharT : CharP T p := ⟨fun k ↦ by
    rw [← (algebraMap T S).injective.eq_iff, map_natCast, map_zero]
    exact @CharP.cast_eq_zero_iff S _ p hcharS k⟩
  exact @finrank_dvd_of_card_pow S T _ _ _ _ _ p n m hp hcharS hcharT hS hT

end Definitions

section PrimePowerSemifield

/-- In any finite unital semifield `S` of order `p ^ n` (`p` prime, `n ≠ 0`), `(p : S) = 0`. -/
theorem natCast_prime_eq_zero_of_card_eq_pow
    {S : Type*} [NonAssocRing S] [NonAssocRing.IsDivisionRing S] [Finite S]
    {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hcard : Nat.card S = p ^ n) :
    (p : S) = 0 := by
  by_contra hp0
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype S := Fintype.ofFinite S
  have hmul_nsmul : ∀ (k : ℕ) (x : S), (k : S) * x = k • x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, right_distrib, one_mul, ih, succ_nsmul]
  have hinj : Function.Injective (fun x : S ↦ p • x) := by
    have hfun : (fun x : S ↦ p • x) = (fun x : S ↦ (p : S) * x) := by
      ext x; exact (hmul_nsmul p x).symm
    rw [hfun]
    exact (NonAssocRing.IsLeftDivisionRing.bijective_mul_left (p : S) hp0).1
  have hdvd : p ∣ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, hcard]
    exact dvd_pow_self p hn
  obtain ⟨x, hx_ord⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  have hpx0 : addOrderOf x • x = 0 := addOrderOf_nsmul_eq_zero x
  rw [hx_ord] at hpx0
  have hx0 : x = 0 := hinj (by simpa using hpx0)
  rw [hx0, addOrderOf_zero] at hx_ord
  exact hp.ne_one hx_ord.symm

/-- Canonical `CharP S p` instance on a finite unital semifield of order `p ^ n` (`p` prime,
`n ≠ 0`). -/
theorem charP_of_card_eq_pow
    {S : Type*} [NonAssocRing S] [NonAssocRing.IsDivisionRing S] [Finite S]
    {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hcard : Nat.card S = p ^ n) :
    CharP S p := by
  have hp0 := natCast_prime_eq_zero_of_card_eq_pow hp hn hcard
  refine ⟨fun k ↦ ?_⟩
  constructor
  · intro hk
    by_contra hndvd
    have hcop : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    have hbez := Nat.gcd_eq_gcd_ab k p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have h1 : (1 : S) = 0 := by
      have hcast := congrArg (Int.cast (R := S)) hbez
      push_cast at hcast
      rw [hk, hp0, zero_mul, zero_mul, add_zero] at hcast
      exact hcast
    exact one_ne_zero h1
  · rintro ⟨m, rfl⟩
    rw [Nat.cast_mul, hp0, zero_mul]

private lemma nsmul_mod_eq_of_charP
    {S : Type*} [NonAssocRing S] {p : ℕ} [CharP S p] (k : ℕ) (x : S) :
    (k % p) • x = k • x := by
  have hp_nsmul : ∀ y : S, p • y = 0 := by
    intro y
    have h : (p : S) * y = p • y := by
      induction p with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, right_distrib, one_mul, ih, succ_nsmul]
    rw [← h, CharP.cast_eq_zero S p, zero_mul]
  have hdiv : k % p + p * (k / p) = k := Nat.mod_add_div k p
  conv_rhs =>
    rw [← hdiv, add_nsmul, mul_nsmul, hp_nsmul, nsmul_zero, add_zero]

/-- The `Module (ZMod p) S` structure induced on a `CharP S p` nonassociative ring. -/
@[instance_reducible]
def zmodModuleOfCharP
    (S : Type*) [NonAssocRing S] (p : ℕ) [Fact p.Prime] [CharP S p] :
    Module (ZMod p) S where
  smul c x := c.val • x
  one_smul x := by
    have h1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    change (1 : ZMod p).val • x = x
    rw [h1, one_nsmul]
  mul_smul c d x := by
    change (c * d).val • x = c.val • (d.val • x)
    rw [ZMod.val_mul, nsmul_mod_eq_of_charP, mul_comm c.val d.val, mul_nsmul]
  smul_zero c := nsmul_zero c.val
  smul_add c x y := nsmul_add x y c.val
  add_smul c d x := by
    change (c + d).val • x = c.val • x + d.val • x
    rw [ZMod.val_add, nsmul_mod_eq_of_charP, add_nsmul]
  zero_smul x := by
    change (0 : ZMod p).val • x = 0
    simp

lemma zmod_isScalarTower_left
    {S : Type*} [NonAssocRing S] {p : ℕ} [Fact p.Prime] [CharP S p] :
    let _ := zmodModuleOfCharP S p
    IsScalarTower (ZMod p) S S := by
  let _ := zmodModuleOfCharP S p
  refine ⟨fun c x y ↦ ?_⟩
  change (c.val • x) * y = c.val • (x * y)
  induction c.val with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, right_distrib, ih, succ_nsmul]

lemma zmod_smulCommClass_right
    {S : Type*} [NonAssocRing S] {p : ℕ} [Fact p.Prime] [CharP S p] :
    let _ := zmodModuleOfCharP S p
    SMulCommClass (ZMod p) S S := by
  let _ := zmodModuleOfCharP S p
  refine ⟨fun c x y ↦ ?_⟩
  change c.val • (x * y) = x * (c.val • y)
  induction c.val with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih, succ_nsmul y k, left_distrib]

/-- Existence of an `𝔽_p`-basis of `S` of length `n` whose `0`-th element is `1 : S`, for any
finite unital semifield `S` of order `p ^ n` (`p` prime, `n ≠ 0`). -/
theorem exists_basis_one_first
    (S : Type*) [NonAssocRing S] [NonAssocRing.IsDivisionRing S] [Finite S]
    (p n : ℕ) [hp : Fact p.Prime] (hn : n ≠ 0) (hcard : Nat.card S = p ^ n) :
    have : CharP S p := charP_of_card_eq_pow hp.out hn hcard
    let _ := zmodModuleOfCharP S p
    ∃ b : Module.Basis (Fin n) (ZMod p) S, b ⟨0, Nat.pos_of_ne_zero hn⟩ = 1 := by
  have : CharP S p := charP_of_card_eq_pow hp.out hn hcard
  let _ : Module (ZMod p) S := zmodModuleOfCharP S p
  let idx0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  have hfinrank : Module.finrank (ZMod p) S = n := by
    have h1 := FiniteField.pow_finrank_eq_natCard p S
    rw [hcard] at h1
    exact Nat.pow_right_injective hp.out.one_lt h1
  let b₀ : Module.Basis (Fin n) (ZMod p) S :=
    (Module.finBasis (ZMod p) S).reindex (finCongr hfinrank)
  have h1_ne : (1 : S) ≠ 0 := one_ne_zero
  have hex : ∃ j₀ : Fin n, b₀.repr 1 j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply h1_ne
    apply b₀.repr.injective
    ext j
    simp [hall j]
  obtain ⟨j₀, hj₀⟩ := hex
  let b₁ : Module.Basis (Fin n) (ZMod p) S := b₀.reindex (Equiv.swap idx0 j₀)
  let c : Fin n → ZMod p := fun i ↦ b₁.repr 1 i
  have hc0 : c idx0 ≠ 0 := by
    dsimp only [c, b₁]
    rw [Module.Basis.repr_reindex_apply]
    simp [hj₀]
  have h1_sum : (1 : S) = ∑ i : Fin n, c i • b₁ i := (b₁.sum_repr 1).symm
  let v : Fin n → S := fun i ↦ if i = idx0 then 1 else b₁ i
  have hli : LinearIndependent (ZMod p) v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have h0_split : ∑ i : Fin n, a i • v i = a idx0 • (1 : S) +
        ∑ i ∈ Finset.univ.erase idx0, a i • b₁ i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
      simp only [v, ↓reduceIte]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ idx0 := (Finset.mem_erase.mp hi).1
      simp [hi0]
    rw [h0_split, h1_sum, Finset.smul_sum] at ha
    have h1_split : ∑ i : Fin n, a idx0 • (c i • b₁ i) =
        (a idx0 * c idx0) • b₁ idx0 + ∑ i ∈ Finset.univ.erase idx0, (a idx0 * c i) • b₁ i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
      congr 1
      · rw [smul_smul]
      · refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
    rw [h1_split, add_assoc, ← Finset.sum_add_distrib] at ha
    have hcomb : ∑ i : Fin n,
        (if i = idx0 then a idx0 * c idx0 else a idx0 * c i + a i) • b₁ i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
      simp only [↓reduceIte]
      convert ha using 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi0 : i ≠ idx0 := (Finset.mem_erase.mp hi).1
      simp [hi0, add_smul]
    have hcoeff := Fintype.linearIndependent_iff.mp b₁.linearIndependent _ hcomb
    have ha0 : a idx0 = 0 := by
      have h0eq := hcoeff idx0
      simp only [↓reduceIte] at h0eq
      exact (mul_eq_zero.mp h0eq).resolve_right hc0
    intro i
    by_cases hi : i = idx0
    · subst hi; exact ha0
    · have hieq := hcoeff i
      simp only [hi, ↓reduceIte, ha0, zero_mul, zero_add] at hieq
      exact hieq
  have hsp : ⊤ ≤ Submodule.span (ZMod p) (Set.range v) := by
    rw [← b₁.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = idx0
    · subst hi
      have h1_mem : (1 : S) ∈ Submodule.span (ZMod p) (Set.range v) :=
        Submodule.subset_span ⟨idx0, by simp [v]⟩
      have hsum_mem : ∑ j ∈ Finset.univ.erase idx0, c j • b₁ j ∈
          Submodule.span (ZMod p) (Set.range v) := by
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ ?_
        have hj0 : j ≠ idx0 := (Finset.mem_erase.mp hj).1
        exact Submodule.subset_span ⟨j, by simp [v, hj0]⟩
      have hsub_mem : (1 : S) - ∑ j ∈ Finset.univ.erase idx0, c j • b₁ j ∈
          Submodule.span (ZMod p) (Set.range v) :=
        Submodule.sub_mem _ h1_mem hsum_mem
      have hrel : (1 : S) - ∑ j ∈ Finset.univ.erase idx0, c j • b₁ j = c idx0 • b₁ idx0 := by
        rw [h1_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
        abel
      rw [hrel] at hsub_mem
      have hinv := Submodule.smul_mem _ (c idx0)⁻¹ hsub_mem
      rw [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hinv
      exact hinv
    · exact Submodule.subset_span ⟨i, by simp [v, hi]⟩
  refine ⟨Module.Basis.mk hli hsp, ?_⟩
  rw [Module.Basis.mk_apply]
  dsimp only [v]
  split_ifs with h
  · rfl
  · exact absurd rfl h

end PrimePowerSemifield

section CubicalArrayAndStandardBasis

/-- The *cubical array* (or *3-cube*) `A_{i₁ i₂ i₃}` of a finite semifield `S` with respect to an
`𝔽₂`-basis `b : Module.Basis (Fin 7) (ZMod 2) S` (Section 2, `main.tex` line 37):
`b i₁ * b i₂ = ∑ i₃, cubicalArray b i₁ i₂ i₃ • b i₃`. -/
@[expose]
noncomputable def cubicalArray
    {S : Type*} [NonAssocRing S] [Module (ZMod 2) S]
    (b : Module.Basis (Fin 7) (ZMod 2) S) (i₁ i₂ i₃ : Fin 7) : ZMod 2 :=
  b.repr (b i₁ * b i₂) i₃

@[simp]
theorem cubicalArray_apply
    {S : Type*} [NonAssocRing S] [Module (ZMod 2) S]
    (b : Module.Basis (Fin 7) (ZMod 2) S) (i₁ i₂ i₃ : Fin 7) :
    cubicalArray b i₁ i₂ i₃ = b.repr (b i₁ * b i₂) i₃ := rfl

theorem mul_basis_eq_sum_cubicalArray
    {S : Type*} [NonAssocRing S] [Module (ZMod 2) S]
    (b : Module.Basis (Fin 7) (ZMod 2) S) (i₁ i₂ : Fin 7) :
    b i₁ * b i₂ = ∑ i₃ : Fin 7, cubicalArray b i₁ i₂ i₃ • b i₃ := by
  simp [cubicalArray, b.sum_repr]

/-- Uniqueness of the cubical array (3-cube) representing multiplication in basis `b`
(Section 2, `main.tex` line 36). -/
theorem cubicalArray_unique
    {S : Type*} [NonAssocRing S] [Module (ZMod 2) S]
    (b : Module.Basis (Fin 7) (ZMod 2) S) (C : Fin 7 → Fin 7 → Fin 7 → ZMod 2)
    (hC : ∀ i₁ i₂ : Fin 7, b i₁ * b i₂ = ∑ i₃ : Fin 7, C i₁ i₂ i₃ • b i₃) :
    C = cubicalArray b := by
  ext i₁ i₂ i₃
  have h := congrArg (fun x ↦ b.repr x i₃) (hC i₁ i₂)
  simpa [cubicalArray, map_sum, map_smul, Finsupp.single_apply] using h.symm

/-- The left-multiplication matrix `A_i` of `b i` in basis `b`, whose `(k, j)` entry is
`cubicalArray b i j k` (`main.tex` line 55). -/
@[expose]
noncomputable def leftMulMatOfBasis
    {S : Type*} [NonAssocRing S] [Module (ZMod 2) S]
    (b : Module.Basis (Fin 7) (ZMod 2) S) (i : Fin 7) :
    Matrix (Fin 7) (Fin 7) (ZMod 2) :=
  Matrix.of fun k j ↦ cubicalArray b i j k

@[simp]
theorem leftMulMatOfBasis_apply
    {S : Type*} [NonAssocRing S] [Module (ZMod 2) S]
    (b : Module.Basis (Fin 7) (ZMod 2) S) (i k j : Fin 7) :
    leftMulMatOfBasis b i k j = cubicalArray b i j k := rfl

/-- A 7-tuple of `7 × 7` matrices `(A_1, ..., A_7)` over `𝔽₂` is a *standard basis*
(Proposition 1, `main.tex` lines 41–54) if:
1. `A 0 = 1` (`A_1` is the identity matrix);
2. Every nontrivial linear combination `∑ i, λ i • A i` (`λ ≠ 0`) is invertible (`IsUnit`);
3. For every `i`, the first column of `A i` is the standard basis vector `e_i`. -/
structure IsStandardBasis (A : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 2)) : Prop where
  /-- `A_1` is the `7 × 7` identity matrix. -/
  first_eq_one : A 0 = 1
  /-- Every nonzero `𝔽₂`-linear combination of `A_1, ..., A_7` is invertible. -/
  isUnit_linearComb : ∀ lam : Fin 7 → ZMod 2, lam ≠ 0 → IsUnit (∑ i : Fin 7, lam i • A i)
  /-- The first column of `A_i` is the `i`-th standard basis vector `e_i`. -/
  first_col : ∀ i k : Fin 7, A i k 0 = if k = i then 1 else 0

theorem IsStandardBasis.isUnit_apply
    {A : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 2)} (hA : IsStandardBasis A) (i : Fin 7) :
    IsUnit (A i) := by
  have hne : (Pi.single i (1 : ZMod 2) : Fin 7 → ZMod 2) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  have h := hA.isUnit_linearComb (Pi.single i 1) hne
  simpa using h

/-- **Proposition 1 (`\label{matrices}`, Hentzel and Rúa 2007, Proposition 3)**:
For any finite unital semifield `S` of order `2 ^ 7`, there exists an `𝔽₂`-basis `b` of `S` with
`b 0 = 1` whose left-multiplication matrices `A_i` (`(A_i)_{kj} = A_{ijk}`) form a standard basis
of invertible matrices over `𝔽₂`. -/
theorem exists_standardBasis_of_card_eq
    (S : Type*) [NonAssocRing S] [NonAssocRing.IsDivisionRing S] [Finite S]
    (hcard : Nat.card S = 2 ^ 7) :
    have : CharP S 2 := charP_of_card_eq_pow Nat.prime_two (by decide) hcard
    let _ := zmodModuleOfCharP S 2
    ∃ (b : Module.Basis (Fin 7) (ZMod 2) S) (A : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 2)),
      b 0 = 1 ∧
      IsStandardBasis A ∧
      ∀ i j k : Fin 7, A i k j = cubicalArray b i j k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP S 2 := charP_of_card_eq_pow Nat.prime_two (by decide) hcard
  let _ : Module (ZMod 2) S := zmodModuleOfCharP S 2
  have : IsScalarTower (ZMod 2) S S := zmod_isScalarTower_left
  have : SMulCommClass (ZMod 2) S S := zmod_smulCommClass_right
  obtain ⟨b, hb0⟩ := exists_basis_one_first S 2 7 (by decide) hcard
  have hb0' : b 0 = 1 := hb0
  let A : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 2) := leftMulMatOfBasis b
  refine ⟨b, A, hb0', ?_, fun i j k ↦ rfl⟩
  refine
    { first_eq_one := ?_
      isUnit_linearComb := ?_
      first_col := ?_ }
  · ext k j
    simp only [A, leftMulMatOfBasis, Matrix.of_apply, cubicalArray, Matrix.one_apply]
    rw [hb0', one_mul, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp_all
  · intro lam hlam
    let u : S := ∑ i : Fin 7, lam i • b i
    have hu0 : u ≠ 0 := by
      intro hu
      apply hlam
      ext i
      exact Fintype.linearIndependent_iff.mp b.linearIndependent lam hu i
    have hbij := NonAssocRing.IsLeftDivisionRing.bijective_mul_left u hu0
    let L : S →ₗ[ZMod 2] S :=
      { toFun := fun w ↦ u * w
        map_add' := fun x y ↦ left_distrib u x y
        map_smul' := fun c x ↦ mul_smul_comm c u x }
    let eL : S ≃ₗ[ZMod 2] S := LinearEquiv.ofBijective L hbij
    have hmat : ∑ i : Fin 7, lam i • A i = LinearMap.toMatrix b b L := by
      ext k j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A, leftMulMatOfBasis,
        Matrix.of_apply, cubicalArray, LinearMap.toMatrix_apply, L, LinearMap.coe_mk,
        AddHom.coe_mk, u, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
      have hsum_apply : ∀ (s : Finset (Fin 7)) (f : Fin 7 → Fin 7 →₀ ZMod 2),
          (∑ x ∈ s, f x) k = ∑ x ∈ s, f x k := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro f; simp
        | @insert a s ha ih =>
          intro f
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      rw [hsum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Finsupp.coe_smul]
    rw [hmat]
    have hunit_end : IsUnit (L : Module.End (ZMod 2) S) := by
      refine ⟨⟨L, (eL.symm : S →ₗ[ZMod 2] S), ?_, ?_⟩, rfl⟩
      · ext x; exact eL.apply_symm_apply x
      · ext x; exact eL.symm_apply_apply x
    exact RingHom.isUnit_map (LinearMap.toMatrixAlgEquiv b).toRingHom hunit_end
  · intro i k
    simp only [A, leftMulMatOfBasis, Matrix.of_apply, cubicalArray]
    rw [hb0', mul_one, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp_all

/-- Converse of Proposition 1 (`main.tex` line 66): any standard basis `A` of `7 × 7` matrices
over `𝔽₂` endows `Fin 7 → ZMod 2` with a unital nonassociative division ring structure of order
`2 ^ 7 = 128` whose multiplication is `(x * y)_k = ∑ i j, x i * y j * (A i) k j`. -/
structure SemifieldOfMatrices
    (A : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 2)) : Type where
  /-- Coordinate vector in `𝔽₂^7`. -/
  toFun : Fin 7 → ZMod 2

namespace SemifieldOfMatrices

variable {A : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 2)}

/-- Construct an element of `SemifieldOfMatrices A` from a coordinate vector in `Fin 7 → ZMod 2`. -/
@[expose]
def ofFun (x : Fin 7 → ZMod 2) : SemifieldOfMatrices A := ⟨x⟩

@[simp]
theorem ofFun_toFun (x : Fin 7 → ZMod 2) : (ofFun x : SemifieldOfMatrices A).toFun = x := rfl

@[ext]
theorem ext {x y : SemifieldOfMatrices A} (h : ∀ k : Fin 7, x.toFun k = y.toFun k) : x = y := by
  cases x; cases y; congr; exact funext h

instance : Fintype (SemifieldOfMatrices A) :=
  Fintype.ofEquiv (Fin 7 → ZMod 2) ⟨ofFun, toFun, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

instance : DecidableEq (SemifieldOfMatrices A) :=
  fun x y ↦ decidable_of_iff (x.toFun = y.toFun)
    ⟨fun h ↦ by cases x; cases y; congr, congrArg toFun⟩

instance : AddCommGroup (SemifieldOfMatrices A) where
  add x y := ⟨x.toFun + y.toFun⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toFun⟩
  sub x y := ⟨x.toFun - y.toFun⟩
  nsmul n x := ⟨n • x.toFun⟩
  zsmul z x := ⟨z • x.toFun⟩
  add_assoc a b c := congrArg SemifieldOfMatrices.mk (add_assoc a.toFun b.toFun c.toFun)
  zero_add a := congrArg SemifieldOfMatrices.mk (zero_add a.toFun)
  add_zero a := congrArg SemifieldOfMatrices.mk (add_zero a.toFun)
  nsmul_zero a := congrArg SemifieldOfMatrices.mk (zero_nsmul a.toFun)
  nsmul_succ n a := congrArg SemifieldOfMatrices.mk (succ_nsmul a.toFun n)
  sub_eq_add_neg a b := congrArg SemifieldOfMatrices.mk (sub_eq_add_neg a.toFun b.toFun)
  zsmul_zero' a := congrArg SemifieldOfMatrices.mk (zero_zsmul a.toFun)
  zsmul_succ' n a := congrArg SemifieldOfMatrices.mk (by
    change (Int.ofNat n.succ) • a.toFun = (Int.ofNat n) • a.toFun + a.toFun
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, natCast_zsmul, natCast_zsmul, succ_nsmul])
  zsmul_neg' n a := congrArg SemifieldOfMatrices.mk (by
    change (Int.negSucc n) • a.toFun = -((Int.ofNat n.succ) • a.toFun)
    rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
  neg_add_cancel a := congrArg SemifieldOfMatrices.mk (neg_add_cancel a.toFun)
  add_comm a b := congrArg SemifieldOfMatrices.mk (add_comm a.toFun b.toFun)

instance : Module (ZMod 2) (SemifieldOfMatrices A) where
  smul c x := ⟨c • x.toFun⟩
  one_smul x := congrArg SemifieldOfMatrices.mk (one_smul (ZMod 2) x.toFun)
  mul_smul c d x := congrArg SemifieldOfMatrices.mk (mul_smul c d x.toFun)
  smul_zero c := congrArg SemifieldOfMatrices.mk (smul_zero c)
  smul_add c x y := congrArg SemifieldOfMatrices.mk (smul_add c x.toFun y.toFun)
  add_smul c d x := congrArg SemifieldOfMatrices.mk (add_smul c d x.toFun)
  zero_smul x := congrArg SemifieldOfMatrices.mk (zero_smul (ZMod 2) x.toFun)

@[simp]
theorem toFun_zero : (0 : SemifieldOfMatrices A).toFun = 0 := rfl

@[simp]
theorem toFun_add (x y : SemifieldOfMatrices A) : (x + y).toFun = x.toFun + y.toFun := rfl

@[simp]
theorem toFun_neg (x : SemifieldOfMatrices A) : (-x).toFun = -x.toFun := rfl

@[simp]
theorem toFun_sub (x y : SemifieldOfMatrices A) : (x - y).toFun = x.toFun - y.toFun := rfl

@[simp]
theorem toFun_smul (c : ZMod 2) (x : SemifieldOfMatrices A) : (c • x).toFun = c • x.toFun := rfl

/-- The multiplication `(x * y)_k = ∑ i j, x i * y j * (A i) k j` determined by `A`. -/
@[expose]
def mul (A : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 2))
    (x y : SemifieldOfMatrices A) : SemifieldOfMatrices A :=
  ⟨fun k ↦ ∑ i : Fin 7, ∑ j : Fin 7, x.toFun i * y.toFun j * A i k j⟩

/-- The multiplicative identity `e_0 = (1, 0, ..., 0)` corresponding to `a_1 = 1`. -/
@[expose]
def one (A : Fin 7 → Matrix (Fin 7) (Fin 7) (ZMod 2)) : SemifieldOfMatrices A :=
  ⟨Pi.single 0 1⟩

@[simp]
theorem mul_toFun (x y : SemifieldOfMatrices A) (k : Fin 7) :
    (mul A x y).toFun k = ∑ i : Fin 7, ∑ j : Fin 7, x.toFun i * y.toFun j * A i k j := rfl

@[simp]
theorem one_toFun (k : Fin 7) :
    (one A).toFun k = if k = 0 then 1 else 0 := by
  simp [one, Pi.single_apply]

theorem mul_toFun_eq_mulVec (x y : SemifieldOfMatrices A) :
    (mul A x y).toFun = Matrix.mulVec (∑ i : Fin 7, x.toFun i • A i) y.toFun := by
  ext k
  simp only [mul_toFun, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- `NonAssocRing` structure on `SemifieldOfMatrices A` whenever `A` is a standard basis. -/
@[expose, instance_reducible]
def nonAssocRingOfStandardBasis (hA : IsStandardBasis A) :
    NonAssocRing (SemifieldOfMatrices A) where
  toAddCommGroup := instAddCommGroup
  mul := mul A
  one := one A
  natCast n := n • one A
  natCast_zero := zero_nsmul (one A)
  natCast_succ n := succ_nsmul (one A) n
  intCast z := z • one A
  intCast_ofNat n := natCast_zsmul (one A) n
  intCast_negSucc n := negSucc_zsmul (one A) n
  left_distrib x y z := by
    ext k
    change (mul A x (y + z)).toFun k = (mul A x y + mul A x z).toFun k
    simp only [mul_toFun, toFun_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  right_distrib x y z := by
    ext k
    change (mul A (x + y) z).toFun k = (mul A x z + mul A y z).toFun k
    simp only [mul_toFun, toFun_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  zero_mul x := by
    ext k
    change (mul A 0 x).toFun k = 0
    simp [mul_toFun]
  mul_zero x := by
    ext k
    change (mul A x 0).toFun k = 0
    simp [mul_toFun]
  one_mul x := by
    ext k
    change (mul A (one A) x).toFun k = x.toFun k
    rw [mul_toFun_eq_mulVec]
    have hsum : ∑ i : Fin 7, (one A).toFun i • A i = A 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))]
      have hrest : ∑ i ∈ Finset.univ.erase 0, (one A).toFun i • A i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [hi0]
      rw [hrest, add_zero]
      simp
    rw [hsum, hA.first_eq_one, Matrix.one_mulVec]
  mul_one x := by
    ext k
    change (mul A x (one A)).toFun k = x.toFun k
    simp only [mul_toFun, one_toFun]
    have hinner : ∀ i : Fin 7,
        (∑ j : Fin 7, x.toFun i * (if j = 0 then (1 : ZMod 2) else 0) * A i k j) =
          x.toFun i * A i k 0 := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 7))]
      have hrest : ∑ j ∈ Finset.univ.erase 0,
          x.toFun i * (if j = 0 then (1 : ZMod 2) else 0) * A i k j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        simp [hj0]
      rw [hrest, add_zero]
      simp
    simp_rw [hinner, hA.first_col]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrest : ∑ i ∈ Finset.univ.erase k,
        x.toFun i * (if k = i then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : k ≠ i := Ne.symm (Finset.mem_erase.mp hi).1
      simp [hik]
    rw [hrest, add_zero]
    simp

@[simp]
theorem one_of_nonAssocRingOfStandardBasis_toFun (hA : IsStandardBasis A) (k : Fin 7) :
    (@One.one (SemifieldOfMatrices A) (nonAssocRingOfStandardBasis hA).toOne).toFun k =
      if k = 0 then 1 else 0 :=
  one_toFun k

/-- Any standard basis `A` produces a finite unital nonassociative division ring of order
`2 ^ 7 = 128`. -/
theorem isDivisionRing_of_standardBasis (hA : IsStandardBasis A) :
    let _ := nonAssocRingOfStandardBasis hA
    NonAssocRing.IsDivisionRing (SemifieldOfMatrices A) := by
  let _ : NonAssocRing (SemifieldOfMatrices A) := nonAssocRingOfStandardBasis hA
  have : Nontrivial (SemifieldOfMatrices A) :=
    ⟨⟨0, 1, fun h ↦ by
      have h0 := congrArg (fun z : SemifieldOfMatrices A ↦ z.toFun 0) h
      change (0 : ZMod 2) = (one A).toFun 0 at h0
      simp at h0⟩⟩
  have : IsScalarTower (ZMod 2) (SemifieldOfMatrices A) (SemifieldOfMatrices A) :=
    ⟨fun c x y ↦ by
      ext k
      change (mul A (c • x) y).toFun k = (c • mul A x y).toFun k
      simp only [mul_toFun, toFun_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring⟩
  have : SMulCommClass (ZMod 2) (SemifieldOfMatrices A) (SemifieldOfMatrices A) :=
    ⟨fun c x y ↦ by
      ext k
      change (c • mul A x y).toFun k = (mul A x (c • y)).toFun k
      simp only [mul_toFun, toFun_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring⟩
  rw [NonAssocRing.isDivisionRing_iff_noZeroDivisors (F := ZMod 2)]
  refine ⟨fun {x y} hxy ↦ ?_⟩
  by_cases hx : x.toFun = 0
  · exact Or.inl (ext fun k ↦ congrFun hx k)
  · right
    have hunit : IsUnit (∑ i : Fin 7, x.toFun i • A i) := hA.isUnit_linearComb x.toFun hx
    have hinj : Function.Injective (∑ i : Fin 7, x.toFun i • A i).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr hunit
    ext k
    have hmul0 : Matrix.mulVec (∑ i : Fin 7, x.toFun i • A i) y.toFun = 0 := by
      rw [← mul_toFun_eq_mulVec]
      exact congrArg toFun hxy
    exact congrFun (hinj (by simpa using hmul0)) k

theorem card_eq : Nat.card (SemifieldOfMatrices A) = 2 ^ 7 := by
  rw [Nat.card_eq_fintype_card]
  have h : Fintype.card (SemifieldOfMatrices A) = Fintype.card (Fin 7 → ZMod 2) :=
    Fintype.card_of_bijective (f := toFun) (Function.bijective_iff_has_inverse.mpr
      ⟨ofFun, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩)
  rw [h]
  simp

theorem fintype_card_eq : Fintype.card (SemifieldOfMatrices A) = 128 := by
  have h : Fintype.card (SemifieldOfMatrices A) = Fintype.card (Fin 7 → ZMod 2) :=
    Fintype.card_of_bijective (f := toFun) (Function.bijective_iff_has_inverse.mpr
      ⟨ofFun, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩)
  rw [h]
  simp

end SemifieldOfMatrices

end CubicalArrayAndStandardBasis

end

end Papers.arxiv_2504_03033
