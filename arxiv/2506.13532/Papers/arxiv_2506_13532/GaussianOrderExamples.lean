module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Kettinger, "A Generalized Davenport
   Constant of the Second Kind", arXiv:2506.13532, https://arxiv.org/abs/2506.13532. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13532.FiniteElasticity
public import Papers.arxiv_2506_13532.QuadraticDavenport

import PaperLib.GroupTheory.FiniteAbelian.Davenport
import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Kronecker
import PaperLib.NumberTheory.Zsqrtd.ImaginaryOrder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.Global.Orders.Conductor
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.QuadraticOrder.Reduction
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Gaussian Suborders $\mathbb{Z}[pi]$ and Elasticity for $p \equiv 3 \pmod{4}$

Formalization of Example 3.8 of Jared Kettinger, *A Generalized Davenport Constant of the Second
Kind* (`arXiv:2506.13532v4`, `main.tex` lines 841–845):

1. **Units of $\mathbb{Z}[i]$ and $\mathbb{Z}[ni]$**: `card_units_gaussianIntegers` (`4`),
   `gaussian_unit_classification` (`{±1, ±i}`), `card_units_quadraticSuborder_neg_one` (`2`),
   `index_orderUnitRange_quadraticSuborder_neg_one` (`2`), and
   `coe_orderUnitRange_quadraticSuborder_neg_one` (`{1, -1}`).
2. **Explicit order $\mathbb{Z}[19i]$**: `2 + 3i` has norm `13`, is prime in `ℤ[i]`, has
   multiplicative order `360` generating `(𝓞 ℚ(i) ⧸ (19))ˣ`, admits no nonempty
   `ℤ[19i]`-subproduct in `(2 + 3i)^19`, yet satisfies `(2 + 3i)^10 ≡ 5i (mod 19)` so
   `19 * (2 + 3i)^19 = (i * (2 + 3i)^10) * (19 * (2 + 3i)^9 * (-i))` is reducible in `ℤ[19i]`,
   and `γ^10 ∈ i * (ZMod 19)ˣ` for every generator `γ`.
3. **Exact elasticity for primes `p ≡ 3 (mod 4)`**:
   `monoidElasticity_quadraticSuborder_neg_one_of_mod_four_eq_three` proves
   $\rho(\mathbb{Z}[pi]) = (p + 3) / 4$ (and `.toSubalgebra` form), yielding $\rho(\mathbb{Z}[3i]) =
   3 / 2$ at $p = 3$ (affirming Example 2.5).

## Main declarations

* `squarefree_neg_one`, `fact_not_isSquare_neg_one`, `discr_neg_one_eq_neg_four`,
  `classNumber_neg_one_eq_one`, `card_units_gaussianIntegers`, `gaussian_unit_classification`,
  `card_units_quadraticSuborder_neg_one`, `index_orderUnitRange_quadraticSuborder_neg_one`,
  `coe_orderUnitRange_quadraticSuborder_neg_one`.
* `isMaximal_span_natCast_gaussian_of_mod_four_eq_three`,
  `prime_natCast_gaussian_of_mod_four_eq_three`, `norm_two_add_three_mul_i`,
  `prime_two_add_three_mul_i`, `isMaximal_span_nineteen_gaussian`, `prime_nineteen_gaussian`,
  `orderOf_mk_two_add_three_mul_i_mod_nineteen`,
  `not_hasSubsetSubprod_two_add_three_mul_i_nineteen`, `quotient_mk_two_add_three_mul_i_pow_ten`,
  `not_irreducible_nineteen_mul_two_add_three_pow_nineteen`,
  `generator_pow_ten_mem_coset_nineteen`.
* `kroneckerSym_neg_four_of_mod_four_eq_three`,
  `card_pic_quadraticSuborder_neg_one_of_mod_four_eq_three`,
  `elementElasticity_away_conductor_quadraticSuborder_neg_one_lt`,
  `monoidElasticity_quadraticSuborder_neg_one_of_mod_four_eq_three`,
  `monoidElasticity_toSubalgebra_quadraticSuborder_neg_one_of_mod_four_eq_three`,
  `monoidElasticity_quadraticSuborder_neg_one_three`,
  `monoidElasticity_toSubalgebra_quadraticSuborder_neg_one_three`.

## Source correspondence

* `arXiv:2506.13532v4`, Section 3, Example 3.8 (`main.tex` lines 841–845): all declarations above.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_13532

open _root_.NumberField
open TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.NumberFieldOrder
open UniqueFactorizationMonoid (normalizedFactors normalizedFactors_mul normalizedFactors_one
  normalizedFactors_irreducible prime_of_normalized_factor dvd_of_mem_normalizedFactors
  exists_mem_normalizedFactors)
open scoped ENNReal NNReal _root_.NumberField nonZeroDivisors

/-! ### 1. Reduction and factorization helpers -/

section GaussianHelpers

private def quadAlgRingEquivEq {R : Type*} [CommRing R] {a₁ b₁ a₂ b₂ : R}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    QuadraticAlgebra R a₁ b₁ ≃+* QuadraticAlgebra R a₂ b₂ where
  toFun z := ⟨z.re, z.im⟩; invFun w := ⟨w.re, w.im⟩
  left_inv z := by cases z; rfl
  right_inv w := by cases w; rfl
  map_mul' z w := by subst ha hb; ext <;> simp
  map_add' _ _ := by ext <;> rfl

private lemma isMaximal_span_natCast_of_not_isSquare {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] (hd4 : d % 4 ≠ 1) {p : ℕ} (hp : p.Prime)
    (hnsq : ¬ IsSquare (d : ZMod p)) :
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal := by
  let _ : Fact p.Prime := ⟨hp⟩; let _ : Fact (¬ IsSquare (d : ZMod p)) := ⟨hnsq⟩
  let e := _root_.QuadraticAlgebra.ringOfIntegersEquiv hsf hd4
  let eqF : QuadraticAlgebra (ZMod p) (Int.castRingHom (ZMod p) d)
      (Int.castRingHom (ZMod p) 0) ≃+* QuadraticAlgebra (ZMod p) (d : ZMod p) 0 :=
    quadAlgRingEquivEq (by simp) (by simp)
  let φ := eqF.toRingHom.comp (_root_.QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod p)) d 0)
  have hker : RingHom.ker φ = Ideal.span {(p : QuadraticAlgebra ℤ d 0)} := by
    rw [← _root_.QuadraticAlgebra.ker_mapRingHom_intCastRingHom d 0 p]
    ext x; exact map_eq_zero_iff eqF eqF.injective
  have hmap : (Ideal.span {(p : QuadraticAlgebra ℤ d 0)}).map e.symm.toRingHom =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← hmap]
  exact (Ideal.isMaximal_map_iff_of_bijective e.symm.toRingEquiv e.symm.bijective).mpr
    (hker ▸ RingHom.ker_isMaximal_of_surjective φ
      (eqF.surjective.comp (_root_.QuadraticAlgebra.mapRingHom_intCastRingHom_surjective d 0 p)))

private noncomputable def quadModEquiv {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    (hd4 : d % 4 ≠ 1) (p : ℕ) :
    𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
        Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))} ≃+*
      QuadraticAlgebra (ZMod p) (d : ZMod p) 0 :=
  (quotientSpanNatCastQuadraticEquiv d hsf p).trans
    (quadAlgRingEquivEq (by simp [hd4]) (by simp [hd4]))

private lemma quadModEquiv_mk_add_mul {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    (hd4 : d % 4 ≠ 1) (p : ℕ) (a b : ℤ) :
    quadModEquiv hsf hd4 p (Ideal.Quotient.mk _ ((a : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) +
        (b : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)) * quadraticIntGen d hsf)) =
      ⟨(a : ZMod p), (b : ZMod p)⟩ := by
  simp only [quadModEquiv, RingEquiv.trans_apply, quotientSpanNatCastQuadraticEquiv_mk_add_mul]
  rfl

private lemma quadModEquiv_mk_intCast {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    (hd4 : d % 4 ≠ 1) (p : ℕ) (a : ℤ) :
    quadModEquiv hsf hd4 p (Ideal.Quotient.mk _ (a : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))) =
      ⟨(a : ZMod p), 0⟩ := by simp

private lemma quadModEquiv_mk_gen {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    (hd4 : d % 4 ≠ 1) (p : ℕ) :
    quadModEquiv hsf hd4 p (Ideal.Quotient.mk _ (quadraticIntGen d hsf)) = ⟨0, 1⟩ := by
  simpa using quadModEquiv_mk_add_mul hsf hd4 p 0 1

private lemma range_intCast_iff_quadModEquiv_im_eq_zero {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] (hd4 : d % 4 ≠ 1) (p : ℕ)
    (y : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}) :
    y ∈ Set.range (Int.castRingHom _) ↔ (quadModEquiv hsf hd4 p y).im = 0 := by
  let I := Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}
  refine ⟨fun ⟨a, ha⟩ ↦ by
    change (a : 𝓞 _ ⧸ I) = y at ha
    rw [← ha, ← map_intCast (Ideal.Quotient.mk I) a, quadModEquiv_mk_intCast], fun him ↦ ?_⟩
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective (quadModEquiv hsf hd4 p y).re
  refine ⟨a, (quadModEquiv hsf hd4 p).injective ?_⟩
  change quadModEquiv hsf hd4 p (a : 𝓞 _ ⧸ I) = _
  rw [← map_intCast (Ideal.Quotient.mk I) a, quadModEquiv_mk_intCast]
  exact _root_.QuadraticAlgebra.ext ha him.symm

private lemma mem_quadraticSuborder_iff_quadModEquiv_im_eq_zero {d : ℤ} (hsf : Squarefree d)
    [Fact (¬ IsSquare d)] (hd4 : d % 4 ≠ 1) {p : ℕ} [NeZero p]
    {x : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)} :
    x ∈ (quadraticSuborder d p).toRingOfIntegers ↔
      (quadModEquiv hsf hd4 p (Ideal.Quotient.mk _ x)).im = 0 :=
  mem_quadraticSuborder_iff_mk_mem_primeSubring.trans
    (range_intCast_iff_quadModEquiv_im_eq_zero hsf hd4 p _)

private lemma card_units_quot_of_card_sq {d : ℤ} (hsf : Squarefree d) [Fact (¬ IsSquare d)]
    {p : ℕ} [NeZero p] [(Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}).IsMaximal] :
    Nat.card (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})ˣ = p ^ 2 - 1 := by
  classical
  let F := 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
    Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}
  let _ : Field F := Ideal.Quotient.field _
  let _ : Finite F := finite_quotient_span_natCast_ringOfIntegers d p
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
    card_quotient_span_natCast_ringOfIntegers d hsf p]

private lemma prime_lift_quot_unit {d : ℤ} [Fact (¬ IsSquare d)] {p : ℕ}
    (hp_prime : Prime (p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0)))
    (g : (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0) ⧸
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))})ˣ) :
    ∃ γ : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0), Prime γ ∧ Ideal.Quotient.mk _ γ = g.1 := by
  let P := Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))}
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (I := P) g.1
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := P) (g⁻¹).1
  have h1 : Ideal.Quotient.mk P (s * r - 1) = 0 := by
    rw [map_sub, map_one, map_mul, hr, hs, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, sub_self]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h1)
  obtain ⟨γ, hγp, hdvd⟩ := exists_prime_dvd_sub_of_isCoprime_quadratic (r := r) hp_prime
    ⟨s, -t, by linear_combination ht⟩
  exact ⟨γ, hγp, by rw [← hr, Ideal.Quotient.eq]; exact Ideal.mem_span_singleton.mpr hdvd⟩

private lemma normalizedFactors_span_eq_sum {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {x : O.toRingOfIntegers} {L : Multiset O.toRingOfIntegers}
    (hL : IsIrreducibleFactorization x L) :
    normalizedFactors (Ideal.span {(x : 𝓞 K)}) =
      (L.map fun a : O.toRingOfIntegers ↦ normalizedFactors (Ideal.span {(a : 𝓞 K)})).sum := by
  have haux : ∀ s : Multiset O.toRingOfIntegers, (∀ a ∈ s, Irreducible a) →
      normalizedFactors (Ideal.span {(s.prod : 𝓞 K)}) =
        (s.map fun a : O.toRingOfIntegers ↦ normalizedFactors (Ideal.span {(a : 𝓞 K)})).sum :=
    fun s ↦ by
      induction s using Multiset.induction_on with
      | empty => intro _; simp [← Ideal.one_eq_top]
      | cons a s ih =>
        intro hs; have ha := hs a (Multiset.mem_cons_self a s)
        have hs' : ∀ b ∈ s, Irreducible b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
        have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (hs' 0 h0).ne_zero rfl
        rw [Multiset.prod_cons, Subalgebra.coe_mul, ← Ideal.span_singleton_mul_span_singleton,
          normalizedFactors_mul (Ideal.span_singleton_eq_bot.not.mpr (Subtype.coe_ne_coe.mpr
            ha.ne_zero)) (Ideal.span_singleton_eq_bot.not.mpr (Subtype.coe_ne_coe.mpr hs0)),
          ih hs', Multiset.map_cons, Multiset.sum_cons]
  rw [← haux L hL.1]
  exact congrArg normalizedFactors
    (Ideal.span_singleton_eq_span_singleton.mpr (hL.2.symm.map O.toRingOfIntegers.val))

private lemma ideal_normalize_eq {R : Type*} [CommRing R] [IsDedekindDomain R] (I : Ideal R) :
    normalize I = I := by
  rw [normalize_apply, Ideal.isUnit_iff.mp (Units.isUnit _), Ideal.mul_top]

private lemma multiset_sum_count {α : Type*} [DecidableEq α] (P : α) (M : Multiset (Multiset α)) :
    M.sum.count P = (M.map fun m ↦ m.count P).sum := by
  induction M using Multiset.induction_on with | empty => simp | cons m s ih => simp [ih]

private lemma multiset_sum_card {α : Type*} (M : Multiset (Multiset α)) :
    M.sum.card = (M.map Multiset.card).sum := by
  induction M using Multiset.induction_on with | empty => simp | cons m s ih => simp [ih]

private lemma multiset_sum_linear {α : Type*} (f g : α → ℕ) (c d : ℕ) (M : Multiset α) :
    (M.map fun a ↦ c * f a + d * g a).sum = c * (M.map f).sum + d * (M.map g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma sum_count_nf_span {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)
    {x : O.toRingOfIntegers} {L : Multiset O.toRingOfIntegers}
    (hL : IsIrreducibleFactorization x L) (Q : Ideal (𝓞 K)) :
    (L.map fun a : O.toRingOfIntegers ↦
        (normalizedFactors (Ideal.span {(a : 𝓞 K)})).count Q).sum =
      (normalizedFactors (Ideal.span {(x : 𝓞 K)})).count Q := by
  rw [normalizedFactors_span_eq_sum O hL, multiset_sum_count, Multiset.map_map]; rfl

private lemma sum_card_nf_span {K : Type*} [Field K] [NumberField K] (O : NumberFieldOrder K)
    {x : O.toRingOfIntegers} {L : Multiset O.toRingOfIntegers}
    (hL : IsIrreducibleFactorization x L) :
    (L.map fun a : O.toRingOfIntegers ↦
        (normalizedFactors (Ideal.span {(a : 𝓞 K)})).card).sum =
      (normalizedFactors (Ideal.span {(x : 𝓞 K)})).card := by
  rw [normalizedFactors_span_eq_sum O hL, multiset_sum_card, Multiset.map_map]; rfl

private lemma two_mul_card_le_sum_map {α : Type*} (f : α → ℕ) (L : Multiset α)
    (h : ∀ a ∈ L, 2 ≤ f a) : 2 * L.card ≤ (L.map f).sum := by
  rw [← Multiset.card_map f L, mul_comm]
  simpa [smul_eq_mul] using Multiset.card_nsmul_le_sum (s := L.map f) (a := 2)
    fun m hm ↦ by rcases Multiset.mem_map.mp hm with ⟨a, ha, rfl⟩; exact h a ha

private lemma sum_map_le_mul_card {α : Type*} (f : α → ℕ) (C : ℕ) (L : Multiset α)
    (h : ∀ a ∈ L, f a ≤ C) : (L.map f).sum ≤ C * L.card := by
  rw [← Multiset.card_map f L, mul_comm]
  simpa [smul_eq_mul] using Multiset.sum_le_card_nsmul (L.map f) C
    fun m hm ↦ by rcases Multiset.mem_map.mp hm with ⟨a, ha, rfl⟩; exact h a ha

private lemma prime_dvd_multiset_prod_mem {R : Type*} [CommMonoidWithZero R] {P : R}
    (hP : Prime P) {S : Multiset R} (hS : P ∣ S.prod) : ∃ Q ∈ S, P ∣ Q := by
  induction S using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero] at hS; exact absurd (isUnit_of_dvd_one hS) hP.not_isUnit
  | cons Q s ih =>
    rw [Multiset.prod_cons] at hS
    rcases hP.dvd_or_dvd hS with hQ | hs
    · exact ⟨Q, Multiset.mem_cons_self _ _, hQ⟩
    · obtain ⟨Q', hQ', hPQ'⟩ := ih hs; exact ⟨Q', Multiset.mem_cons_of_mem hQ', hPQ'⟩

private lemma irreducible_order_of_irreducible {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {r : 𝓞 K} (hr : Irreducible r) (hmem : r ∈ O.toRingOfIntegers) :
    Irreducible (⟨r, hmem⟩ : O.toRingOfIntegers) :=
  ⟨mt (order_isUnit_coe_iff O _).mpr hr.not_isUnit, fun a b hab ↦
    (hr.isUnit_or_isUnit (congrArg Subtype.val hab)).imp
      (order_isUnit_coe_iff O a).mp (order_isUnit_coe_iff O b).mp⟩

private lemma ennreal_div_le_div {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) (h : d * a ≤ c * b) :
    (a : ℝ≥0∞) / b ≤ (c : ℝ≥0∞) / d := by
  rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hb))
      (Or.inl (ENNReal.natCast_ne_top b)), div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hd))
      (Or.inl (ENNReal.natCast_ne_top d)), mul_comm]
  exact_mod_cast h

end GaussianHelpers

/-! ### 2. Example 3.8(a): Units of `ℤ[i]` and `ℤ[pi]` -/

section Example38Units

/-- `-1 : ℤ` is squarefree. -/
theorem squarefree_neg_one : Squarefree (-1 : ℤ) := squarefree_one.neg

/-- `-1 : ℤ` is not a square in `ℤ`, packaged as `Fact`. -/
theorem fact_not_isSquare_neg_one : Fact (¬ IsSquare (-1 : ℤ)) :=
  fact_not_isSquare_of_lt_zero (by decide)

/-- The discriminant of $\mathbb{Q}(i)$ is `-4`. -/
theorem discr_neg_one_eq_neg_four :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    NumberField.discr (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = -4 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  have h := _root_.QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one squarefree_neg_one
    (by decide)
  norm_num at h; exact h

/-- The Gaussian field $\mathbb{Q}(i)$ has class number `1`. -/
theorem classNumber_neg_one_eq_one :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    NumberField.classNumber (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) = 1 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  exact _root_.QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (d := -1) (by decide)

/-- The Gaussian integers $\mathbb{Z}[i]$ have exactly `4` units. -/
theorem card_units_gaussianIntegers :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    Nat.card (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))ˣ = 4 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  have : IsTotallyComplex (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) :=
    _root_.QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  rw [TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr
    (_root_.QuadraticAlgebra.finrank_eq_two _ _), discr_neg_one_eq_neg_four]; norm_num

/-- Every unit of $\mathbb{Z}[i]$ is one of `1`, `-1`, `i`, or `-i`. -/
theorem gaussian_unit_classification :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    let iK := quadraticIntGen (-1) squarefree_neg_one
    ∀ u : (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))ˣ,
      u = 1 ∨ u = -1 ∨ (u : 𝓞 _) = iK ∨ (u : 𝓞 _) = -iK := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one; intro u
  let e := _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_neg_one (by decide)
  have hiK : e (quadraticIntGen (-1) squarefree_neg_one) = ⟨0, 1⟩ := by
    rw [quadraticIntGen_of_mod_four_ne_one squarefree_neg_one (by decide),
      AlgEquiv.apply_symm_apply]; rfl
  have hnorm : (e (u : 𝓞 _)).norm = 1 :=
    (_root_.QuadraticAlgebra.isUnit_iff_norm_eq_one_of_discr_nonpos (a := (-1 : ℤ)) (b := 0)
      (by norm_num [_root_.QuadraticAlgebra.discr_def]) (e (u : 𝓞 _))).mp
      (u.isUnit.map e.toRingHom)
  rw [_root_.QuadraticAlgebra.norm_def] at hnorm
  have hsq : (e (u : 𝓞 _)).re ^ 2 + (e (u : 𝓞 _)).im ^ 2 = 1 := by linear_combination hnorm
  have h1 : -1 ≤ (e (u : 𝓞 _)).re := by nlinarith [sq_nonneg ((e (u : 𝓞 _)).re + 1)]
  have h2 : (e (u : 𝓞 _)).re ≤ 1 := by nlinarith [sq_nonneg ((e (u : 𝓞 _)).re - 1)]
  have h3 : -1 ≤ (e (u : 𝓞 _)).im := by nlinarith [sq_nonneg ((e (u : 𝓞 _)).im + 1)]
  have h4 : (e (u : 𝓞 _)).im ≤ 1 := by nlinarith [sq_nonneg ((e (u : 𝓞 _)).im - 1)]
  interval_cases hr : (e (u : 𝓞 _)).re <;> interval_cases hi : (e (u : 𝓞 _)).im <;>
    norm_num at hsq
  · exact Or.inr (Or.inl (Units.ext (e.injective (by
      rw [Units.val_neg, Units.val_one, map_neg, map_one]
      exact _root_.QuadraticAlgebra.ext (by rw [hr]; decide) (by rw [hi]; decide)))))
  · exact Or.inr (Or.inr (Or.inr (e.injective (by
      rw [map_neg, hiK]
      exact _root_.QuadraticAlgebra.ext (by rw [hr]; decide) (by rw [hi]; decide)))))
  · exact Or.inr (Or.inr (Or.inl (e.injective (by
      rw [hiK]; exact _root_.QuadraticAlgebra.ext (by rw [hr]) (by rw [hi])))))
  · exact Or.inl (Units.ext (e.injective (by
      rw [Units.val_one, map_one]
      exact _root_.QuadraticAlgebra.ext (by rw [hr]; decide) (by rw [hi]; decide))))

/-- For every `n > 1` (in particular any odd prime `p`), $\mathbb{Z}[ni]$ has exactly `2` units.
-/
theorem card_units_quadraticSuborder_neg_one {n : ℕ} [NeZero n] (hn : 1 < n) :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    Nat.card (quadraticSuborder (-1) n).toRingOfIntegersˣ = 2 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  have : IsTotallyComplex (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) :=
    _root_.QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  exact card_units_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) hn

/-- For every `n > 1`, the unit index $[\mathbb{Z}[i]^\times : \mathbb{Z}[ni]^\times]$ equals `2`.
-/
theorem index_orderUnitRange_quadraticSuborder_neg_one {n : ℕ} [NeZero n] (hn : 1 < n) :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    (quadraticSuborder (-1) n).orderUnitRange.index = 2 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  have : IsTotallyComplex (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) :=
    _root_.QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  rw [orderUnitRange_def, index_range_unitsMap_intAddMulOrder
    (_root_.QuadraticAlgebra.finrank_eq_two _ _), discr_neg_one_eq_neg_four]
  have hne : n ≠ 1 := by omega
  simp [hne]

/-- For every `n > 1`, the units of $\mathbb{Z}[ni]$ inside $\mathbb{Z}[i]^\times$ are `{1, -1}`.
-/
theorem coe_orderUnitRange_quadraticSuborder_neg_one {n : ℕ} [NeZero n] (hn : 1 < n) :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    ((quadraticSuborder (-1) n).orderUnitRange :
      Set (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))ˣ) = {1, -1} := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  have : IsTotallyComplex (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) :=
    _root_.QuadraticAlgebra.isTotallyComplex_iff.mpr (by norm_num)
  rw [orderUnitRange_def]
  exact coe_range_unitsMap_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) hn

end Example38Units

/-! ### 3. Example 3.8(b): Explicit `ℤ[19i]` and failure of Lemma 2.1 -/

section Example38Nineteen

/-- For any prime `p` with `p % 4 = 3`, `(p : 𝓞 ℚ(i))` generates a maximal ideal. -/
theorem isMaximal_span_natCast_gaussian_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))}).IsMaximal := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  let _ : Fact p.Prime := ⟨hp⟩
  refine isMaximal_span_natCast_of_not_isSquare squarefree_neg_one (by decide) hp ?_
  simpa using ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)

/-- For any prime `p` with `p % 4 = 3`, `(p : 𝓞 ℚ(i))` is a prime element of `ℤ[i]`. -/
theorem prime_natCast_gaussian_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    Prime (p : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  exact (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mp
    (isMaximal_span_natCast_gaussian_of_mod_four_eq_three hp hp4).isPrime

private lemma zmod19_two_add_three_i_pows :
    let z : QuadraticAlgebra (ZMod 19) ((-1 : ℤ) : ZMod 19) 0 := ⟨2, 3⟩
    z ^ 10 = ⟨0, 5⟩ ∧ z ^ 72 = ⟨2, 4⟩ ∧ z ^ 120 = ⟨11, 0⟩ ∧
      z ^ 180 = ⟨18, 0⟩ ∧ z ^ 360 = 1 := by
  intro z
  have h2 : z ^ 2 = ⟨14, 12⟩ := by ext <;> decide
  have h4 : z ^ 4 = ⟨14, 13⟩ := by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, h2]; ext <;> decide
  have h5 : z ^ 5 = ⟨8, 11⟩ := by rw [show z ^ 5 = z ^ 4 * z by ring, h4]; ext <;> decide
  have h10 : z ^ 10 = ⟨0, 5⟩ := by rw [show z ^ 10 = (z ^ 5) ^ 2 by ring, h5]; ext <;> decide
  have h20 : z ^ 20 = ⟨13, 0⟩ := by rw [show z ^ 20 = (z ^ 10) ^ 2 by ring, h10]; ext <;> decide
  have h60 : z ^ 60 = ⟨12, 0⟩ := by rw [show z ^ 60 = (z ^ 20) ^ 3 by ring, h20]; ext <;> decide
  have h12 : z ^ 12 = ⟨16, 13⟩ := by
    rw [show z ^ 12 = z ^ 10 * z ^ 2 by ring, h10, h2]; ext <;> decide
  have h72 : z ^ 72 = ⟨2, 4⟩ := by
    rw [show z ^ 72 = z ^ 60 * z ^ 12 by ring, h60, h12]; ext <;> decide
  have h120 : z ^ 120 = ⟨11, 0⟩ := by
    rw [show z ^ 120 = (z ^ 60) ^ 2 by ring, h60]; ext <;> decide
  have h180 : z ^ 180 = ⟨18, 0⟩ := by
    rw [show z ^ 180 = z ^ 120 * z ^ 60 by ring, h120, h60]; ext <;> decide
  exact ⟨h10, h72, h120, h180,
    by rw [show z ^ 360 = (z ^ 180) ^ 2 by ring, h180]; ext <;> decide⟩

section Example38NineteenPrivate

local instance instFactNegOne : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
private abbrev K1 := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0

private lemma i_sq_neg_one : (quadraticIntGen (-1) squarefree_neg_one) ^ 2 = -1 := by
  let e := _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_neg_one (by decide)
  rw [quadraticIntGen_of_mod_four_ne_one squarefree_neg_one (by decide)]
  apply e.injective; rw [map_pow, map_neg, map_one, AlgEquiv.apply_symm_apply]; decide

private lemma twoAddThreeI_eq :
    (2 : 𝓞 K1) + 3 * quadraticIntGen (-1) squarefree_neg_one =
      (_root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_neg_one
        (by decide)).symm ⟨2, 3⟩ := by
  let e := _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_neg_one (by decide)
  apply e.injective; rw [map_add, map_mul, map_ofNat, map_ofNat, AlgEquiv.apply_symm_apply,
    quadraticIntGen_of_mod_four_ne_one squarefree_neg_one (by decide), AlgEquiv.apply_symm_apply]
  decide

private lemma twoAddThreeI_mod_nineteen :
    quadModEquiv squarefree_neg_one (by decide) 19
      (Ideal.Quotient.mk _ ((2 : 𝓞 K1) + 3 * quadraticIntGen (-1) squarefree_neg_one)) =
      ⟨2, 3⟩ := by
  simp only [map_add, map_mul, map_ofNat, quadModEquiv_mk_gen]; ext <;> decide

private noncomputable def gaussianIMod (p : ℕ) :
    (𝓞 K1 ⧸ Ideal.span {(p : 𝓞 K1)})ˣ :=
  let iK := quadraticIntGen (-1) squarefree_neg_one
  let mk := Ideal.Quotient.mk (Ideal.span {(p : 𝓞 K1)})
  ⟨mk iK, mk (-iK),
    by rw [← map_mul, show iK * (-iK) = -(iK ^ 2) by ring, i_sq_neg_one, neg_neg, map_one],
    by rw [← map_mul, show (-iK) * iK = -(iK ^ 2) by ring, i_sq_neg_one, neg_neg, map_one]⟩

private lemma gaussianIMod_sq (p : ℕ) :
    gaussianIMod p ^ 2 = -1 := Units.ext <| by
  change Ideal.Quotient.mk _ (quadraticIntGen (-1) squarefree_neg_one) ^ 2 = -(1 : 𝓞 K1 ⧸ _)
  rw [← map_pow, i_sq_neg_one, map_neg, map_one]

private lemma gaussianIMod_not_mem_primeSubfield {p : ℕ} (hp : p.Prime)
    [Nontrivial (𝓞 K1 ⧸ Ideal.span {(p : 𝓞 K1)})] :
    gaussianIMod p ∉ primeSubfieldUnitsSubgroup (-1) p := by
  rw [(mem_primeSubfieldUnitsSubgroup_iff hp).trans
    (range_intCast_iff_quadModEquiv_im_eq_zero squarefree_neg_one (by decide) p _)]
  have heqv : quadModEquiv squarefree_neg_one (by decide) p (gaussianIMod p : _) = ⟨0, 1⟩ :=
    quadModEquiv_mk_gen squarefree_neg_one (by decide) p
  have _ : Fact p.Prime := ⟨hp⟩; rw [heqv]; exact one_ne_zero

private lemma card_primeSubfield_sup_gaussianIMod {p : ℕ} (hp : p.Prime)
    [Nontrivial (𝓞 K1 ⧸ Ideal.span {(p : 𝓞 K1)})] :
    let Psub := primeSubfieldUnitsSubgroup (-1) p
    (∀ u, u ∈ Psub ⊔ Subgroup.zpowers (gaussianIMod p) ↔
        u ∈ Psub ∨ ∃ c ∈ Psub, u = gaussianIMod p * c) ∧
      Nat.card ↥(Psub ⊔ Subgroup.zpowers (gaussianIMod p)) = 2 * (p - 1) := by
  let I := Ideal.span {(p : 𝓞 K1)}
  let Psub := primeSubfieldUnitsSubgroup (-1) p; let iRes := gaussianIMod p
  have hneg1 : (-1 : (𝓞 K1 ⧸ I)ˣ) ∈ Psub :=
    (mem_primeSubfieldUnitsSubgroup_iff hp).mpr ⟨-1, by simp only [map_neg, map_one]; rfl⟩
  let S : Subgroup (𝓞 K1 ⧸ I)ˣ :=
    { carrier := {u | u ∈ Psub ∨ ∃ c ∈ Psub, u = iRes * c}, one_mem' := Or.inl Psub.one_mem
      mul_mem' := by
        rintro x y (hx | ⟨c₁, hc₁, rfl⟩) (hy | ⟨c₂, hc₂, rfl⟩)
        · exact Or.inl (Psub.mul_mem hx hy)
        · exact Or.inr ⟨x * c₂, Psub.mul_mem hx hc₂, mul_left_comm x iRes c₂⟩
        · exact Or.inr ⟨c₁ * y, Psub.mul_mem hc₁ hy, mul_assoc iRes c₁ y⟩
        · rw [show iRes * c₁ * (iRes * c₂) = iRes ^ 2 * (c₁ * c₂) by simp only [sq]; ac_rfl,
            gaussianIMod_sq p]
          exact Or.inl (Psub.mul_mem hneg1 (Psub.mul_mem hc₁ hc₂))
      inv_mem' := by
        rintro x (hx | ⟨c, hc, rfl⟩)
        · exact Or.inl (Psub.inv_mem hx)
        · refine Or.inr ⟨(-1) * c⁻¹, Psub.mul_mem hneg1 (Psub.inv_mem hc), ?_⟩
          have hinv : iRes⁻¹ = iRes * (-1) := inv_eq_of_mul_eq_one_right <| by
            rw [← mul_assoc, ← sq, gaussianIMod_sq p, neg_mul, one_mul, neg_neg]
          rw [mul_inv, hinv, mul_assoc] }
  have hHS : Psub ⊔ Subgroup.zpowers iRes = S := le_antisymm
    (sup_le (fun _ hx ↦ Or.inl hx) (Subgroup.zpowers_le.mpr
      (Or.inr ⟨1, Psub.one_mem, (mul_one iRes).symm⟩)))
    (fun _ hx ↦ hx.elim Subgroup.mem_sup_left fun ⟨c, hc, h⟩ ↦
      h ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_right (Subgroup.mem_zpowers iRes))
        (Subgroup.mem_sup_left hc))
  let f : Psub ⊕ Psub → S :=
    Sum.elim (fun c ↦ ⟨c, Or.inl c.2⟩) (fun c ↦ ⟨iRes * c, Or.inr ⟨c, c.2, rfl⟩⟩)
  have hdisj (a b : Psub) (h : (a : (𝓞 K1 ⧸ I)ˣ) = iRes * b) : False :=
    gaussianIMod_not_mem_primeSubfield hp <| by
      have : iRes = (a : (𝓞 K1 ⧸ I)ˣ) * (b : (𝓞 K1 ⧸ I)ˣ)⁻¹ := eq_mul_inv_of_mul_eq h.symm
      change iRes ∈ Psub; rw [this]; exact Psub.mul_mem a.2 (Psub.inv_mem b.2)
  have hbij : Function.Bijective f := ⟨fun x y h ↦ by
    rcases x with a | a <;> rcases y with b | b <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (Subtype.val : S → _) h))
    · exact absurd (congrArg (Subtype.val : S → _) h) (hdisj a b)
    · exact absurd (congrArg (Subtype.val : S → _) h).symm (hdisj b a)
    · exact congrArg Sum.inr (Subtype.ext (mul_left_cancel (congrArg (Subtype.val : S → _) h))),
    fun ⟨u, hu⟩ ↦ hu.elim (fun h ↦ ⟨Sum.inl ⟨u, h⟩, rfl⟩)
      fun ⟨c, hc, h⟩ ↦ ⟨Sum.inr ⟨c, hc⟩, Subtype.ext h.symm⟩⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : Finite (𝓞 K1 ⧸ I) := finite_quotient_span_natCast_ringOfIntegers (-1) p
  exact ⟨fun u ↦ by rw [hHS]; rfl, by
    rw [hHS, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum,
      card_primeSubfieldUnitsSubgroup hp, two_mul]⟩

private lemma card_quotient_gaussianIMod_subgroup {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    let I := Ideal.span {(p : 𝓞 K1)}
    let _ : I.IsMaximal := isMaximal_span_natCast_gaussian_of_mod_four_eq_three hp hp4
    let H := primeSubfieldUnitsSubgroup (-1) p ⊔ Subgroup.zpowers (gaussianIMod p)
    Nat.card ((𝓞 K1 ⧸ I)ˣ ⧸ H) = (p + 1) / 2 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩; let I := Ideal.span {(p : 𝓞 K1)}
  let _ : I.IsMaximal := isMaximal_span_natCast_gaussian_of_mod_four_eq_three hp hp4
  let _ : Field (𝓞 K1 ⧸ I) := Ideal.Quotient.field I
  let H := primeSubfieldUnitsSubgroup (-1) p ⊔ Subgroup.zpowers (gaussianIMod p)
  have hmul := H.index_mul_card
  rw [Subgroup.index_eq_card, (card_primeSubfield_sup_gaussianIMod hp).2,
    card_units_quot_of_card_sq squarefree_neg_one] at hmul
  have hmul2 : ((p + 1) / 2) * (2 * (p - 1)) = p ^ 2 - 1 := by
    have hp1 : 1 ≤ p := hp.one_lt.le; have hp2 : 1 ≤ p ^ 2 := one_le_pow₀ hp1; zify [hp1, hp2]
    have hdiv : ((p + 1 : ℤ) / 2) * 2 = p + 1 := Int.ediv_mul_cancel (by omega)
    calc (((p + 1) / 2 : ℕ) : ℤ) * (2 * ((p : ℤ) - 1))
        = ((p + 1 : ℤ) / 2 * 2) * ((p : ℤ) - 1) := by push_cast; ring
      _ = (p : ℤ) ^ 2 - 1 := by rw [hdiv]; ring
  exact Nat.eq_of_mul_eq_mul_right (by have := hp.two_le; omega) (hmul.trans hmul2.symm)

end Example38NineteenPrivate

/-- In $\mathbb{Z}[i]$, the element $2 + 3i$ has norm `13`. -/
theorem norm_two_add_three_mul_i :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    let iK := quadraticIntGen (-1) squarefree_neg_one
    Algebra.norm ℤ (2 + 3 * iK) = 13 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  rw [twoAddThreeI_eq, _root_.QuadraticAlgebra.norm_ringOfIntegersEquiv_symm]; norm_num

/-- In $\mathbb{Z}[i]$, the element $2 + 3i$ is prime (and irreducible). -/
theorem prime_two_add_three_mul_i :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    let iK := quadraticIntGen (-1) squarefree_neg_one
    Prime (2 + 3 * iK) := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  let _ : UniqueFactorizationMonoid (𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr classNumber_neg_one_eq_one
  let e := _root_.QuadraticAlgebra.ringOfIntegersEquiv squarefree_neg_one (by decide)
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_; rw [twoAddThreeI_eq]
  exact (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr
    (_root_.QuadraticAlgebra.irreducible_of_prime_norm
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 13)))

/-- The ideal `(19)` is maximal in $\mathbb{Z}[i]$. -/
theorem isMaximal_span_nineteen_gaussian :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    (Ideal.span {(19 : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))}).IsMaximal :=
  isMaximal_span_natCast_gaussian_of_mod_four_eq_three (by decide) (by decide)

/-- `19` is prime in $\mathbb{Z}[i]$. -/
theorem prime_nineteen_gaussian :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    Prime (19 : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0)) :=
  prime_natCast_gaussian_of_mod_four_eq_three (by decide) (by decide)

/-- Modulo `(19)`, the residue of `2 + 3i` has multiplicative order `360` and generates
`(𝓞 ℚ(i) ⧸ (19))ˣ`. -/
theorem orderOf_mk_two_add_three_mul_i_mod_nineteen :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0; let I := Ideal.span {(19 : 𝓞 K)}
    let iK := quadraticIntGen (-1) squarefree_neg_one
    let _ : I.IsMaximal := isMaximal_span_nineteen_gaussian
    let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
    let u : (𝓞 K ⧸ I)ˣ := Units.mk0 (Ideal.Quotient.mk I (2 + 3 * iK)) (fun h0 ↦ by
      have hz := congrArg (quadModEquiv squarefree_neg_one (by decide) 19) h0
      rw [show quadModEquiv squarefree_neg_one (by decide) 19
        (Ideal.Quotient.mk I (2 + 3 * iK)) = ⟨2, 3⟩ from twoAddThreeI_mod_nineteen,
        map_zero] at hz
      exact absurd (congrArg _root_.QuadraticAlgebra.re hz) (by decide))
    orderOf u = 360 ∧ Subgroup.zpowers u = ⊤ := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0; let I := Ideal.span {((19 : ℕ) : 𝓞 K)}
  let iK := quadraticIntGen (-1) squarefree_neg_one
  let _ : I.IsMaximal := isMaximal_span_nineteen_gaussian
  let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let eqv := quadModEquiv squarefree_neg_one (by decide) 19
  have h23 : eqv (Ideal.Quotient.mk I (2 + 3 * iK)) = ⟨2, 3⟩ := twoAddThreeI_mod_nineteen
  have hneq0 : Ideal.Quotient.mk I (2 + 3 * iK) ≠ 0 := fun h0 ↦ by
    have hz := congrArg eqv h0; rw [h23, map_zero] at hz
    exact absurd (congrArg _root_.QuadraticAlgebra.re hz) (by decide)
  let u : (𝓞 K ⧸ I)ˣ := Units.mk0 (Ideal.Quotient.mk I (2 + 3 * iK)) hneq0
  have hpow := zmod19_two_add_three_i_pows
  have hord : orderOf u = 360 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (Units.ext (eqv.injective ?_)) fun q hq hd h1 ↦ ?_
    · rw [Units.val_pow_eq_pow_val, map_pow, show (u : _) = Ideal.Quotient.mk I (2 + 3 * iK)
        from rfl, h23, Units.val_one, map_one]; exact hpow.2.2.2.2
    · have hv := congrArg (fun x : (𝓞 K ⧸ I)ˣ ↦ eqv (x : _)) h1
      rw [Units.val_pow_eq_pow_val, map_pow, show (u : _) = Ideal.Quotient.mk I (2 + 3 * iK)
        from rfl, h23, Units.val_one, map_one] at hv
      have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by
        rcases hq.dvd_mul.mp (hd.trans (by decide : 360 ∣ 2 ^ 3 * (3 ^ 2 * 5))) with h2 | h35
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
        · exact Or.inr ((hq.dvd_mul.mp h35).imp
            (fun h3 ↦ (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp
              (hq.dvd_of_dvd_pow h3))
            (fun h5 ↦ (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h5))
      rcases hq235 with rfl | rfl | rfl <;>
        [rw [show (360 : ℕ) / 2 = 180 from rfl, hpow.2.2.2.1] at hv;
         rw [show (360 : ℕ) / 3 = 120 from rfl, hpow.2.2.1] at hv;
         rw [show (360 : ℕ) / 5 = 72 from rfl, hpow.2.1] at hv] <;>
        exact absurd (congrArg _root_.QuadraticAlgebra.re hv) (by decide)
  have hcardU : Nat.card (𝓞 K ⧸ I)ˣ = 360 := by
    have h := card_units_quot_of_card_sq squarefree_neg_one (p := 19); norm_num at h; exact h
  classical
  exact ⟨hord, Subgroup.eq_top_of_card_eq _
    (by erw [Nat.card_zpowers]; exact hord.trans hcardU.symm)⟩

/-- In $\mathbb{Z}[i]$, the length-`19` product $(2 + 3i)^{19}$ admits no nonempty
$\mathbb{Z}[19i]$-subproduct. -/
theorem not_hasSubsetSubprod_two_add_three_mul_i_nineteen :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    let iK := quadraticIntGen (-1) squarefree_neg_one
    ¬ HasSubsetSubprod (quadraticSuborder (-1) 19).toRingOfIntegers
      (fun _ : Fin 19 ↦ 2 + 3 * iK) := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0; let I := Ideal.span {((19 : ℕ) : 𝓞 K)}
  let iK := quadraticIntGen (-1) squarefree_neg_one
  let _ : I.IsMaximal := isMaximal_span_nineteen_gaussian
  let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let _ : Nontrivial (𝓞 K ⧸ I) := inferInstance
  have hneq0 : Ideal.Quotient.mk I (2 + 3 * iK) ≠ 0 := fun h0 ↦ by
    have hz := congrArg (quadModEquiv squarefree_neg_one (by decide) 19) h0
    rw [twoAddThreeI_mod_nineteen, map_zero] at hz
    exact absurd (congrArg _root_.QuadraticAlgebra.re hz) (by decide)
  let u : (𝓞 K ⧸ I)ˣ := Units.mk0 (Ideal.Quotient.mk I (2 + 3 * iK)) hneq0
  rw [hasSubsetSubprod_iff]; rintro ⟨S, hSne, hSmem⟩
  rw [SetLike.mem_coe, mem_quadraticSuborder_iff_mk_mem_primeSubring] at hSmem
  have hmemH : u ^ S.card ∈ primeSubfieldUnitsSubgroup (-1) 19 :=
    (mem_primeSubfieldUnitsSubgroup_iff (by decide)).mpr (by
      rw [Units.val_pow_eq_pow_val, ← show Ideal.Quotient.mk I (∏ _ ∈ S, (2 + 3 * iK)) =
        (u : _) ^ S.card by rw [Finset.prod_const, map_pow]; rfl]; exact hSmem)
  classical
  have _ := finite_quotient_span_natCast_ringOfIntegers (-1) 19
  have _ : Fintype (primeSubfieldUnitsSubgroup (-1) 19) := Fintype.ofFinite _
  have h1 : (u ^ S.card) ^ 18 = 1 := by
    have h := pow_card_eq_one (x := (⟨u ^ S.card, hmemH⟩ : primeSubfieldUnitsSubgroup (-1) 19))
    rw [← Nat.card_eq_fintype_card, card_primeSubfieldUnitsSubgroup (by decide)] at h
    exact congrArg Subtype.val h
  rw [← pow_mul] at h1
  have hdvd : 360 ∣ S.card * 18 := by
    rw [← orderOf_mk_two_add_three_mul_i_mod_nineteen.1]; exact orderOf_dvd_of_pow_eq_one h1
  have hdvd20 : 20 ∣ S.card := by rcases hdvd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  have := Nat.le_of_dvd (Finset.card_pos.mpr hSne) hdvd20
  have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 19); omega

/-- Modulo `19`, $(2 + 3i)^{10} \equiv 5i$. -/
theorem quotient_mk_two_add_three_mul_i_pow_ten :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    let iK := quadraticIntGen (-1) squarefree_neg_one
    quotientSpanNatCastQuadraticEquiv (-1) squarefree_neg_one 19
        (Ideal.Quotient.mk _ ((2 + 3 * iK) ^ 10)) = ⟨0, 5⟩ := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  let eqv := quadAlgRingEquivEq (by decide :
    (((if (-1 : ℤ) % 4 = 1 then (-1 - 1) / 4 else (-1 : ℤ) : ℤ) : ZMod 19)) =
      ((-1 : ℤ) : ZMod 19))
    (by decide : (((if (-1 : ℤ) % 4 = 1 then 1 else 0 : ℤ) : ZMod 19)) = 0)
  apply eqv.injective
  change quadModEquiv squarefree_neg_one (by decide) 19
      (Ideal.Quotient.mk _ ((2 + 3 * quadraticIntGen (-1) squarefree_neg_one) ^ 10)) = ⟨0, 5⟩
  rw [map_pow, map_pow, twoAddThreeI_mod_nineteen, zmod19_two_add_three_i_pows.1]

/-- Both `i * (2 + 3i)^10` and `19 * (2 + 3i)^9 * (-i)` lie in $\mathbb{Z}[19i]$ and are
nonunits whose product is `19 * (2 + 3i)^19`, so `19 * (2 + 3i)^19` is not irreducible in
$\mathbb{Z}[19i]$. -/
theorem not_irreducible_nineteen_mul_two_add_three_pow_nineteen :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    let iK := quadraticIntGen (-1) squarefree_neg_one
    let O19 := (quadraticSuborder (-1) 19).toRingOfIntegers
    let a : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) := iK * (2 + 3 * iK) ^ 10
    let b : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0) := 19 * (2 + 3 * iK) ^ 9 * (-iK)
    ∃ (ha : a ∈ O19) (hb : b ∈ O19) (hprod : 19 * (2 + 3 * iK) ^ 19 ∈ O19),
      ¬ IsUnit (⟨a, ha⟩ : O19) ∧ ¬ IsUnit (⟨b, hb⟩ : O19) ∧
        (⟨a, ha⟩ : O19) * ⟨b, hb⟩ = ⟨19 * (2 + 3 * iK) ^ 19, hprod⟩ ∧
        ¬ Irreducible (⟨19 * (2 + 3 * iK) ^ 19, hprod⟩ : O19) := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  let iK := quadraticIntGen (-1) squarefree_neg_one
  let O19 := (quadraticSuborder (-1) 19).toRingOfIntegers
  let a : 𝓞 _ := iK * (2 + 3 * iK) ^ 10; let b : 𝓞 _ := 19 * (2 + 3 * iK) ^ 9 * (-iK)
  have ha : a ∈ O19 := by
    rw [mem_quadraticSuborder_iff_quadModEquiv_im_eq_zero squarefree_neg_one (by decide)]
    dsimp only [a]; rw [map_mul, map_mul, map_pow, map_pow, quadModEquiv_mk_gen]
    have h23 : quadModEquiv squarefree_neg_one (by decide) 19
        (Ideal.Quotient.mk _ (2 + 3 * iK)) = ⟨2, 3⟩ := twoAddThreeI_mod_nineteen
    rw [h23, zmod19_two_add_three_i_pows.1]; decide
  have hr19 : (19 : 𝓞 _) ∈ (quadraticSuborder (-1) 19).conductor := by
    rw [conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two _ _) 19]
    exact Ideal.mem_span_singleton_self _
  have hb : b ∈ O19 := by
    rw [show b = 19 * ((2 + 3 * iK) ^ 9 * (-iK)) by ring]
    exact conductor_mul_mem_toRingOfIntegers hr19 _
  have hprod : 19 * (2 + 3 * iK) ^ 19 ∈ O19 := conductor_mul_mem_toRingOfIntegers hr19 _
  have hprod_eq : (⟨a, ha⟩ : O19) * ⟨b, hb⟩ = ⟨19 * (2 + 3 * iK) ^ 19, hprod⟩ := Subtype.ext <| by
    calc (iK * (2 + 3 * iK) ^ 10) * (19 * (2 + 3 * iK) ^ 9 * (-iK))
        = 19 * ((2 + 3 * iK) ^ 10 * (2 + 3 * iK) ^ 9) * (-(iK ^ 2)) := by ring
      _ = 19 * (2 + 3 * iK) ^ 19 := by rw [← pow_add, i_sq_neg_one]; ring
  have hau : ¬ IsUnit (⟨a, ha⟩ : O19) := fun hu ↦ prime_two_add_three_mul_i.irreducible.not_isUnit
    (isUnit_of_dvd_unit ⟨iK * (2 + 3 * iK) ^ 9, by simp only [a, pow_succ']; ring⟩
      ((order_isUnit_coe_iff _ _).mpr hu))
  have hbu : ¬ IsUnit (⟨b, hb⟩ : O19) := fun hu ↦ prime_nineteen_gaussian.not_isUnit
    (isUnit_of_dvd_unit ⟨(2 + 3 * iK) ^ 9 * (-iK), mul_assoc _ _ _⟩
      ((order_isUnit_coe_iff (quadraticSuborder (-1) 19) ⟨b, hb⟩).mpr hu))
  exact ⟨ha, hb, hprod, hau, hbu, hprod_eq, fun hirr ↦
    (hirr.isUnit_or_isUnit hprod_eq.symm).elim hau hbu⟩

/-- For every generator `γ` of `(𝓞 ℚ(i) ⧸ (19))ˣ`, `γ ^ 10` lies in the order-`36` subgroup
`H = ⟨(ZMod 19)ˣ, i⟩` and specifically in the coset `i * (ZMod 19)ˣ`. -/
theorem generator_pow_ten_mem_coset_nineteen :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0; let I := Ideal.span {(19 : 𝓞 K)}
    let _ : I.IsMaximal := isMaximal_span_nineteen_gaussian
    let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
    ∀ iRes : (𝓞 K ⧸ I)ˣ,
      (iRes : 𝓞 K ⧸ I) = Ideal.Quotient.mk I (quadraticIntGen (-1) squarefree_neg_one) →
      let H : Subgroup (𝓞 K ⧸ I)ˣ := primeSubfieldUnitsSubgroup (-1) 19 ⊔ Subgroup.zpowers iRes
      Nat.card ↥H = 36 ∧
        ∀ γ : (𝓞 K ⧸ I)ˣ, Subgroup.zpowers γ = ⊤ →
          γ ^ 10 ∈ H ∧ orderOf (γ ^ 10) = 36 ∧
            ∃ c ∈ primeSubfieldUnitsSubgroup (-1) 19, γ ^ 10 = iRes * c := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0; let I := Ideal.span {(19 : 𝓞 K)}
  let _ : I.IsMaximal := isMaximal_span_nineteen_gaussian
  let _ : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  intro iRes hiRes; obtain rfl : iRes = gaussianIMod 19 := Units.ext hiRes
  let H : Subgroup (𝓞 K ⧸ I)ˣ := primeSubfieldUnitsSubgroup (-1) 19 ⊔
    Subgroup.zpowers (gaussianIMod 19)
  obtain ⟨hHmem, hHcard⟩ := card_primeSubfield_sup_gaussianIMod (p := 19) (by decide)
  refine ⟨by change Nat.card ↥(primeSubfieldUnitsSubgroup (-1) 19 ⊔
      Subgroup.zpowers (gaussianIMod 19)) = 36; rw [hHcard], fun γ hγ ↦ ?_⟩
  have hcardU : Nat.card (𝓞 K ⧸ I)ˣ = 360 := by
    have h := card_units_quot_of_card_sq (d := -1) squarefree_neg_one (p := 19)
    norm_num at h; exact h
  have hord_γ : orderOf γ = 360 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun x ↦ hγ ▸ Subgroup.mem_top x), hcardU]
  have hQcard : Nat.card ((𝓞 K ⧸ I)ˣ ⧸ H) = 10 := by
    have h := card_quotient_gaussianIMod_subgroup (p := 19) (by decide) (by decide)
    norm_num at h; exact h
  classical
  have _ := finite_quotient_span_natCast_ringOfIntegers (-1) 19
  have _ : Fintype ((𝓞 K ⧸ I)ˣ ⧸ H) := Fintype.ofFinite _
  have hγ10H : γ ^ 10 ∈ H := by
    rw [← QuotientGroup.eq_one_iff]
    have hq := pow_card_eq_one (x := (QuotientGroup.mk γ : (𝓞 K ⧸ I)ˣ ⧸ H))
    rw [← Nat.card_eq_fintype_card, hQcard] at hq
    change (QuotientGroup.mk' H γ) ^ 10 = 1 at hq
    rw [← map_pow, QuotientGroup.mk'_apply] at hq; exact hq
  have hord10 : orderOf (γ ^ 10) = 36 := by rw [orderOf_pow, hord_γ]; decide
  have hnotP : γ ^ 10 ∉ primeSubfieldUnitsSubgroup (-1) 19 := fun hmemP ↦ by
    have _ : Fintype (primeSubfieldUnitsSubgroup (-1) 19) := Fintype.ofFinite _
    have h18 := pow_card_eq_one (x := (⟨γ ^ 10, hmemP⟩ : primeSubfieldUnitsSubgroup (-1) 19))
    rw [← Nat.card_eq_fintype_card, card_primeSubfieldUnitsSubgroup (by decide)] at h18
    have hdvd : 36 ∣ 18 := hord10 ▸ orderOf_dvd_of_pow_eq_one (congrArg Subtype.val h18)
    omega
  exact ⟨hγ10H, hord10, ((hHmem (γ ^ 10)).mp hγ10H).resolve_left hnotP⟩

end Example38Nineteen

/-! ### 4. Example 3.8(c): Elasticity of $\mathbb{Z}[pi]$ ($p \equiv 3 \pmod 4$) -/

section Example38General

/-- For any prime `p` with `p % 4 = 3`, the Kronecker symbol `(-4 / p)` equals `-1`. -/
theorem kroneckerSym_neg_four_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    TauCeti.kroneckerSym (-4) p = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩; have hp2 : p ≠ 2 := by omega
  change TauCeti.kroneckerSym (-4) ((p : ℕ) : ℤ) = -1
  rw [TauCeti.kroneckerSym_eq_legendreSym (-4) p hp2, show (-4 : ℤ) = (-1) * 2 ^ 2 by ring,
    legendreSym.mul, legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp4]
  have h2ne0 : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; intro hd
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd_natCast.mp hd)
    omega
  rw [sq, legendreSym.mul, ← sq]
  rcases legendreSym.eq_one_or_neg_one p h2ne0 with h | h <;> rw [h] <;> norm_num

/-- For any prime `p` with `p % 4 = 3`, $|\mathrm{Pic}(\mathbb{Z}[pi])| = (p + 1) / 2$. -/
theorem card_pic_quadraticSuborder_neg_one_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    have _ : NeZero p := ⟨hp.ne_zero⟩
    Nat.card (Pic (quadraticSuborder (-1) p)) = (p + 1) / 2 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hQ := card_pic_quadraticSuborder_eq (-1) p; dsimp only at hQ
  rw [classNumber_neg_one_eq_one, discr_neg_one_eq_neg_four, hp.primeFactors,
    Finset.prod_singleton, kroneckerSym_neg_four_of_mod_four_eq_three hp hp4,
    index_orderUnitRange_quadraticSuborder_neg_one hp.one_lt] at hQ
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  exact_mod_cast (by
    rw [Nat.cast_div (by omega : 2 ∣ p + 1) (by norm_num), hQ]
    field_simp; push_cast; ring :
    (Nat.card (Pic (quadraticSuborder (-1) p)) : ℚ) = (((p + 1) / 2 : ℕ) : ℚ))

/-- Away from the conductor `(p)`, any element `β` of `ℤ[pi]` (`p` prime, `p % 4 = 3`) satisfies
`elementElasticity β ≤ max 1 ((p + 1) / 4) < (p + 3) / 4`. -/
theorem elementElasticity_away_conductor_quadraticSuborder_neg_one_lt {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    have _ : NeZero p := ⟨hp.ne_zero⟩
    ∀ β : (quadraticSuborder (-1) p).toRingOfIntegers, β ≠ 0 →
      Ideal.span {(β : 𝓞 (QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0))} ⊔
        (quadraticSuborder (-1) p).conductor = ⊤ →
      elementElasticity β ≤ max 1 (((p : ℝ≥0∞) + 1) / 4) ∧
        max 1 (((p : ℝ≥0∞) + 1) / 4) < ((p : ℝ≥0∞) + 3) / 4 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  have _ : NeZero p := ⟨hp.ne_zero⟩; intro β hβ0 hcop
  have h1 :=
    elementElasticity_le_card_pic_div_two_of_sup_eq_top (quadraticSuborder (-1) p) hβ0 hcop
  rw [card_pic_quadraticSuborder_neg_one_of_mod_four_eq_three hp hp4] at h1
  have hdiv_eq : (((p + 1) / 2 : ℕ) : ℝ≥0∞) / 2 = ((p : ℝ≥0∞) + 1) / 4 := by
    rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_cast; omega
  rw [hdiv_eq] at h1; refine ⟨h1, max_lt ?_ ?_⟩
  · rw [show (1 : ℝ≥0∞) = 4 / 4 from (ENNReal.div_self (by norm_num) (by norm_num)).symm]
    exact ENNReal.div_lt_div_right (by norm_num) (by norm_num)
      (by exact_mod_cast (by omega : 4 < p + 3))
  · exact ENNReal.div_lt_div_right (by norm_num) (by norm_num)
      (by exact_mod_cast (by omega : p + 1 < p + 3))

section Example38GeneralPrivate

local instance instFactNegOneGen : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
private abbrev K1g := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0

private lemma hasUnitSubsetSubprod_quadraticSuborder_neg_one_of_mod_four_eq_three
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) [NeZero p]
    (π : Fin ((p + 1) / 2) → 𝓞 K1g) :
    HasUnitSubsetSubprod (quadraticSuborder (-1) p).toRingOfIntegers π := by
  let I := Ideal.span {(p : 𝓞 K1g)}
  let _ : I.IsMaximal := isMaximal_span_natCast_gaussian_of_mod_four_eq_three hp hp4
  let _ : Finite (𝓞 K1g ⧸ I) := finite_quotient_span_natCast_ringOfIntegers (-1) p
  let _ : Field (𝓞 K1g ⧸ I) := Ideal.Quotient.field I
  let _ : Nontrivial (𝓞 K1g ⧸ I) := inferInstance
  let iRes := gaussianIMod p
  let H : Subgroup (𝓞 K1g ⧸ I)ˣ := primeSubfieldUnitsSubgroup (-1) p ⊔ Subgroup.zpowers iRes
  obtain ⟨hHmem, _⟩ := card_primeSubfield_sup_gaussianIMod hp
  have _ : IsCyclic ((𝓞 K1g ⧸ I)ˣ ⧸ H) :=
    isCyclic_of_surjective _ (QuotientGroup.mk'_surjective H)
  have hD : mulSubgroupDavenportConstant H = (p + 1) / 2 := by
    rw [mulSubgroupDavenportConstant_eq_quotient, IsCyclic.davenportConstant_eq_card,
      card_quotient_gaussianIMod_subgroup hp hp4]
  rw [hasUnitSubsetSubprod_iff]
  by_cases hzero : ∃ i : Fin ((p + 1) / 2), Ideal.Quotient.mk I (π i) = 0
  · obtain ⟨i, hi⟩ := hzero
    exact ⟨1, {i}, Finset.singleton_nonempty i, SetLike.mem_coe.mpr
      (mem_quadraticSuborder_iff_mk_mem_primeSubring.mpr
        ⟨0, by rw [map_zero, Finset.prod_singleton, Units.val_one, one_mul]; exact hi.symm⟩)⟩
  · push Not at hzero
    let u : Fin ((p + 1) / 2) → (𝓞 K1g ⧸ I)ˣ := fun i ↦ Units.mk0 _ (hzero i)
    obtain ⟨S, hSne, hSmem⟩ := hasMulSubgroupSubseq_iff.mp
      ((mulSubgroupDavenportConstant_le_iff (by omega : 0 < (p + 1) / 2)).mp hD.le u)
    have hmk_prod : Ideal.Quotient.mk I (∏ i ∈ S, π i) =
        ((∏ i ∈ S, u i : (𝓞 K1g ⧸ I)ˣ) : 𝓞 K1g ⧸ I) := by
      change Ideal.Quotient.mk I (∏ i ∈ S, π i) = (Units.coeHom (𝓞 K1g ⧸ I)) (∏ i ∈ S, u i)
      rw [map_prod, map_prod]; rfl
    rcases (hHmem _).mp hSmem with hP | ⟨c, hcP, hprod_eq⟩
    · refine ⟨1, S, hSne, SetLike.mem_coe.mpr
        (mem_quadraticSuborder_iff_mk_mem_primeSubring.mpr ?_)⟩
      rw [Units.val_one, one_mul, hmk_prod]; exact (mem_primeSubfieldUnitsSubgroup_iff hp).mp hP
    · let iK := quadraticIntGen (-1) squarefree_neg_one
      let iU : (𝓞 K1g)ˣ := ⟨iK, -iK,
        by rw [show iK * (-iK) = -(iK ^ 2) by ring, i_sq_neg_one, neg_neg],
        by rw [show (-iK) * iK = -(iK ^ 2) by ring, i_sq_neg_one, neg_neg]⟩
      refine ⟨iU⁻¹, S, hSne, SetLike.mem_coe.mpr
        (mem_quadraticSuborder_iff_mk_mem_primeSubring.mpr ?_)⟩
      have hmk_iU : Ideal.Quotient.mk I ((iU⁻¹ : (𝓞 K1g)ˣ) : 𝓞 K1g) =
          ((iRes⁻¹ : (𝓞 K1g ⧸ I)ˣ) : _) := rfl
      rw [map_mul, hmk_iU, hmk_prod, ← Units.val_mul, hprod_eq, inv_mul_cancel_left]
      exact (mem_primeSubfieldUnitsSubgroup_iff hp).mp hcP

private lemma factor_primes_ufd {K : Type*} [Field K] [NumberField K]
    (hCl : NumberField.classNumber K = 1) {y : 𝓞 K} (hy0 : y ≠ 0) :
    ∃ (u : (𝓞 K)ˣ) (k : ℕ) (β : Fin k → 𝓞 K),
      k = (normalizedFactors (Ideal.span {y})).card ∧ (∀ i, Prime (β i)) ∧
        y = (u : 𝓞 K) * ∏ i, β i := by
  have _ : UniqueFactorizationMonoid (𝓞 K) :=
    uniqueFactorizationMonoid_iff_classNumber_eq_one.mpr hCl
  obtain ⟨f, hf_irr, u, hu⟩ := WfDvdMonoid.exists_factors y hy0; let L := f.toList
  have haux : ∀ l : List (𝓞 K), (∀ a ∈ l, Prime a) →
      (normalizedFactors (Ideal.span {l.prod})).card = l.length ∧
        (∏ i : Fin l.length, l.get i) = l.prod := fun l ↦ by
    induction l with
    | nil => intro _; simp [← Ideal.one_eq_top]
    | cons a t ih =>
      intro ht; have ha := ht a (by simp)
      have ht' : ∀ b ∈ t, Prime b := fun b hb ↦ ht b (by simp [hb])
      have ht0 : t.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ (ht' 0 h0).ne_zero rfl
      have hIa : Irreducible (Ideal.span {a}) := (Ideal.prime_of_isPrime
        (Ideal.span_singleton_eq_bot.not.mpr ha.ne_zero)
        ((Ideal.span_singleton_prime ha.ne_zero).mpr ha)).irreducible
      obtain ⟨ih1, ih2⟩ := ih ht'
      refine ⟨?_, ?_⟩
      · rw [List.prod_cons, ← Ideal.span_singleton_mul_span_singleton,
          normalizedFactors_mul (Ideal.span_singleton_eq_bot.not.mpr ha.ne_zero)
            (Ideal.span_singleton_eq_bot.not.mpr ht0),
          normalizedFactors_irreducible hIa, Multiset.card_add, Multiset.card_singleton, ih1,
          List.length_cons, add_comm]
      · change (∏ i : Fin (t.length + 1), (a :: t).get i) = a * t.prod
        rw [Fin.prod_univ_succ, ← ih2]; rfl
  obtain ⟨hcard, hlist⟩ := haux L fun a ha ↦
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (hf_irr a (Multiset.mem_toList.mp ha))
  have hsp : Ideal.span {L.prod} = Ideal.span {y} :=
    Ideal.span_singleton_eq_span_singleton.mpr ⟨u, by rw [Multiset.prod_toList, hu]⟩
  exact ⟨u, L.length, L.get, hsp ▸ hcard.symm, fun i ↦
    UniqueFactorizationMonoid.irreducible_iff_prime.mp
      (hf_irr _ (Multiset.mem_toList.mp (List.get_mem L i))),
    by rw [hlist, Multiset.prod_toList, ← hu, mul_comm]⟩

private lemma upper_bound_gaussian_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    [NeZero p] :
    ∀ (n : ℕ) (x : (quadraticSuborder (-1) p).toRingOfIntegers)
      (L₁ L₂ : Multiset (quadraticSuborder (-1) p).toRingOfIntegers),
      L₁.card = n → x ≠ 0 →
      IsIrreducibleFactorization x L₁ → IsIrreducibleFactorization x L₂ →
      4 * L₁.card ≤ (p + 3) * L₂.card := by
  let O := quadraticSuborder (-1) p; let P : Ideal (𝓞 K1g) := Ideal.span {(p : 𝓞 K1g)}
  have hP_max : P.IsMaximal := isMaximal_span_natCast_gaussian_of_mod_four_eq_three hp hp4
  have hp_prime : Prime (p : 𝓞 K1g) := prime_natCast_gaussian_of_mod_four_eq_three hp hp4
  have hP_prime : Prime P :=
    Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.mpr hp_prime.ne_zero) hP_max.isPrime
  have hcond_eq : O.conductor = P :=
    conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two ((-1 : ℤ) : ℚ) 0) p
  have hp_mem : (p : 𝓞 K1g) ∈ O.conductor := hcond_eq ▸ Ideal.mem_span_singleton_self _
  let totC (a : O.toRingOfIntegers) : ℕ := (normalizedFactors (Ideal.span {(a : 𝓞 K1g)})).card
  let pC (a : O.toRingOfIntegers) : ℕ := (normalizedFactors (Ideal.span {(a : 𝓞 K1g)})).count P
  let npC (a : O.toRingOfIntegers) : ℕ := totC a - pC a
  have htot_eq (a) : totC a = pC a + npC a :=
    (Nat.add_sub_cancel' (Multiset.count_le_card P _)).symm
  have hsp0 (a : O.toRingOfIntegers) (ha : a ≠ 0) : Ideal.span {(a : 𝓞 K1g)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Subtype.coe_ne_coe.mpr ha)
  have hpC_le {a} (ha : Irreducible a) : pC a ≤ 1 := by
    by_contra! hgt
    have hrep : Multiset.replicate 2 P ≤ normalizedFactors (Ideal.span {(a : 𝓞 K1g)}) :=
      Multiset.le_iff_count.mpr fun Q ↦ by
        rw [Multiset.count_replicate]; split_ifs with hQP <;> [subst hQP; simp]; exact hgt
    have hdvd : Ideal.span {(p : 𝓞 K1g) ^ 2} ∣ Ideal.span {(a : 𝓞 K1g)} := by
      have h1 := Multiset.prod_dvd_prod_of_le hrep
      rw [Multiset.prod_replicate, Ideal.prod_normalizedFactors_eq_self (hsp0 a ha.ne_zero)] at h1
      dsimp only [P] at h1; rwa [Ideal.span_singleton_pow] at h1
    obtain ⟨c, hc⟩ := (Ideal.dvd_iff_le.trans Ideal.span_singleton_le_span_singleton).mp hdvd
    let pO : O.toRingOfIntegers := ⟨p, O.conductor_le_toRingOfIntegers hp_mem⟩
    let pcO : O.toRingOfIntegers :=
      ⟨(p : 𝓞 K1g) * c, conductor_mul_mem_toRingOfIntegers hp_mem c⟩
    exact (ha.isUnit_or_isUnit (Subtype.ext (by
        change (a : 𝓞 K1g) = (p : 𝓞 K1g) * ((p : 𝓞 K1g) * c); rw [hc]; ring) : a = pO * pcO)).elim
      (fun hu ↦ hp_prime.not_isUnit ((order_isUnit_coe_iff O pO).mpr hu))
      (fun hu ↦ hp_prime.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right _ _)
        ((order_isUnit_coe_iff O pcO).mpr hu)))
  have hnpC_one {b} (hb : Irreducible b) (hpb : pC b = 1) : npC b ≤ (p - 1) / 2 := by
    obtain ⟨y, hy⟩ := (Ideal.dvd_iff_le.trans Ideal.span_singleton_le_span_singleton).mp
      (dvd_of_mem_normalizedFactors (Multiset.count_pos.mp (by omega : 0 < pC b)))
    have hy0 : y ≠ 0 := right_ne_zero_of_mul (hy ▸ Subtype.coe_ne_coe.mpr hb.ne_zero)
    have hnf : normalizedFactors (Ideal.span {(b : 𝓞 K1g)}) =
        P ::ₘ normalizedFactors (Ideal.span {y}) := by
      rw [hy, ← Ideal.span_singleton_mul_span_singleton,
        normalizedFactors_mul (Ideal.span_singleton_eq_bot.not.mpr hp_prime.ne_zero)
          (Ideal.span_singleton_eq_bot.not.mpr hy0),
        normalizedFactors_irreducible hP_prime.irreducible, ideal_normalize_eq,
        Multiset.singleton_add]
    have hnp_eq : npC b = (normalizedFactors (Ideal.span {y})).card := by
      have htb : totC b = 1 + (normalizedFactors (Ideal.span {y})).card := by
        change (normalizedFactors (Ideal.span {(b : 𝓞 K1g)})).card = _
        rw [hnf, Multiset.card_cons, add_comm]
      dsimp only [npC]; omega
    obtain ⟨u, k, β, hk, hβ_prime, hy_eq⟩ := factor_primes_ufd classNumber_neg_one_eq_one hy0
    let r' : 𝓞 K1g := (p : 𝓞 K1g) * (u : 𝓞 K1g)
    have hr'_mem : r' ∈ O.conductor := O.conductor.mul_mem_right (u : 𝓞 K1g) hp_mem
    have hr'_irr : Irreducible r' :=
      (associated_mul_unit_right (p : 𝓞 K1g) (u : 𝓞 K1g) u.isUnit).irreducible
        hp_prime.irreducible
    have hb_eq : (⟨r' * ∏ i, β i, conductor_mul_mem_toRingOfIntegers hr'_mem _⟩ :
        O.toRingOfIntegers) = b := Subtype.ext <| by
      change (p : 𝓞 K1g) * u * ∏ i, β i = (b : 𝓞 K1g); rw [mul_assoc, ← hy_eq, ← hy]
    have hno := (irreducible_mul_prod_iff_not_hasUnitSubsetSubprod classNumber_neg_one_eq_one O
      (isIrreducibleProd_iff.mpr fun i ↦ (hβ_prime i).irreducible) hr'_mem hr'_irr).mp
      (hb_eq ▸ hb)
    by_contra! hgt
    have hm_ge : (p + 1) / 2 ≤ k := by rw [hk, ← hnp_eq]; omega
    exact hno (HasUnitSubsetSubprod.of_comp_injective (Fin.castLE_injective hm_ge)
      (hasUnitSubsetSubprod_quadraticSuborder_neg_one_of_mod_four_eq_three hp hp4
        (β ∘ Fin.castLE hm_ge)))
  have hnpC_zero {b} (hb : Irreducible b) (hpb : pC b = 0) : npC b ≤ (p + 1) / 2 := by
    have hP_nmem : P ∉ normalizedFactors (Ideal.span {(b : 𝓞 K1g)}) := fun h ↦ by
      have := Multiset.count_pos.mpr h; change 0 < pC b at this; omega
    have hcop : Ideal.span {(b : 𝓞 K1g)} ⊔ O.conductor = ⊤ := by
      rw [hcond_eq]; by_contra hne
      have hle : Ideal.span {(b : 𝓞 K1g)} ≤ P := hP_max.eq_of_le hne le_sup_right ▸ le_sup_left
      have hP_dvd : P ∣ (normalizedFactors (Ideal.span {(b : 𝓞 K1g)})).prod := by
        rw [Ideal.prod_normalizedFactors_eq_self (hsp0 b hb.ne_zero)]
        exact Ideal.dvd_iff_le.mpr hle
      obtain ⟨Q, hQ_mem, hPQ⟩ := prime_dvd_multiset_prod_mem hP_prime hP_dvd
      have hQ_prime := prime_of_normalized_factor Q hQ_mem
      exact hP_nmem ((((Ideal.isPrime_of_prime hQ_prime).isMaximal
        hQ_prime.ne_zero).eq_of_le hP_max.ne_top (Ideal.le_of_dvd hPQ)).symm ▸ hQ_mem)
    have hcard_le := (card_normalizedFactors_span_le_davenportConst_pic O hb hcop).trans
      ((davenportConst_le_card (Additive (Pic O))).trans_eq
        ((Nat.card_congr Additive.toMul).trans
          (card_pic_quadraticSuborder_neg_one_of_mod_four_eq_three hp hp4)))
    have htot := htot_eq b; dsimp only [totC, pC, npC] at *; omega
  intro n; refine Nat.strong_induction_on n fun n ih x L₁ L₂ hn _ h₁ h₂ ↦ ?_; classical
  have hsum_np {L} (hL : IsIrreducibleFactorization x L) : (L.map npC).sum = npC x := by
    have hadd := multiset_sum_linear pC npC 1 1 L
    simp only [one_mul, fun a ↦ (htot_eq a).symm] at hadd
    rw [sum_card_nf_span O hL, sum_count_nf_span O hL P] at hadd
    change totC x = pC x + (L.map npC).sum at hadd
    rw [htot_eq x] at hadd; omega
  by_cases hex : ∃ a ∈ L₁, pC a = 0 ∧ npC a = 1
  · obtain ⟨a, ha_mem, hpa, hnpa⟩ := hex; have ha_irr := h₁.1 a ha_mem
    obtain ⟨Q, hQ⟩ := Multiset.card_eq_one.mp (by change totC a = 1; rw [htot_eq, hpa, hnpa])
    have hQ_mem : Q ∈ normalizedFactors (Ideal.span {(a : 𝓞 K1g)}) :=
      hQ ▸ Multiset.mem_singleton_self Q
    have hQ_prime := prime_of_normalized_factor Q hQ_mem
    have hQ_eq : Ideal.span {(a : 𝓞 K1g)} = Q := by
      have hp' := Ideal.prod_normalizedFactors_eq_self (hsp0 a ha_irr.ne_zero)
      rw [hQ, Multiset.prod_singleton] at hp'; exact hp'.symm
    have ha_prime : Prime (a : 𝓞 K1g) :=
      (Ideal.span_singleton_prime (Subtype.coe_ne_coe.mpr ha_irr.ne_zero)).mp
        (hQ_eq ▸ Ideal.isPrime_of_prime hQ_prime)
    have hQP_ne : Q ≠ P := fun heq ↦ by
      have h1 : pC a = 1 := by dsimp only [pC]; rw [hQ, heq, Multiset.count_singleton]; simp
      omega
    have hcop : IsCoprime (a : 𝓞 K1g) (p : 𝓞 K1g) := by
      have hcop_I : Ideal.span {(a : 𝓞 K1g)} ⊔ P = ⊤ :=
        hQ_eq ▸ ((Ideal.isPrime_of_prime hQ_prime).isMaximal hQ_prime.ne_zero).coprime_of_ne
          hP_max hQP_ne
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop_I)
      obtain ⟨u', hu'⟩ := Ideal.mem_span_singleton.mp hu
      obtain ⟨v', hv'⟩ := Ideal.mem_span_singleton.mp hv
      exact ⟨u', v', by linear_combination huv - hu' - hv'⟩
    have hdvd : (a : 𝓞 K1g) ∣ (x : 𝓞 K1g) :=
      map_dvd O.toRingOfIntegers.val (h₁.2.dvd_iff_dvd_right.mp (Multiset.dvd_prod ha_mem))
    obtain ⟨b, hb_mem, hassoc⟩ :=
      associated_mem_of_isIrreducibleFactorization_quadraticSuborder hp x ha_prime a.2 hcop
        hdvd h₂
    let L₁' := L₁.erase a; let L₂' := L₂.erase b
    have hL₁_eq : a ::ₘ L₁' = L₁ := Multiset.cons_erase ha_mem
    have hL₂_eq : b ::ₘ L₂' = L₂ := Multiset.cons_erase hb_mem
    let x' : O.toRingOfIntegers := L₁'.prod
    have h₁' : IsIrreducibleFactorization x' L₁' :=
      ⟨fun c hc ↦ h₁.1 c (hL₁_eq ▸ Multiset.mem_cons_of_mem hc), Associated.refl _⟩
    have hx'0 : x' ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (h₁'.1 0 h0).ne_zero rfl
    have hprod_eq : Associated (a * L₁'.prod) (a * L₂'.prod) := by
      have h12 : Associated (a * L₁'.prod) (b * L₂'.prod) := by
        rw [← Multiset.prod_cons, hL₁_eq, ← Multiset.prod_cons, hL₂_eq]
        exact h₁.2.trans h₂.2.symm
      exact h12.trans (hassoc.mul_right L₂'.prod)
    obtain ⟨u, hu⟩ := hprod_eq
    have hih := ih L₁'.card (by rw [← hL₁_eq, Multiset.card_cons] at hn; omega) x' L₁' L₂'
      rfl hx'0 h₁' ⟨fun c hc ↦ h₂.1 c (hL₂_eq ▸ Multiset.mem_cons_of_mem hc),
        Associated.symm ⟨u, mul_left_cancel₀ ha_irr.ne_zero (by rw [← mul_assoc, hu])⟩⟩
    rw [← hL₁_eq, ← hL₂_eq, Multiset.card_cons, Multiset.card_cons, mul_add, mul_add,
      mul_one, mul_one]
    have h4 : 4 ≤ p + 3 := by have := hp.two_le; omega
    omega
  · push Not at hex
    have hlow : 2 * L₁.card ≤ 2 * pC x + npC x := by
      have hge := two_mul_card_le_sum_map (fun a ↦ 2 * pC a + npC a) L₁ fun a ha ↦ by
        have ha_irr := h₁.1 a ha
        have haIu : ¬ IsUnit (Ideal.span {(a : 𝓞 K1g)}) := fun hu ↦ ha_irr.not_isUnit
          ((order_isUnit_coe_iff O a).mp
            (Ideal.span_singleton_eq_top.mp (Ideal.isUnit_iff.mp hu)))
        obtain ⟨Q, hQ⟩ := exists_mem_normalizedFactors (hsp0 a ha_irr.ne_zero) haIu
        have hpos : 0 < pC a + npC a := by
          rw [← htot_eq]; exact Multiset.card_pos_iff_exists_mem.mpr ⟨Q, hQ⟩
        have := hpC_le ha_irr; have := hex a ha; omega
      have hmap := multiset_sum_linear pC npC 2 1 L₁; simp only [one_mul] at hmap
      rw [hmap, sum_count_nf_span O h₁ P, hsum_np h₁] at hge; exact hge
    have hhigh : 4 * pC x + 2 * npC x ≤ (p + 3) * L₂.card := by
      have hle := sum_map_le_mul_card (fun b ↦ 4 * pC b + 2 * npC b) (p + 3) L₂ fun b hb ↦ by
        have hb_irr := h₂.1 b hb; have hle1 := hpC_le hb_irr
        rcases Nat.eq_zero_or_pos (pC b) with h0 | _
        · have := hnpC_zero hb_irr h0; omega
        · have := hnpC_one hb_irr (by omega); have hp1 : 1 ≤ p := hp.one_lt.le; omega
      rw [multiset_sum_linear pC npC 4 2 L₂, sum_count_nf_span O h₂ P, hsum_np h₂] at hle
      exact hle
    omega

end Example38GeneralPrivate

/-- **Example 3.8**: for every rational prime `p ≡ 3 (mod 4)`, the elasticity of the Gaussian
suborder $\mathbb{Z}[pi]$ equals $\frac{p + 3}{4}$. -/
theorem monoidElasticity_quadraticSuborder_neg_one_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    have _ : NeZero p := ⟨hp.ne_zero⟩
    monoidElasticity (quadraticSuborder (-1) p).toRingOfIntegers = ((p : ℝ≥0∞) + 3) / 4 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let K := QuadraticAlgebra ℚ ((-1 : ℤ) : ℚ) 0; let O := quadraticSuborder (-1) p
  let P : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K)}
  have hP_max : P.IsMaximal := isMaximal_span_natCast_gaussian_of_mod_four_eq_three hp hp4
  have hp_prime : Prime (p : 𝓞 K) := prime_natCast_gaussian_of_mod_four_eq_three hp hp4
  have hp_mem : (p : 𝓞 K) ∈ O.conductor :=
    (conductor_intAddMulOrder (_root_.QuadraticAlgebra.finrank_eq_two ((-1 : ℤ) : ℚ) 0) p) ▸
      Ideal.mem_span_singleton_self _
  refine le_antisymm ?_ ?_
  · rw [monoidElasticity_le_iff]; intro x hx0 _; rw [elementElasticity_le_iff]
    rintro _ ⟨L₁, h₁, rfl⟩ _ ⟨L₂, h₂, rfl⟩
    have hineq := upper_bound_gaussian_mod_four_eq_three hp hp4 L₁.card x L₁ L₂ rfl hx0 h₁ h₂
    by_cases hm0 : L₂.card = 0
    · rw [hm0, mul_zero] at hineq; have hn0 : L₁.card = 0 := by omega
      rw [hm0, hn0]; simp
    · simpa [Nat.cast_add] using ennreal_div_le_div hm0 (by decide) hineq
  · let _ : Finite (𝓞 K ⧸ P) := finite_quotient_span_natCast_ringOfIntegers (-1) p
    let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    let _ : Nontrivial (𝓞 K ⧸ P) := inferInstance
    let iRes := gaussianIMod p
    let H : Subgroup (𝓞 K ⧸ P)ˣ := primeSubfieldUnitsSubgroup (-1) p ⊔ Subgroup.zpowers iRes
    have _ : IsCyclic (𝓞 K ⧸ P)ˣ := inferInstance
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (𝓞 K ⧸ P)ˣ)
    obtain ⟨γ, hγ_prime, hγmk⟩ := prime_lift_quot_unit hp_prime g
    let hK : Module.finrank ℚ K = 2 := _root_.QuadraticAlgebra.finrank_eq_two _ _
    have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
    obtain ⟨σ₀, hσ₀⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one ℚ K
    let σ : 𝓞 K ≃+* 𝓞 K := (RingOfIntegers.mapAlgEquiv σ₀).toRingEquiv
    let γbar : 𝓞 K := σ γ
    have hγbar_prime : Prime γbar := (MulEquiv.prime_iff σ.toMulEquiv).mpr hγ_prime
    have hord_gBar : orderOf (QuotientGroup.mk' H g) = (p + 1) / 2 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers fun q ↦ by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨k, hk⟩ := hg u
        dsimp only at hk
        exact ⟨k, by change (QuotientGroup.mk' H g) ^ k = _; rw [← map_zpow, hk]; rfl⟩,
        card_quotient_gaussianIMod_subgroup hp hp4]
    let m : ℕ := (p - 1) / 2; have hm_pos : 0 < m := by omega
    have hneg1_H : (-1 : (𝓞 K ⧸ P)ˣ) ∈ H :=
      Subgroup.mem_sup_left ((mem_primeSubfieldUnitsSubgroup_iff hp).mpr
        ⟨-1, by simp only [map_neg, map_one]; rfl⟩)
    have hunits (u : (𝓞 K)ˣ) : ∃ q ∈ H, Ideal.Quotient.mk P (u : 𝓞 K) = (q : _) := by
      rcases gaussian_unit_classification u with rfl | rfl | hu | hu
      · exact ⟨1, H.one_mem, by simp⟩
      · exact ⟨-1, hneg1_H, by rw [Units.val_neg, Units.val_one, map_neg, map_one]; rfl⟩
      · exact ⟨iRes, Subgroup.mem_sup_right (Subgroup.mem_zpowers iRes), hu ▸ rfl⟩
      · exact ⟨-iRes, (neg_one_mul iRes) ▸
          H.mul_mem hneg1_H (Subgroup.mem_sup_right (Subgroup.mem_zpowers iRes)),
          by rw [hu, map_neg]; rfl⟩
    have hno_γ : ¬ HasUnitSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) (fun _ : Fin m ↦ γ) := by
      rw [hasUnitSubsetSubprod_iff]; rintro ⟨u, S, hSne, hSmem⟩
      rw [SetLike.mem_coe, mem_quadraticSuborder_iff_mk_mem_primeSubring] at hSmem
      obtain ⟨qu, hquH, hqumk⟩ := hunits u
      have hmk : Ideal.Quotient.mk P ((u : 𝓞 K) * ∏ _ ∈ S, γ) =
          ((qu * g ^ S.card : (𝓞 K ⧸ P)ˣ) : 𝓞 K ⧸ P) := by
        rw [map_mul, Finset.prod_const, map_pow, hqumk, hγmk, Units.val_mul,
          Units.val_pow_eq_pow_val]
      have hHmem : g ^ S.card ∈ H := by
        have h1 := H.mul_mem (H.inv_mem hquH) (Subgroup.mem_sup_left
          ((mem_primeSubfieldUnitsSubgroup_iff hp).mpr (by rw [← hmk]; exact hSmem)))
        rwa [inv_mul_cancel_left] at h1
      have hdvd : (p + 1) / 2 ∣ S.card := hord_gBar ▸ orderOf_dvd_of_pow_eq_one (by
        rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hHmem)
      have := Nat.le_of_dvd (Finset.card_pos.mpr hSne) hdvd
      have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m); omega
    have hno_γbar :
        ¬ HasUnitSubsetSubprod (O.toRingOfIntegers : Set (𝓞 K)) (fun _ : Fin m ↦ γbar) := by
      intro hsub; rcases hasUnitSubsetSubprod_iff.mp hsub with ⟨u, S, hSne, hSmem⟩
      have hmap : σ.symm ((u : 𝓞 K) * ∏ _ ∈ S, γbar) =
          ((Units.map σ.symm.toMonoidHom u : (𝓞 K)ˣ) : 𝓞 K) * ∏ _ ∈ S, γ := by
        rw [map_mul, Finset.prod_const, Finset.prod_const, map_pow, σ.symm_apply_apply γ]; rfl
      exact hno_γ (hasUnitSubsetSubprod_iff.mpr ⟨_, S, hSne, hmap ▸
        ((isGaloisInvariant_intAddMulOrder p).mapAlgEquiv_mem_toRingOfIntegers_iff
          σ₀.symm).mpr hSmem⟩)
    let a₁ : O.toRingOfIntegers :=
      ⟨(p : 𝓞 K) * ∏ _ : Fin m, γ, conductor_mul_mem_toRingOfIntegers hp_mem _⟩
    let a₂ : O.toRingOfIntegers :=
      ⟨(p : 𝓞 K) * ∏ _ : Fin m, γbar, conductor_mul_mem_toRingOfIntegers hp_mem _⟩
    have ha₁_irr : Irreducible a₁ :=
      (irreducible_mul_prod_iff_not_hasUnitSubsetSubprod classNumber_neg_one_eq_one O
        (isIrreducibleProd_iff.mpr fun _ ↦ hγ_prime.irreducible) hp_mem hp_prime.irreducible).mpr
        hno_γ
    have ha₂_irr : Irreducible a₂ :=
      (irreducible_mul_prod_iff_not_hasUnitSubsetSubprod classNumber_neg_one_eq_one O
        (isIrreducibleProd_iff.mpr fun _ ↦ hγbar_prime.irreducible) hp_mem
        hp_prime.irreducible).mpr hno_γbar
    let pO : O.toRingOfIntegers := ⟨p, O.conductor_le_toRingOfIntegers hp_mem⟩
    have hpO_irr : Irreducible pO := irreducible_order_of_irreducible O hp_prime.irreducible _
    have hnorm_γ : γ * γbar = (Algebra.norm ℤ γ : 𝓞 K) := RingOfIntegers.coe_injective <| by
      change (γ : K) * σ₀ (γ : K) = _
      rw [← Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K hσ₀ (γ : K),
        ← Algebra.coe_norm_int]
      exact (map_intCast (algebraMap (𝓞 K) K) _).symm
    let nγ : O.toRingOfIntegers := ⟨γ * γbar, hnorm_γ ▸ O.toRingOfIntegers.algebraMap_mem _⟩
    have hnγ_irr : Irreducible nγ := by
      refine ⟨fun hu ↦ hγ_prime.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right γ γbar)
        ((order_isUnit_coe_iff O nγ).mpr hu)), fun x y hxy ↦ ?_⟩
      by_contra! hnu; rcases hnu with ⟨hxu, hyu⟩
      have hprod : (x : 𝓞 K) * (y : 𝓞 K) = γ * γbar := congrArg Subtype.val hxy.symm
      have hstep {z w : O.toRingOfIntegers} (hwu : ¬ IsUnit w)
          (hzw : (z : 𝓞 K) * (w : 𝓞 K) = γ * γbar) (hd : γ ∣ (z : 𝓞 K)) : False := by
        obtain ⟨c, hc⟩ := hd
        have hcw : c * (w : 𝓞 K) = γbar :=
          mul_left_cancel₀ hγ_prime.ne_zero (by rw [← mul_assoc, ← hc, hzw])
        have hcu : IsUnit c := (hγbar_prime.irreducible.isUnit_or_isUnit hcw.symm).resolve_right
          (mt (order_isUnit_coe_iff O w).mp hwu)
        exact hno_γ (hasUnitSubsetSubprod_iff.mpr ⟨hcu.unit, {⟨0, hm_pos⟩},
          Finset.singleton_nonempty _, by
          rw [Finset.prod_singleton, IsUnit.unit_spec, mul_comm, ← hc]; exact z.2⟩)
      exact (hγ_prime.dvd_or_dvd ⟨γbar, hprod⟩).elim (hstep hyu hprod)
        (hstep hxu (mul_comm (x : 𝓞 K) (y : 𝓞 K) ▸ hprod))
    have hprod_eq : a₁ * a₂ = pO ^ 2 * nγ ^ m := Subtype.ext <| by
      change ((p : 𝓞 K) * ∏ _ : Fin m, γ) * ((p : 𝓞 K) * ∏ _ : Fin m, γbar) =
        (p : 𝓞 K) ^ 2 * (γ * γbar) ^ m
      rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    have h2mem : 2 ∈ factorizationLengths (a₁ * a₂) :=
      mem_factorizationLengths_iff.mpr ⟨a₁ ::ₘ {a₂}, ⟨fun c hc ↦ by
        rcases Multiset.mem_cons.mp hc with rfl | hc'
        · exact ha₁_irr
        · rw [Multiset.mem_singleton.mp hc']; exact ha₂_irr,
        by rw [Multiset.prod_cons, Multiset.prod_singleton]; exact Associated.refl _⟩, by
        rw [Multiset.card_cons, Multiset.card_singleton]⟩
    have hm2mem : 2 + m ∈ factorizationLengths (a₁ * a₂) :=
      mem_factorizationLengths_iff.mpr ⟨pO ::ₘ pO ::ₘ Multiset.replicate m nγ, ⟨fun c hc ↦ by
        simp only [Multiset.mem_cons, Multiset.mem_replicate] at hc
        rcases hc with rfl | rfl | ⟨_, rfl⟩ <;> assumption,
        by rw [Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_replicate, ← mul_assoc, ← sq,
          hprod_eq]; exact Associated.refl _⟩,
        by simp only [Multiset.card_cons, Multiset.card_replicate]; ring⟩
    have hm_nat : 2 * (2 + m) = p + 3 := by dsimp only [m]; omega
    refine ((le_trans ?_ (div_le_elementElasticity hm2mem h2mem)).trans
      (elementElasticity_le_monoidElasticity (mul_ne_zero ha₁_irr.ne_zero ha₂_irr.ne_zero)
        fun hu ↦ ha₁_irr.not_isUnit (isUnit_of_dvd_unit (dvd_mul_right a₁ a₂) hu)))
    simpa [Nat.cast_add] using ennreal_div_le_div (by decide) (by decide)
      (by omega : 2 * (p + 3) ≤ (2 + m) * 4)

/-- Subalgebra form of Example 3.8: for every prime `p ≡ 3 (mod 4)`,
`monoidElasticity (quadraticSuborder (-1) p).toSubalgebra = (p + 3) / 4`. -/
theorem monoidElasticity_toSubalgebra_quadraticSuborder_neg_one_of_mod_four_eq_three {p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    have _ : NeZero p := ⟨hp.ne_zero⟩
    monoidElasticity (quadraticSuborder (-1) p).toSubalgebra = ((p : ℝ≥0∞) + 3) / 4 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  have _ : NeZero p := ⟨hp.ne_zero⟩; rw [← monoidElasticity_toRingOfIntegers_eq]
  exact monoidElasticity_quadraticSuborder_neg_one_of_mod_four_eq_three hp hp4

/-- Corollary (`p = 3`): $\rho(\mathbb{Z}[3i]) = 3 / 2$ (affirming Example 2.5). -/
theorem monoidElasticity_quadraticSuborder_neg_one_three :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    monoidElasticity (quadraticSuborder (-1) 3).toRingOfIntegers = 3 / 2 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  rw [monoidElasticity_quadraticSuborder_neg_one_of_mod_four_eq_three (by decide) (by decide),
    ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Subalgebra form at `p = 3`: $\rho(\mathbb{Z}[3i]) = 3 / 2$. -/
theorem monoidElasticity_toSubalgebra_quadraticSuborder_neg_one_three :
    let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
    monoidElasticity (quadraticSuborder (-1) 3).toSubalgebra = 3 / 2 := by
  dsimp only; let _ : Fact (¬ IsSquare (-1 : ℤ)) := fact_not_isSquare_neg_one
  rw [← monoidElasticity_toRingOfIntegers_eq]
  exact monoidElasticity_quadraticSuborder_neg_one_three

end Example38General

end Papers.arxiv_2506_13532
