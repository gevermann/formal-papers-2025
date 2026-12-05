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

public import PaperLib.RingTheory.DedekindDomain.CarlitzElasticity
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Papers.arxiv_2506_13532.DavenportDefs
public import TauCeti.NumberTheory.NumberField.Global.Orders.Basic

import PaperLib.NumberTheory.ClassFieldHecke.RayClassDensity

/-!
# Rings of Integers, Carlitz–Narkiewicz–Valenza Formulas, and Number Field Orders

Results connecting the class number, Davenport constant, and elasticity of rings of integers
`𝓞 K`, together with unit, bounded-factorization, non-field, and generalized-Davenport
properties of arbitrary number field orders `O : NumberFieldOrder K` (`arXiv:2506.13532v4`,
Section 1).

## Main declarations

* `primeIdealClass_surjective`, `monoidElasticity_ringOfIntegers_eq_max_davenportConst`,
  `monoidElasticity_ringOfIntegers_eq_davenportConst_div_two`,
  `monoidElasticity_ringOfIntegers_eq_davenportConstant_div_two`,
  `uniqueFactorizationMonoid_iff_classNumber_eq_one`,
  `monoidElasticity_ringOfIntegers_eq_one_of_classNumber_eq_one`,
  `isHalfFactorialMonoid_iff_classNumber_le_two`,
  `monoidElasticity_ringOfIntegers_eq_one_iff_classNumber_le_two`.
* `order_isUnit_coe_iff`, `order_isUnit_ringOfIntegers_iff`,
  `isBoundedFactorizationMonoid_toRingOfIntegers`, `isBoundedFactorizationMonoid_toSubalgebra`,
  `not_isField_toSubalgebra`, `not_isField_toRingOfIntegers`,
  `monoidElasticity_toRingOfIntegers_eq`, `orderClosureDavenportConstant`,
  `orderClosureDavenportConstant_eq_toSubalgebra`,
  `orderClosureDavenportConstant_eq_toRingOfIntegers`.

## Source correspondence

* `arXiv:2506.13532v4`, Section 1, Theorem 1.4 & Carlitz/UFD remarks (`main.tex` lines 515–523):
  `primeIdealClass_surjective`, `monoidElasticity_ringOfIntegers_eq_max_davenportConst`,
  `monoidElasticity_ringOfIntegers_eq_davenportConst_div_two`,
  `monoidElasticity_ringOfIntegers_eq_davenportConstant_div_two`,
  `uniqueFactorizationMonoid_iff_classNumber_eq_one`,
  `monoidElasticity_ringOfIntegers_eq_one_of_classNumber_eq_one`,
  `isHalfFactorialMonoid_iff_classNumber_le_two`,
  `monoidElasticity_ringOfIntegers_eq_one_iff_classNumber_le_two`.
* `arXiv:2506.13532v4`, Section 1, Definition 1.7 specialization (`main.tex` lines 550–558):
  `order_isUnit_coe_iff`, `order_isUnit_ringOfIntegers_iff`,
  `isBoundedFactorizationMonoid_toRingOfIntegers`, `isBoundedFactorizationMonoid_toSubalgebra`,
  `not_isField_toSubalgebra`, `not_isField_toRingOfIntegers`,
  `monoidElasticity_toRingOfIntegers_eq`, `orderClosureDavenportConstant`,
  `orderClosureDavenportConstant_eq_toSubalgebra`,
  `orderClosureDavenportConstant_eq_toRingOfIntegers`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_13532

open _root_.NumberField
open TauCeti.GlobalNumberFields
open scoped ENNReal _root_.NumberField nonZeroDivisors

/-! ### 1. Valenza–Narkiewicz and Carlitz theorems for rings of integers -/

private theorem primeIdealClass_surjective_typeZero {K₀ : Type} [Field K₀] [NumberField K₀] :
    Function.Surjective (IsDedekindDomain.HeightOneSpectrum.primeIdealClass (R := 𝓞 K₀)) := by
  intro c
  obtain ⟨v, hv⟩ := (TauCeti.ClassFieldTheory.infinite_classGroupPrimeSet (K := K₀)
    (Additive.toMul c)).nonempty
  refine ⟨v, ?_⟩
  rw [IsDedekindDomain.HeightOneSpectrum.primeIdealClass_def]
  exact congrArg Additive.ofMul ((TauCeti.ClassFieldTheory.mem_classGroupPrimeSet_iff).mp hv)

private lemma ideal_map_symm_map {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal S) : (I.map (e.symm : S →+* R)).map (e : R →+* S) = I := by
  rw [Ideal.map_map]
  have hcomp : (e : R →+* S).comp (e.symm : S →+* R) = RingHom.id S := by ext x; simp
  rw [hcomp, Ideal.map_id]

private theorem primeIdealClass_surjective_of_ringEquiv {R S : Type*} [CommRing R]
    [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S] (e : R ≃+* S)
    (hR : Function.Surjective (IsDedekindDomain.HeightOneSpectrum.primeIdealClass (R := R))) :
    Function.Surjective (IsDedekindDomain.HeightOneSpectrum.primeIdealClass (R := S)) := by
  intro c
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (R := S) (Additive.toMul c)
  have hI0 : (I : Ideal S) ≠ ⊥ := mem_nonZeroDivisors_iff_ne_zero.mp I.2
  let I₀ : Ideal R := (I : Ideal S).map (e.symm : S →+* R)
  have hI₀0 : I₀ ≠ ⊥ := fun hbot ↦ hI0 <| by
    rw [← ideal_map_symm_map e (I : Ideal S)]
    exact (congrArg (Ideal.map (e : R →+* S)) hbot).trans Ideal.map_bot
  obtain ⟨v₀, hv₀⟩ := hR (Additive.ofMul (ClassGroup.mk0 ⟨I₀, mem_nonZeroDivisors_of_ne_zero hI₀0⟩))
  rw [IsDedekindDomain.HeightOneSpectrum.primeIdealClass_def] at hv₀
  obtain ⟨x, y, hx0, hy0, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.mp (Additive.ofMul.injective hv₀)
  have hv_ne_bot : v₀.asIdeal.map (e : R →+* S) ≠ ⊥ := fun hbot ↦ v₀.ne_bot <| by
    rw [← ideal_map_symm_map e.symm v₀.asIdeal]
    exact (congrArg (Ideal.map (e.symm : S →+* R)) hbot).trans Ideal.map_bot
  refine ⟨⟨v₀.asIdeal.map (e : R →+* S), Ideal.map_isPrime_of_equiv e, hv_ne_bot⟩, ?_⟩
  rw [IsDedekindDomain.HeightOneSpectrum.primeIdealClass_def]
  apply Additive.toMul.injective
  rw [toMul_ofMul, ← hI, ClassGroup.mk0_eq_mk0_iff]
  refine ⟨e x, e y, (map_ne_zero_iff e e.injective).mpr hx0,
    (map_ne_zero_iff e e.injective).mpr hy0, ?_⟩
  have hmapped := congrArg (Ideal.map (e : R →+* S)) hxy
  simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, I₀] at hmapped
  rwa [ideal_map_symm_map e (I : Ideal S)] at hmapped

section ArbitraryUniverse

variable {K : Type*} [Field K] [NumberField K]

/-- Every ideal class in the class group of the ring of integers `𝓞 K` of any number field `K`
contains a height-one prime ideal. -/
theorem primeIdealClass_surjective :
    Function.Surjective (IsDedekindDomain.HeightOneSpectrum.primeIdealClass (R := 𝓞 K)) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hα_int : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have : Fact (Irreducible (minpoly ℚ α)) := ⟨minpoly.irreducible hα_int⟩
  let K₀ : Type := AdjoinRoot (minpoly ℚ α)
  let eK : K₀ ≃ₐ[ℚ] K :=
    (IntermediateField.adjoinRootEquivAdjoin ℚ hα_int).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have : FiniteDimensional ℚ K₀ := eK.symm.toLinearEquiv.finiteDimensional
  have : NumberField K₀ := ⟨⟩
  exact primeIdealClass_surjective_of_ringEquiv (RingOfIntegers.mapAlgEquiv eK).toRingEquiv
    (primeIdealClass_surjective_typeZero (K₀ := K₀))

private lemma natCard_classGroup_eq_classNumber :
    Nat.card (ClassGroup (𝓞 K)) = NumberField.classNumber K := by
  rw [NumberField.classNumber, Nat.card_eq_fintype_card]

/-- Valenza–Narkiewicz formula for the ring of integers `𝓞 K` of any number field `K`:
`ρ(𝓞 K) = max 1 (D(Cl(𝓞 K)) / 2)`. -/
theorem monoidElasticity_ringOfIntegers_eq_max_davenportConst :
    monoidElasticity (𝓞 K) =
      max 1 ((davenportConst (Additive (ClassGroup (𝓞 K))) : ℝ≥0∞) / 2) :=
  IsDedekindDomain.monoidElasticity_eq_max_davenportConst_of_surjective primeIdealClass_surjective

/-- For any number field `K` with class number `h > 1`, the elasticity of `𝓞 K` equals
`D(Cl(𝓞 K)) / 2` (in terms of `davenportConst`). -/
theorem monoidElasticity_ringOfIntegers_eq_davenportConst_div_two
    (h : 1 < NumberField.classNumber K) :
    monoidElasticity (𝓞 K) =
      (davenportConst (Additive (ClassGroup (𝓞 K))) : ℝ≥0∞) / 2 := by
  rw [monoidElasticity_ringOfIntegers_eq_max_davenportConst, max_eq_right]
  have hne1 : davenportConst (Additive (ClassGroup (𝓞 K))) ≠ 1 := by
    rw [ne_eq, davenportConst_eq_one_iff_card_eq_one, Nat.card_congr Additive.toMul,
      natCard_classGroup_eq_classNumber]; omega
  have hpos := davenportConst_pos (Additive (ClassGroup (𝓞 K)))
  rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), one_mul]
  exact_mod_cast (by omega : 2 ≤ davenportConst (Additive (ClassGroup (𝓞 K))))

/-- For any number field `K` with class number `h > 1`, the elasticity of `𝓞 K` equals
`D(Cl(𝓞 K)) / 2` (in terms of `AddCommGroup.davenportConstant`). -/
theorem monoidElasticity_ringOfIntegers_eq_davenportConstant_div_two
    (h : 1 < NumberField.classNumber K) :
    monoidElasticity (𝓞 K) =
      (AddCommGroup.davenportConstant (Additive (ClassGroup (𝓞 K))) : ℝ≥0∞) / 2 := by
  rw [monoidElasticity_ringOfIntegers_eq_davenportConst_div_two h,
    davenportConst_eq_davenportConstant]

/-- The ring of integers `𝓞 K` of a number field `K` is a unique factorization domain if and only
if the class number of `K` equals `1`. -/
theorem uniqueFactorizationMonoid_iff_classNumber_eq_one :
    UniqueFactorizationMonoid (𝓞 K) ↔ NumberField.classNumber K = 1 := by
  rw [IsDedekindDomain.uniqueFactorizationMonoid_iff_card_classGroup_eq_one,
    natCard_classGroup_eq_classNumber]

/-- If a number field `K` has class number `1`, then `𝓞 K` has elasticity `1`. -/
theorem monoidElasticity_ringOfIntegers_eq_one_of_classNumber_eq_one
    (h : NumberField.classNumber K = 1) :
    monoidElasticity (𝓞 K) = 1 := by
  have hD1 : davenportConst (Additive (ClassGroup (𝓞 K))) = 1 := by
    rw [davenportConst_eq_one_iff_card_eq_one, Nat.card_congr Additive.toMul,
      natCard_classGroup_eq_classNumber]; exact h
  rw [monoidElasticity_ringOfIntegers_eq_max_davenportConst, hD1, Nat.cast_one, max_eq_left]
  exact ENNReal.half_le_self

/-- Carlitz's theorem for number fields: `𝓞 K` is a half-factorial domain if and only if the class
number of `K` is at most `2`. -/
theorem isHalfFactorialMonoid_iff_classNumber_le_two :
    IsHalfFactorialMonoid (𝓞 K) ↔ NumberField.classNumber K ≤ 2 := by
  rw [IsDedekindDomain.isHalfFactorialMonoid_iff_card_classGroup_le_two_of_surjective
      primeIdealClass_surjective, natCard_classGroup_eq_classNumber]

/-- Elasticity form of Carlitz's theorem for number fields: `ρ(𝓞 K) = 1` if and only if the class
number of `K` is at most `2`. -/
theorem monoidElasticity_ringOfIntegers_eq_one_iff_classNumber_le_two :
    monoidElasticity (𝓞 K) = 1 ↔ NumberField.classNumber K ≤ 2 := by
  have hnotField : ¬ IsField (𝓞 K) := (primeIdealClass_surjective (K := K) 0).choose.not_isField
  rw [← IsDedekindDomain.isHalfFactorialMonoid_iff_monoidElasticity_eq_one hnotField,
    isHalfFactorialMonoid_iff_classNumber_le_two]

end ArbitraryUniverse

/-! ### 2. Units, bounded factorization, and generalized Davenport constants of orders -/

section NumberFieldOrders

variable {K : Type*} [Field K] [NumberField K]

/-- An element `x` of `O.toRingOfIntegers` is a unit iff its image in `𝓞 K` is a unit. -/
theorem order_isUnit_coe_iff (O : NumberFieldOrder K) (x : O.toRingOfIntegers) :
    IsUnit (x : 𝓞 K) ↔ IsUnit x := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu.map O.toRingOfIntegers.val⟩
  obtain ⟨u, hu⟩ := hu
  let y : 𝓞 K := (↑u⁻¹ : 𝓞 K)
  have hxy : (x : 𝓞 K) * y = 1 := by rw [← hu]; exact u.mul_inv
  obtain ⟨p, hpmonic, hpeval⟩ := IsIntegral.of_finite ℤ y
  have hp_deg_pos : 1 ≤ p.natDegree := by
    by_contra! h0
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hpmonic (by omega)
    rw [hp1, Polynomial.eval₂_one] at hpeval; exact one_ne_zero hpeval
  have hsum : y ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, algebraMap ℤ (𝓞 K) (p.coeff i) * y ^ i = 0 := by
    have h1 := p.eval₂_eq_sum_range (algebraMap ℤ (𝓞 K)) y
    rw [Finset.sum_range_succ, hpmonic.coeff_natDegree, map_one, one_mul, add_comm] at h1
    rw [← h1]; exact hpeval
  have hmul := congrArg ((x : 𝓞 K) ^ (p.natDegree - 1) * ·) hsum
  rw [mul_zero, mul_add, Finset.mul_sum] at hmul
  have hlead : (x : 𝓞 K) ^ (p.natDegree - 1) * y ^ p.natDegree = y := by
    have hexp : p.natDegree = (p.natDegree - 1) + 1 := by omega
    calc
      (x : 𝓞 K) ^ (p.natDegree - 1) * y ^ p.natDegree
          = (x : 𝓞 K) ^ (p.natDegree - 1) * (y ^ (p.natDegree - 1) * y) := by
            nth_rw 2 [hexp]; rw [pow_succ]
      _ = ((x : 𝓞 K) * y) ^ (p.natDegree - 1) * y := by rw [← mul_assoc, ← mul_pow]
      _ = y := by rw [hxy, one_pow, one_mul]
  have hmem_sum : ∑ i ∈ Finset.range p.natDegree,
      (x : 𝓞 K) ^ (p.natDegree - 1) * (algebraMap ℤ (𝓞 K) (p.coeff i) * y ^ i) ∈
        O.toRingOfIntegers := by
    refine Subalgebra.sum_mem O.toRingOfIntegers fun i hi ↦ ?_
    have hilt : i < p.natDegree := Finset.mem_range.mp hi
    have hexp : p.natDegree - 1 = (p.natDegree - 1 - i) + i := by omega
    have hterm : (x : 𝓞 K) ^ (p.natDegree - 1) * (algebraMap ℤ (𝓞 K) (p.coeff i) * y ^ i) =
        algebraMap ℤ (𝓞 K) (p.coeff i) * (x : 𝓞 K) ^ (p.natDegree - 1 - i) := by
      calc
        (x : 𝓞 K) ^ (p.natDegree - 1) * (algebraMap ℤ (𝓞 K) (p.coeff i) * y ^ i)
            = algebraMap ℤ (𝓞 K) (p.coeff i) *
                ((x : 𝓞 K) ^ ((p.natDegree - 1 - i) + i) * y ^ i) := by rw [← hexp]; ring
        _ = algebraMap ℤ (𝓞 K) (p.coeff i) *
                ((x : 𝓞 K) ^ (p.natDegree - 1 - i) * ((x : 𝓞 K) * y) ^ i) := by
              rw [pow_add, mul_assoc, ← mul_pow]
        _ = algebraMap ℤ (𝓞 K) (p.coeff i) * (x : 𝓞 K) ^ (p.natDegree - 1 - i) := by
              rw [hxy, one_pow, mul_one]
    rw [hterm]
    exact O.toRingOfIntegers.mul_mem (O.toRingOfIntegers.algebraMap_mem (p.coeff i))
      (O.toRingOfIntegers.pow_mem x.2 _)
  have hy_mem : y ∈ O.toRingOfIntegers := by
    rw [hlead] at hmul; rw [eq_neg_of_add_eq_zero_left hmul]
    exact O.toRingOfIntegers.neg_mem hmem_sum
  exact isUnit_iff_exists_inv.mpr ⟨⟨y, hy_mem⟩, Subtype.ext hxy⟩

/-- An element `x` of `O.toSubalgebra` is a unit iff it is a unit in `𝓞 K`. -/
theorem order_isUnit_ringOfIntegers_iff (O : NumberFieldOrder K) (x : O.toSubalgebra) :
    IsUnit (⟨x, O.le_ringOfIntegers x.2⟩ : 𝓞 K) ↔ IsUnit x := by
  have h1 : IsUnit ((O.toRingOfIntegersEquiv.symm x : O.toRingOfIntegers) : 𝓞 K) ↔
      IsUnit (O.toRingOfIntegersEquiv.symm x) := order_isUnit_coe_iff O _
  have hcoe : ((O.toRingOfIntegersEquiv.symm x : O.toRingOfIntegers) : 𝓞 K) =
      (⟨x, O.le_ringOfIntegers x.2⟩ : 𝓞 K) := Subtype.ext (O.coe_toRingOfIntegersEquiv_symm x)
  rw [hcoe] at h1
  exact h1.trans (MulEquiv.isUnit_map O.toRingOfIntegersEquiv.symm.toMulEquiv)

private noncomputable def idealFactorCount (O : NumberFieldOrder K) (a : O.toRingOfIntegers) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span ({(a : 𝓞 K)} : Set (𝓞 K)))).card

private lemma ideal_span_ne_zero (O : NumberFieldOrder K) {a : O.toRingOfIntegers}
    (ha0 : a ≠ 0) : Ideal.span ({(a : 𝓞 K)} : Set (𝓞 K)) ≠ 0 := by
  rw [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
  exact fun h ↦ ha0 (Subtype.ext h)

private lemma idealFactorCount_pos (O : NumberFieldOrder K) {a : O.toRingOfIntegers}
    (ha0 : a ≠ 0) (hau : ¬ IsUnit a) : 0 < idealFactorCount O a := by
  have hIu : ¬ IsUnit (Ideal.span ({(a : 𝓞 K)} : Set (𝓞 K))) :=
    mt Ideal.isUnit_iff.mp
      (mt Ideal.span_singleton_eq_top.mp fun hu ↦ hau ((order_isUnit_coe_iff O a).mp hu))
  obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors
    (ideal_span_ne_zero O ha0) hIu
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨P, hP⟩

private lemma idealFactorCount_mul (O : NumberFieldOrder K) {a b : O.toRingOfIntegers}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    idealFactorCount O (a * b) = idealFactorCount O a + idealFactorCount O b := by
  rw [idealFactorCount, idealFactorCount, idealFactorCount, Subalgebra.coe_mul,
    ← Ideal.span_singleton_mul_span_singleton,
    UniqueFactorizationMonoid.normalizedFactors_mul
      (ideal_span_ne_zero O ha0) (ideal_span_ne_zero O hb0), Multiset.card_add]

private lemma card_le_idealFactorCount_prod (O : NumberFieldOrder K)
    {L : Multiset O.toRingOfIntegers} (hL : ∀ p ∈ L, Irreducible p) :
    L.card ≤ idealFactorCount O L.prod := by
  induction L using Multiset.induction_on with
  | empty => exact Nat.zero_le _
  | cons p s ih =>
    have hp : Irreducible p := hL p (Multiset.mem_cons_self p s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq ↦ hL q (Multiset.mem_cons_of_mem hq)
    have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ (hs 0 h0).ne_zero rfl
    have hp_pos : 0 < idealFactorCount O p := idealFactorCount_pos O hp.ne_zero hp.not_isUnit
    rw [Multiset.prod_cons, idealFactorCount_mul O hp.ne_zero hs0, Multiset.card_cons]
    have hih := ih hs; omega

/-- Every order `O` of a number field, viewed inside `𝓞 K`, is a bounded factorization monoid. -/
theorem isBoundedFactorizationMonoid_toRingOfIntegers (O : NumberFieldOrder K) :
    IsBoundedFactorizationMonoid O.toRingOfIntegers := by
  have hwf : WfDvdMonoid O.toRingOfIntegers := by
    have hacc : ∀ (n : ℕ) (x : O.toRingOfIntegers),
        x ≠ 0 → idealFactorCount O x = n → Acc DvdNotUnit x := fun n ↦
      Nat.strong_induction_on n fun n ih x hx0 hxn ↦
        Acc.intro x fun y hyx ↦ by
          rcases hyx with ⟨hy0, c, hcu, rfl⟩
          have hc0 : c ≠ 0 := right_ne_zero_of_mul hx0
          have hc_pos : 0 < idealFactorCount O c := idealFactorCount_pos O hc0 hcu
          exact ih (idealFactorCount O y)
            (by rw [← hxn, idealFactorCount_mul O hy0 hc0]; omega) y hy0 rfl
    refine ⟨fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; exact Acc.intro 0 fun y hy ↦ hacc (idealFactorCount O y) y hy.1 rfl
    · exact hacc (idealFactorCount O x) x hx0 rfl
  refine { toIsAtomicMonoid := WfDvdMonoid.instIsAtomicMonoid, bddAbove_factorizationLengths := ?_ }
  intro a _ _
  refine ⟨idealFactorCount O a, ?_⟩
  rintro _ ⟨L, ⟨hL₁, hL₂⟩, rfl⟩
  have hspan : Ideal.span ({(L.prod : 𝓞 K)} : Set (𝓞 K)) = Ideal.span ({(a : 𝓞 K)} : Set (𝓞 K)) :=
    Ideal.span_singleton_eq_span_singleton.mpr (hL₂.map O.toRingOfIntegers.val)
  have heq : idealFactorCount O L.prod = idealFactorCount O a := by
    simp only [idealFactorCount, hspan]
  exact heq ▸ card_le_idealFactorCount_prod O hL₁

/-- Every order `O` of a number field is a bounded factorization monoid. -/
theorem isBoundedFactorizationMonoid_toSubalgebra (O : NumberFieldOrder K) :
    IsBoundedFactorizationMonoid O.toSubalgebra := by
  have _ : IsBoundedFactorizationMonoid O.toRingOfIntegers :=
    isBoundedFactorizationMonoid_toRingOfIntegers O
  exact (O.toRingOfIntegersEquiv.toMulEquiv.isBoundedFactorizationMonoid_iff).mp inferInstance

/-- No order of a number field is a field. -/
theorem not_isField_toSubalgebra (O : NumberFieldOrder K) : ¬ IsField O.toSubalgebra := by
  have : Algebra.IsIntegral ℤ O.toSubalgebra := ⟨fun x ↦ IsIntegral.of_finite ℤ x⟩
  intro hfield
  exact Int.not_isField
    ((Algebra.IsIntegral.isField_iff_isField
      (algebraMap ℤ O.toSubalgebra).injective_int).mpr hfield)

/-- No order of a number field, viewed inside `𝓞 K`, is a field. -/
theorem not_isField_toRingOfIntegers (O : NumberFieldOrder K) : ¬ IsField O.toRingOfIntegers := by
  intro hfield
  refine not_isField_toSubalgebra O ⟨exists_pair_ne O.toSubalgebra, mul_comm, fun {a} ha ↦ ?_⟩
  obtain ⟨b, hb⟩ := hfield.mul_inv_cancel
    ((map_ne_zero_iff O.toRingOfIntegersEquiv.symm O.toRingOfIntegersEquiv.symm.injective).mpr ha)
  exact ⟨O.toRingOfIntegersEquiv b, by
    simpa [map_mul] using congrArg O.toRingOfIntegersEquiv hb⟩

/-- The global elasticities of `O.toRingOfIntegers` and `O.toSubalgebra` coincide. -/
theorem monoidElasticity_toRingOfIntegers_eq (O : NumberFieldOrder K) :
    monoidElasticity O.toRingOfIntegers = monoidElasticity O.toSubalgebra :=
  O.toRingOfIntegersEquiv.toMulEquiv.monoidElasticity_congr

/-- The closure Davenport constant $\bar{D}(\mathcal{O}) := D_{\mathcal{O}}(\mathcal{O}_K)$ of a
number field order `O` inside the ring of integers `𝓞 K`. -/
noncomputable def orderClosureDavenportConstant (O : NumberFieldOrder K) : ℕ∞ :=
  generalizedDavenportConstant (O.toRingOfIntegers : Set (𝓞 K))

/-- Definitional unfolding of `orderClosureDavenportConstant`. -/
theorem orderClosureDavenportConstant_def (O : NumberFieldOrder K) :
    orderClosureDavenportConstant O =
      generalizedDavenportConstant (O.toRingOfIntegers : Set (𝓞 K)) := by rfl

/-- For any number field order `O`, `orderClosureDavenportConstant O` agrees with
`closureDavenportConstant O.toSubalgebra`. -/
theorem orderClosureDavenportConstant_eq_toSubalgebra (O : NumberFieldOrder K) :
    orderClosureDavenportConstant O = closureDavenportConstant O.toSubalgebra := by
  have : Algebra.IsIntegral ℤ O.toSubalgebra := ⟨fun x ↦ IsIntegral.of_finite ℤ x⟩
  let φ : K ≃ₐ[O.toSubalgebra] FractionRing O.toSubalgebra :=
    IsLocalization.algEquiv (nonZeroDivisors O.toSubalgebra) K (FractionRing O.toSubalgebra)
  have hmem_iff : ∀ x : K, IsIntegral ℤ x ↔ IsIntegral O.toSubalgebra (φ x) := fun x ↦ by
    have h1 : IsIntegral ℤ x ↔ IsIntegral O.toSubalgebra x :=
      ⟨fun hx ↦ hx.tower_top, fun hx ↦ isIntegral_trans (R := ℤ) (A := O.toSubalgebra) x hx⟩
    exact h1.trans ⟨fun hx ↦ hx.map φ.toAlgHom, fun hx ↦ by
      have h2 := hx.map φ.symm.toAlgHom; simpa using h2⟩
  let e : 𝓞 K ≃+* integralClosure O.toSubalgebra (FractionRing O.toSubalgebra) :=
    { toFun := fun x ↦ ⟨φ (x : K), (hmem_iff (x : K)).mp x.2⟩
      invFun := fun y ↦ ⟨φ.symm (y : FractionRing O.toSubalgebra),
        (hmem_iff _).mpr (by rw [AlgEquiv.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply (x : K))
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply (y : FractionRing O.toSubalgebra))
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul φ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _) }
  have himg : e.toMulEquiv '' (O.toRingOfIntegers : Set (𝓞 K)) =
      Set.range (algebraMap O.toSubalgebra
        (integralClosure O.toSubalgebra (FractionRing O.toSubalgebra))) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, NumberFieldOrder.mem_toRingOfIntegers,
      Set.mem_range]
    refine ⟨fun ⟨x, hxO, hxy⟩ ↦ ⟨⟨(x : K), hxO⟩, Subtype.ext ?_⟩,
      fun ⟨a, ha⟩ ↦ ⟨⟨(a : K), O.le_ringOfIntegers a.2⟩, a.2, Subtype.ext ?_⟩⟩
    · have h1 := congrArg Subtype.val hxy
      change φ (x : K) = (y : FractionRing O.toSubalgebra) at h1
      rw [← h1]; exact (φ.commutes ⟨(x : K), hxO⟩).symm
    · have h1 := congrArg Subtype.val ha
      change algebraMap O.toSubalgebra (FractionRing O.toSubalgebra) a =
        (y : FractionRing O.toSubalgebra) at h1
      change φ (a : K) = (y : FractionRing O.toSubalgebra)
      rw [← h1]; exact φ.commutes a
  rw [orderClosureDavenportConstant_def, closureDavenportConstant_def, ← himg,
    mulEquiv_generalizedDavenportConstant_image e.toMulEquiv]

/-- For any number field order `O`, `orderClosureDavenportConstant O` agrees with
`closureDavenportConstant O.toRingOfIntegers`. -/
theorem orderClosureDavenportConstant_eq_toRingOfIntegers (O : NumberFieldOrder K) :
    orderClosureDavenportConstant O = closureDavenportConstant O.toRingOfIntegers := by
  rw [orderClosureDavenportConstant_eq_toSubalgebra]
  exact ringEquiv_closureDavenportConstant_congr O.toRingOfIntegersEquiv.symm

end NumberFieldOrders

end Papers.arxiv_2506_13532
