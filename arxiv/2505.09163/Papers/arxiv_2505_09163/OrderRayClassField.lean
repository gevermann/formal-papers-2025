module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun Jung, Ja Kyung Koo, Dong Hwa Shin,
   "Inverse limits of CM points on certain Shimura varieties", arXiv:2505.09163,
   https://arxiv.org/abs/2505.09163, DOI: https://doi.org/10.1016/j.exmath.2026.125754. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_09163/README.md.
-/

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Papers.arxiv_2505_09163.Defs
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
public import TauCeti.NumberTheory.NumberField.Global.Orders.AwayConductor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Orders.Picard
public import TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.QuadraticOrder.Embedding

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Splitting
import TauCeti.NumberTheory.ClassFieldTheory.GlobalExistence.NormLimitation
import TauCeti.NumberTheory.NumberField.ArtinSymbol
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Conductor
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.Ideal.ArtinMap
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.RingTheory.FractionalIdeal.CoprimeRepresentative
import TauCeti.RingTheory.Ideal.Quotient.Semilocal

/-!
# Söhngen Ray Class Fields of Orders

This module constructs Söhngen's ray class group `I(O, N) / P₁(O, N)` and ray class field
`K_{O, N} ⊆ ℂ` for an order `O` of an imaginary quadratic field `K = ℚ(√D)` and a positive
integer `N`, proves finiteness of `I(O, N) / P₁(O, N)`, Artin reciprocity
`I(O, N) / P₁(O, N) ≃* Gal(K_{O, N} / K)`, the ramification bound outside
`ℓ N 𝓞_K`, and uniqueness for Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin, *Inverse limits of
CM points on certain Shimura varieties* (`arXiv:2505.09163`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_09163.quadOrder`: the quadratic order `O` of discriminant `D` in
  `K = imagQuadField D`.
* `Papers.arxiv_2505_09163.orderIdealsPrimeTo`,
  `Papers.arxiv_2505_09163.orderPrincipalOneSubgroup`,
  `Papers.arxiv_2505_09163.OrderRayClassGroup`,
  `Papers.arxiv_2505_09163.orderRayClassLevelMap`: Söhngen's ray class group
  `I(O, N) / P₁(O, N)` and level transition maps.
* `Papers.arxiv_2505_09163.orderRayModulus`, `Papers.arxiv_2505_09163.rayToOrderRayClass`,
  `Papers.arxiv_2505_09163.rayToOrderRayClass_surjective`: congruence modulus `ℓ N 𝓞_K`,
  contraction surjection, and finiteness of `OrderRayClassGroup`.
* `Papers.arxiv_2505_09163.orderRayClassFieldSep`,
  `Papers.arxiv_2505_09163.orderRayArtinEquivSep`,
  `Papers.arxiv_2505_09163.orderRayClassField`,
  `Papers.arxiv_2505_09163.orderRayClassFieldOver`,
  `Papers.arxiv_2505_09163.orderRayArtinEquiv`,
  `Papers.arxiv_2505_09163.orderRayClassField_unique`: Söhngen's ray class field `K_{O, N}`
  inside `SeparableClosure K` and `ℂ`, ramification bound, Artin isomorphism, and uniqueness.

## Source correspondence

* `CM-points_0514_.tex`, lines 278–299 and `\label{IPG}`:
  imaginary quadratic field `K`, order `O`, Söhngen groups `I(O, N)`, `P₁(O, N)`, and ray class
  field `K_{O, N}` with Artin isomorphism and ramification bound.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex IntermediateField IsDedekindDomain NumberField Polynomial
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped ComplexConjugate NumberField nonZeroDivisors

/-! ### Imaginary Quadratic Field and Order of Discriminant `D` -/

section ImagQuadField

/-- Canonical square root `√D` viewed inside `imagQuadField D = ℚ(√D) ⊆ ℂ`. -/
def sqrtDiscrSub (D : ℤ) : ↥(imagQuadField D) :=
  ⟨sqrtDiscr D, sqrtDiscr_mem_imagQuadField D⟩

@[simp]
theorem coe_sqrtDiscrSub (D : ℤ) : (sqrtDiscrSub D : ℂ) = sqrtDiscr D := (rfl)

theorem sq_sqrtDiscrSub {D : ℤ} (hD : D < 0) :
    sqrtDiscrSub D ^ 2 = (D : ↥(imagQuadField D)) := by
  ext
  simpa using sq_sqrtDiscr hD

private theorem isIntegral_sqrtDiscrSub (D : ℤ) : IsIntegral ℚ (sqrtDiscrSub D) := by
  by_cases hD : D < 0
  · refine ⟨X ^ 2 - C (D : ℚ), Polynomial.monic_X_pow_sub_C (D : ℚ) two_ne_zero, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      eq_ratCast, Rat.cast_intCast]
    rw [sq_sqrtDiscrSub hD, sub_self]
  · have hle : (-D : ℝ) ≤ 0 := by
      have : (0 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (not_lt.mp hD)
      linarith
    have hzero : sqrtDiscrSub D = 0 := by
      apply Subtype.ext
      apply Complex.ext
      · simp
      · simp [Real.sqrt_eq_zero_of_nonpos hle]
    rw [hzero]
    exact isIntegral_zero

private theorem adjoin_sqrtDiscrSub_eq_top (D : ℤ) :
    IntermediateField.adjoin ℚ ({sqrtDiscrSub D} : Set ↥(imagQuadField D)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  have hzx : ∀ x : ℂ, x ∈ imagQuadField D →
      x ∈ IntermediateField.adjoin ℚ ({sqrtDiscr D} : Set ℂ) := by
    rw [imagQuadField_def]
    exact fun _ hx ↦ hx
  have hle : IntermediateField.adjoin ℚ ({sqrtDiscr D} : Set ℂ) ≤
      (IntermediateField.adjoin ℚ ({sqrtDiscrSub D} : Set ↥(imagQuadField D))).map
        (imagQuadField D).val := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_le_iff]
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact IntermediateField.mem_adjoin_simple_self ℚ (sqrtDiscr D)
  rcases hle (hzx (z : ℂ) z.2) with ⟨w, hw, hwz⟩
  exact (Subtype.ext hwz) ▸ hw

instance instFiniteDimensionalImagQuadField (D : ℤ) :
    FiniteDimensional ℚ ↥(imagQuadField D) := by
  have : FiniteDimensional ℚ ↥(⊤ : IntermediateField ℚ ↥(imagQuadField D)) := by
    rw [← adjoin_sqrtDiscrSub_eq_top D]
    exact IntermediateField.adjoin.finiteDimensional (isIntegral_sqrtDiscrSub D)
  exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv

instance instNumberFieldImagQuadField (D : ℤ) :
    NumberField ↥(imagQuadField D) := ⟨⟩

private theorem minpoly_sqrtDiscrSub {D : ℤ} (hD : D < 0) :
    minpoly ℚ (sqrtDiscrSub D) = X ^ 2 - C (D : ℚ) := by
  have hirr : Irreducible (X ^ 2 - C (D : ℚ)) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
    · rw [Polynomial.natDegree_X_pow_sub_C]
      decide
    · intro q hq
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_C,
        sub_eq_zero] at hq
      have hsqC : (q : ℂ) ^ 2 = sqrtDiscr D ^ 2 := by
        calc (q : ℂ) ^ 2 = ((q ^ 2 : ℚ) : ℂ) := by push_cast; rfl
          _ = ((D : ℚ) : ℂ) := by rw [hq]
          _ = (D : ℂ) := by push_cast; rfl
          _ = sqrtDiscr D ^ 2 := (sq_sqrtDiscr hD).symm
      have him : (0 : ℝ) < (sqrtDiscr D).im := by
        rw [sqrtDiscr_im]
        exact Real.sqrt_pos.mpr (by exact_mod_cast (neg_pos.mpr hD))
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqC with h | h
      · have h0 := congrArg Complex.im h
        simp only [Complex.ratCast_im] at h0
        linarith
      · have h0 := congrArg Complex.im h
        simp only [Complex.ratCast_im, Complex.neg_im] at h0
        linarith
  refine (minpoly.eq_of_irreducible_of_monic hirr ?_
    (Polynomial.monic_X_pow_sub_C _ two_ne_zero)).symm
  simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_C, eq_ratCast, Rat.cast_intCast]
  rw [sq_sqrtDiscrSub hD, sub_self]

theorem finrank_imagQuadField {D : ℤ} (hD : IsNegDiscr D) :
    Module.finrank ℚ ↥(imagQuadField D) = 2 := by
  have htop : (⊤ : IntermediateField ℚ ↥(imagQuadField D)) =
      IntermediateField.adjoin ℚ {sqrtDiscrSub D} :=
    (adjoin_sqrtDiscrSub_eq_top D).symm
  rw [← IntermediateField.topEquiv.toLinearEquiv.finrank_eq, htop,
    IntermediateField.adjoin.finrank (isIntegral_sqrtDiscrSub D),
    minpoly_sqrtDiscrSub (isNegDiscr_iff.mp hD).1, Polynomial.natDegree_X_pow_sub_C]

theorem isGalois_imagQuadField {D : ℤ} (hD : IsNegDiscr D) :
    IsGalois ℚ ↥(imagQuadField D) := by
  have hDlt : D < 0 := (isNegDiscr_iff.mp hD).1
  let K := ↥(imagQuadField D)
  have hsplit : (X ^ 2 - C (D : ℚ) : ℚ[X]).IsSplittingField ℚ K := by
    rw [isSplittingField_iff_intermediateField]
    refine ⟨?_, ?_⟩
    · have hfac : (X ^ 2 - C (D : ℚ) : ℚ[X]).map (algebraMap ℚ K) =
          (X - C (sqrtDiscrSub D)) * (X - C (-sqrtDiscrSub D)) := by
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
          eq_ratCast, Rat.cast_intCast]
        calc X ^ 2 - C (D : K) = X ^ 2 - C (sqrtDiscrSub D ^ 2) := by rw [sq_sqrtDiscrSub hDlt]
          _ = (X - C (sqrtDiscrSub D)) * (X - C (-sqrtDiscrSub D)) := by
            rw [Polynomial.C_neg, Polynomial.C_pow]; ring
      rw [hfac]
      exact (Polynomial.Splits.X_sub_C _).mul (Polynomial.Splits.X_sub_C _)
    · rw [eq_top_iff, ← adjoin_sqrtDiscrSub_eq_top D, IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      refine IntermediateField.subset_adjoin ℚ _ ?_
      rw [Polynomial.mem_rootSet_of_ne (Polynomial.X_pow_sub_C_ne_zero (by decide) _)]
      simp [sq_sqrtDiscrSub hDlt]
  have : Normal ℚ K := Normal.of_isSplittingField (X ^ 2 - C (D : ℚ))
  exact ⟨⟩

theorem isTotallyComplex_imagQuadField {D : ℤ} (hD : IsNegDiscr D) :
    IsTotallyComplex ↥(imagQuadField D) :=
  NumberField.isTotallyComplex_of_sq_ratCast_of_neg (x := sqrtDiscrSub D) (r := D)
    (by exact_mod_cast sq_sqrtDiscrSub (isNegDiscr_iff.mp hD).1)
    (by exact_mod_cast (isNegDiscr_iff.mp hD).1)

/-- The order `O` of discriminant `D` inside `K = imagQuadField D`. -/
def quadOrder (D : ℤ) (hD : IsNegDiscr D) : NumberFieldOrder ↥(imagQuadField D) :=
  let _ : Fact (¬ IsSquare D) := ⟨hD.not_isSquare⟩
  TauCeti.QuadraticOrder.numberFieldOrderOfSqrt D (isNegDiscr_iff.mp hD).2 (sqrtDiscrSub D)
    (by exact_mod_cast sq_sqrtDiscrSub (isNegDiscr_iff.mp hD).1) (finrank_imagQuadField hD)

theorem quadOrder_discr (D : ℤ) (hD : IsNegDiscr D) : (quadOrder D hD).discr = D := by
  let _ : Fact (¬ IsSquare D) := ⟨hD.not_isSquare⟩
  exact TauCeti.QuadraticOrder.numberFieldOrderOfSqrt_discr D (isNegDiscr_iff.mp hD).2
    (sqrtDiscrSub D) (by exact_mod_cast sq_sqrtDiscrSub (isNegDiscr_iff.mp hD).1)
    (finrank_imagQuadField hD)

end ImagQuadField

/-! ### Söhngen Ray Class Groups `I(O, N) / P₁(O, N)` -/

section OrderRayClassGroup

variable {K : Type*} [Field K] [NumberField K]

/-- Subgroup `I(O, N)` of proper (invertible) fractional `O`-ideals generated by nonzero proper
integral `O`-ideals prime to `N`. -/
def orderIdealsPrimeTo (O : NumberFieldOrder K) (N : ℕ) :
    Subgroup O.invertibleProperFractionalIdeals :=
  Subgroup.closure {I : O.invertibleProperFractionalIdeals |
    ∃ A : Ideal O.toSubalgebra, A ≠ ⊥ ∧ A ⊔ Ideal.span {(N : O.toSubalgebra)} = ⊤ ∧
      (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) = A}

theorem orderIdealsPrimeTo_def (O : NumberFieldOrder K) (N : ℕ) :
    orderIdealsPrimeTo O N =
      Subgroup.closure {I : O.invertibleProperFractionalIdeals |
        ∃ A : Ideal O.toSubalgebra, A ≠ ⊥ ∧ A ⊔ Ideal.span {(N : O.toSubalgebra)} = ⊤ ∧
          (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) = A} :=
  (rfl)

/-- Subgroup `P₁(O, N)` of `O.invertibleProperFractionalIdeals` generated by principal ideals
`ν O` with `ν ∈ O \ {0}` and `ν ≡ 1 (mod N O)`. -/
def orderPrincipalOneSubgroup (O : NumberFieldOrder K) (N : ℕ) :
    Subgroup O.invertibleProperFractionalIdeals :=
  Subgroup.closure {I : O.invertibleProperFractionalIdeals |
    ∃ ν : O.toSubalgebra, ν ≠ 0 ∧ ν - 1 ∈ Ideal.span {(N : O.toSubalgebra)} ∧
      (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
        FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (ν : K)}

theorem mem_orderIdealsPrimeTo_of_integral {O : NumberFieldOrder K} {N : ℕ}
    {I : O.invertibleProperFractionalIdeals} {A : Ideal O.toSubalgebra} (hA : A ≠ ⊥)
    (hcop : A ⊔ Ideal.span {(N : O.toSubalgebra)} = ⊤)
    (hI : (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) = A) :
    I ∈ orderIdealsPrimeTo O N :=
  Subgroup.subset_closure ⟨A, hA, hcop, hI⟩

theorem mem_orderPrincipalOneSubgroup_of_spanSingleton {O : NumberFieldOrder K} {N : ℕ}
    {I : O.invertibleProperFractionalIdeals} {ν : O.toSubalgebra} (hν : ν ≠ 0)
    (hcongr : ν - 1 ∈ Ideal.span {(N : O.toSubalgebra)})
    (hI : (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (ν : K)) :
    I ∈ orderPrincipalOneSubgroup O N :=
  Subgroup.subset_closure ⟨ν, hν, hcongr, hI⟩

theorem orderPrincipalOneSubgroup_le (O : NumberFieldOrder K) (N : ℕ) :
    orderPrincipalOneSubgroup O N ≤ orderIdealsPrimeTo O N := by
  rw [orderPrincipalOneSubgroup, Subgroup.closure_le]
  rintro I ⟨ν, hν, hcongr, hI⟩
  refine mem_orderIdealsPrimeTo_of_integral (A := Ideal.span {ν}) ?_ ?_ ?_
  · simpa [Ideal.span_singleton_eq_bot] using hν
  · rw [Ideal.eq_top_iff_one]
    have h1 : (1 : O.toSubalgebra) = ν - (ν - 1) := by ring
    rw [h1]
    exact Submodule.sub_mem_sup (Ideal.mem_span_singleton_self ν) hcongr
  · rw [hI, FractionalIdeal.coeIdeal_span_singleton]
    rfl

private abbrev orderPrincipalOneIn (O : NumberFieldOrder K) (N : ℕ) :
    Subgroup (orderIdealsPrimeTo O N) :=
  (orderPrincipalOneSubgroup O N).comap (orderIdealsPrimeTo O N).subtype

/-- Söhngen's ray class group `I(O, N) / P₁(O, N)` of an order `O` modulo `N O`. -/
def OrderRayClassGroup (O : NumberFieldOrder K) (N : ℕ) : Type _ :=
  ↥(orderIdealsPrimeTo O N) ⧸
    ((orderPrincipalOneSubgroup O N).comap (orderIdealsPrimeTo O N).subtype)

private theorem orderRayClassGroup_eq (O : NumberFieldOrder K) (N : ℕ) :
    OrderRayClassGroup O N =
      (↥(orderIdealsPrimeTo O N) ⧸
        ((orderPrincipalOneSubgroup O N).comap (orderIdealsPrimeTo O N).subtype)) :=
  rfl

instance instCommGroupOrderRayClassGroup (O : NumberFieldOrder K) (N : ℕ) :
    CommGroup (OrderRayClassGroup O N) :=
  inferInstanceAs (CommGroup (↥(orderIdealsPrimeTo O N) ⧸
    ((orderPrincipalOneSubgroup O N).comap (orderIdealsPrimeTo O N).subtype)))

instance instInhabitedOrderRayClassGroup (O : NumberFieldOrder K) (N : ℕ) :
    Inhabited (OrderRayClassGroup O N) := ⟨1⟩

private def orderRayEquivQuot (O : NumberFieldOrder K) (N : ℕ) :
    OrderRayClassGroup O N ≃*
      ↥(orderIdealsPrimeTo O N) ⧸ orderPrincipalOneIn O N :=
  MulEquiv.refl _

private theorem orderRayEquivQuot_apply_symm (O : NumberFieldOrder K) (N : ℕ)
    (x : ↥(orderIdealsPrimeTo O N) ⧸ orderPrincipalOneIn O N) :
    (orderRayEquivQuot O N).toMonoidHom ((orderRayEquivQuot O N).symm.toMonoidHom x) = x :=
  MulEquiv.apply_symm_apply (orderRayEquivQuot O N) x

/-- Canonical quotient homomorphism `I(O, N) →* I(O, N) / P₁(O, N)`. -/
def orderRayClassMk (O : NumberFieldOrder K) (N : ℕ) :
    ↥(orderIdealsPrimeTo O N) →* OrderRayClassGroup O N :=
  (orderRayEquivQuot O N).symm.toMonoidHom.comp (QuotientGroup.mk' (orderPrincipalOneIn O N))

theorem orderRayClassMk_surjective (O : NumberFieldOrder K) (N : ℕ) :
    Function.Surjective (orderRayClassMk O N) :=
  (orderRayEquivQuot O N).symm.surjective.comp (QuotientGroup.mk'_surjective _)

@[simp]
theorem orderRayClassMk_eq_one_iff {O : NumberFieldOrder K} {N : ℕ}
    {I : ↥(orderIdealsPrimeTo O N)} :
    orderRayClassMk O N I = 1 ↔ (I : O.invertibleProperFractionalIdeals) ∈
      orderPrincipalOneSubgroup O N := by
  change (orderRayEquivQuot O N).symm (QuotientGroup.mk' (orderPrincipalOneIn O N) I) = 1 ↔ _
  rw [MulEquiv.map_eq_one_iff]
  exact QuotientGroup.eq_one_iff I

/-- Universal property of `OrderRayClassGroup O N`. -/
def orderRayClassLift {M : Type*} [Monoid M] (O : NumberFieldOrder K) (N : ℕ)
    (φ : ↥(orderIdealsPrimeTo O N) →* M)
    (hφ : ∀ I : ↥(orderIdealsPrimeTo O N),
      (I : O.invertibleProperFractionalIdeals) ∈ orderPrincipalOneSubgroup O N → φ I = 1) :
    OrderRayClassGroup O N →* M :=
  (QuotientGroup.lift (orderPrincipalOneIn O N) φ fun _ hI ↦ hφ _ hI).comp
    (orderRayEquivQuot O N).toMonoidHom

@[simp]
theorem orderRayClassLift_mk {M : Type*} [Monoid M] (O : NumberFieldOrder K) (N : ℕ)
    (φ : ↥(orderIdealsPrimeTo O N) →* M)
    (hφ : ∀ I : ↥(orderIdealsPrimeTo O N),
      (I : O.invertibleProperFractionalIdeals) ∈ orderPrincipalOneSubgroup O N → φ I = 1)
    (I : ↥(orderIdealsPrimeTo O N)) :
    orderRayClassLift O N φ hφ (orderRayClassMk O N I) = φ I := by
  dsimp only [orderRayClassLift, orderRayClassMk]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, orderRayEquivQuot_apply_symm]
  exact QuotientGroup.lift_mk' (orderPrincipalOneIn O N) (fun _ hI ↦ hφ _ hI) I

theorem orderRayClassGroup_hom_ext {M : Type*} [Monoid M] {O : NumberFieldOrder K} {N : ℕ}
    {f g : OrderRayClassGroup O N →* M}
    (h : f.comp (orderRayClassMk O N) = g.comp (orderRayClassMk O N)) : f = g := by
  ext x
  obtain ⟨I, rfl⟩ := orderRayClassMk_surjective O N x
  exact DFunLike.congr_fun h I

theorem orderIdealsPrimeTo_anti_of_dvd (O : NumberFieldOrder K) {N M : ℕ} (hdvd : N ∣ M) :
    orderIdealsPrimeTo O M ≤ orderIdealsPrimeTo O N := by
  rw [orderIdealsPrimeTo, Subgroup.closure_le]
  rintro I ⟨A, hA, hcop, hI⟩
  refine mem_orderIdealsPrimeTo_of_integral hA ?_ hI
  have hle : Ideal.span {(M : O.toSubalgebra)} ≤ Ideal.span {(N : O.toSubalgebra)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    obtain ⟨k, rfl⟩ := hdvd
    exact ⟨(k : O.toSubalgebra), by push_cast; ring⟩
  exact top_unique (hcop.symm.trans_le (sup_le_sup_left hle A))

theorem orderPrincipalOneSubgroup_anti_of_dvd (O : NumberFieldOrder K) {N M : ℕ} (hdvd : N ∣ M) :
    orderPrincipalOneSubgroup O M ≤ orderPrincipalOneSubgroup O N := by
  rw [orderPrincipalOneSubgroup, Subgroup.closure_le]
  rintro I ⟨ν, hν, hcongr, hI⟩
  have hle : Ideal.span {(M : O.toSubalgebra)} ≤ Ideal.span {(N : O.toSubalgebra)} := by
    rw [Ideal.span_singleton_le_span_singleton]
    obtain ⟨k, rfl⟩ := hdvd
    exact ⟨(k : O.toSubalgebra), by push_cast; ring⟩
  exact mem_orderPrincipalOneSubgroup_of_spanSingleton hν (hle hcongr) hI

/-- Natural level transition homomorphism `I(O, M) / P₁(O, M) →* I(O, N) / P₁(O, N)` for
`N ∣ M`. -/
def orderRayClassLevelMap (O : NumberFieldOrder K) {N M : ℕ} (hdvd : N ∣ M) :
    OrderRayClassGroup O M →* OrderRayClassGroup O N :=
  ((orderRayEquivQuot O N).symm.toMonoidHom.comp
    (QuotientGroup.map (orderPrincipalOneIn O M) (orderPrincipalOneIn O N)
      (Subgroup.inclusion (orderIdealsPrimeTo_anti_of_dvd O hdvd))
      fun _ hx ↦ orderPrincipalOneSubgroup_anti_of_dvd O hdvd hx)).comp
    (orderRayEquivQuot O M).toMonoidHom

@[simp]
theorem orderRayClassLevelMap_mk (O : NumberFieldOrder K) {N M : ℕ} (hdvd : N ∣ M)
    (I : ↥(orderIdealsPrimeTo O M)) :
    orderRayClassLevelMap O hdvd (orderRayClassMk O M I) =
      orderRayClassMk O N (Subgroup.inclusion (orderIdealsPrimeTo_anti_of_dvd O hdvd) I) := by
  dsimp only [orderRayClassLevelMap, orderRayClassMk]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    orderRayEquivQuot_apply_symm]
  exact congrArg (orderRayEquivQuot O N).symm.toMonoidHom
    (QuotientGroup.map_mk' (orderPrincipalOneIn O M) (orderPrincipalOneIn O N)
      (Subgroup.inclusion (orderIdealsPrimeTo_anti_of_dvd O hdvd))
      (fun _ hx ↦ orderPrincipalOneSubgroup_anti_of_dvd O hdvd hx) I)

theorem orderRayClassLevelMap_refl (O : NumberFieldOrder K) (N : ℕ) :
    orderRayClassLevelMap O (dvd_refl N) = MonoidHom.id (OrderRayClassGroup O N) := by
  apply orderRayClassGroup_hom_ext
  ext x
  simp only [MonoidHom.comp_apply, orderRayClassLevelMap_mk, MonoidHom.id_apply]
  congr 1

theorem orderRayClassLevelMap_comp (O : NumberFieldOrder K) {N M L : ℕ} (h₁ : N ∣ M)
    (h₂ : M ∣ L) :
    (orderRayClassLevelMap O h₁).comp (orderRayClassLevelMap O h₂) =
      orderRayClassLevelMap O (dvd_trans h₁ h₂) := by
  apply orderRayClassGroup_hom_ext
  ext x
  simp only [MonoidHom.comp_apply, orderRayClassLevelMap_mk]
  congr 1

theorem mem_orderPrincipalOneSubgroup_iff_exists_div {O : NumberFieldOrder K} {N : ℕ}
    {I : O.invertibleProperFractionalIdeals} :
    I ∈ orderPrincipalOneSubgroup O N ↔
      ∃ α β : O.toSubalgebra, α ≠ 0 ∧ β ≠ 0 ∧
        α - 1 ∈ Ideal.span {(N : O.toSubalgebra)} ∧
        β - 1 ∈ Ideal.span {(N : O.toSubalgebra)} ∧
        (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
          FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (β : K) =
          FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (α : K) := by
  constructor
  · intro hI
    let H : Subgroup O.invertibleProperFractionalIdeals :=
      { carrier := {J | ∃ α β : O.toSubalgebra, α ≠ 0 ∧ β ≠ 0 ∧
          α - 1 ∈ Ideal.span {(N : O.toSubalgebra)} ∧
          β - 1 ∈ Ideal.span {(N : O.toSubalgebra)} ∧
          (J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
            FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (β : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (α : K)}
        one_mem' := ⟨1, 1, one_ne_zero, one_ne_zero, by simp, by simp, by simp⟩
        mul_mem' := by
          rintro J₁ J₂ ⟨α₁, β₁, hα₁, hβ₁, ha₁, hb₁, h1⟩ ⟨α₂, β₂, hα₂, hβ₂, ha₂, hb₂, h2⟩
          refine ⟨α₁ * α₂, β₁ * β₂, mul_ne_zero hα₁ hα₂, mul_ne_zero hβ₁ hβ₂, ?_, ?_, ?_⟩
          · have heq : α₁ * α₂ - 1 = α₁ * (α₂ - 1) + (α₁ - 1) := by ring
            rw [heq]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ α₁ ha₂) ha₁
          · have heq : β₁ * β₂ - 1 = β₁ * (β₂ - 1) + (β₁ - 1) := by ring
            rw [heq]
            exact Ideal.add_mem _ (Ideal.mul_mem_left _ β₁ hb₂) hb₁
          · rw [Units.val_mul, Subalgebra.coe_mul, Subalgebra.coe_mul,
              map_mul (FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra)),
              map_mul (FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra))]
            calc ((J₁ : O.invertibleProperFractionalIdeals) :
                    FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
                    (J₂ : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
                    (FractionalIdeal.spanSingleton _ (β₁ : K) *
                      FractionalIdeal.spanSingleton _ (β₂ : K))
                = ((J₁ : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
                      FractionalIdeal.spanSingleton _ (β₁ : K)) *
                    ((J₂ : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
                      FractionalIdeal.spanSingleton _ (β₂ : K)) := by ring
              _ = FractionalIdeal.spanSingleton _ (α₁ : K) *
                    FractionalIdeal.spanSingleton _ (α₂ : K) := by rw [h1, h2]
        inv_mem' := by
          rintro J ⟨α, β, hα, hβ, ha, hb, h1⟩
          refine ⟨β, α, hβ, hα, hb, ha, ?_⟩
          change ((J⁻¹ : O.invertibleProperFractionalIdeals) :
              FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
              FractionalIdeal.spanSingleton _ (α : K) =
              FractionalIdeal.spanSingleton _ (β : K)
          calc ((J⁻¹ : O.invertibleProperFractionalIdeals) :
                  FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
                  FractionalIdeal.spanSingleton _ (α : K)
              = ((J⁻¹ : O.invertibleProperFractionalIdeals) :
                  FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
                  ((J : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
                    FractionalIdeal.spanSingleton _ (β : K)) := by rw [h1]
            _ = ((J⁻¹ * J : O.invertibleProperFractionalIdeals) :
                  FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
                  FractionalIdeal.spanSingleton _ (β : K) := by
                  rw [Units.val_mul, mul_assoc]
            _ = FractionalIdeal.spanSingleton _ (β : K) := by simp }
    have hsub : orderPrincipalOneSubgroup O N ≤ H := by
      rw [orderPrincipalOneSubgroup, Subgroup.closure_le]
      rintro J ⟨ν, hν, hcongr, hJ⟩
      refine ⟨ν, 1, hν, one_ne_zero, hcongr, by simp, ?_⟩
      simp [hJ]
    exact hsub hI
  · rintro ⟨α, β, hα, hβ, ha, hb, hmul⟩
    have hαK : (α : K) ≠ 0 := fun h ↦ hα (Subtype.ext h)
    have hβK : (β : K) ≠ 0 := fun h ↦ hβ (Subtype.ext h)
    let uα : O.invertibleProperFractionalIdeals :=
      toPrincipalIdeal O.toSubalgebra K (Units.mk0 (α : K) hαK)
    let uβ : O.invertibleProperFractionalIdeals :=
      toPrincipalIdeal O.toSubalgebra K (Units.mk0 (β : K) hβK)
    have hIeq : I = uα * uβ⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      apply Units.ext
      simpa [uα, uβ, coe_toPrincipalIdeal] using hmul
    rw [hIeq]
    exact (orderPrincipalOneSubgroup O N).mul_mem
      (mem_orderPrincipalOneSubgroup_of_spanSingleton hα ha (coe_toPrincipalIdeal _))
      ((orderPrincipalOneSubgroup O N).inv_mem
        (mem_orderPrincipalOneSubgroup_of_spanSingleton hβ hb (coe_toPrincipalIdeal _)))

end OrderRayClassGroup

/-! ### Congruence Modulus `ℓ N 𝓞_K` and Ray-Class Surjection -/

section OrderRayModulus

variable {K : Type*} [Field K] [NumberField K]

private theorem ideal_span_natCast_ne_bot (N : ℕ) [NeZero N] :
    (Ideal.span {(N : 𝓞 K)} : Ideal (𝓞 K)) ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero]
  exact NeZero.ne N

/-- Congruence modulus `𝔪_{O, N} = 𝔣_O · N 𝓞_K` (trivial infinite part) attached to an order
`O` and positive integer `N`. -/
def orderRayModulus (O : NumberFieldOrder K) (N : ℕ) [NeZero N] : Modulus K where
  finitePart := O.conductor * Ideal.span {(N : 𝓞 K)}
  finitePart_ne_bot := mul_ne_zero O.conductor_ne_bot (ideal_span_natCast_ne_bot N)
  infinitePart := ∅

@[simp]
theorem orderRayModulus_finitePart (O : NumberFieldOrder K) (N : ℕ) [NeZero N] :
    (orderRayModulus O N).finitePart = O.conductor * Ideal.span {(N : 𝓞 K)} := (rfl)

@[simp]
theorem orderRayModulus_infinitePart (O : NumberFieldOrder K) (N : ℕ) [NeZero N] :
    (orderRayModulus O N).infinitePart = ∅ := (rfl)

theorem conductorModulus_dvd_orderRayModulus (O : NumberFieldOrder K) (N : ℕ) [NeZero N] :
    O.conductorModulus ∣ orderRayModulus O N := by
  rw [Modulus.dvd_iff, O.conductorModulus_finitePart, O.conductorModulus_infinitePart,
    orderRayModulus_finitePart, orderRayModulus_infinitePart]
  exact ⟨dvd_mul_right _ _, Finset.Subset.refl _⟩

theorem orderRayModulus_dvd_of_dvd (O : NumberFieldOrder K) {N M : ℕ} [NeZero N] [NeZero M]
    (hdvd : N ∣ M) : orderRayModulus O N ∣ orderRayModulus O M := by
  rw [Modulus.dvd_iff, orderRayModulus_finitePart, orderRayModulus_finitePart,
    orderRayModulus_infinitePart, orderRayModulus_infinitePart]
  refine ⟨mul_dvd_mul_left O.conductor (Ideal.dvd_iff_le.mpr ?_), Finset.Subset.refl _⟩
  rw [Ideal.span_singleton_le_span_singleton]
  exact Nat.cast_dvd_cast hdvd

theorem orderRayModulus_dvd_of_le {O₁ O₂ : NumberFieldOrder K}
    (hO : O₁.toSubalgebra ≤ O₂.toSubalgebra) (N : ℕ) [NeZero N] :
    orderRayModulus O₂ N ∣ orderRayModulus O₁ N := by
  rw [Modulus.dvd_iff, orderRayModulus_finitePart, orderRayModulus_finitePart,
    orderRayModulus_infinitePart, orderRayModulus_infinitePart]
  exact ⟨mul_dvd_mul_right (Ideal.dvd_iff_le.mpr (NumberFieldOrder.conductor_mono hO)) _,
    Finset.Subset.refl _⟩

private theorem mem_mul_conductor_span_natCast {O : NumberFieldOrder K} {N : ℕ} {y : 𝓞 K}
    (hy : y ∈ O.conductor * Ideal.span {(N : 𝓞 K)}) :
    ∃ w : O.toRingOfIntegers, y = (w : 𝓞 K) * (N : 𝓞 K) := by
  refine Submodule.mul_induction_on hy (fun c hc r hr ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ ?_)
  · rw [Ideal.mem_span_singleton] at hr
    obtain ⟨s, rfl⟩ := hr
    have hcs : c * s ∈ O.toRingOfIntegers :=
      O.mem_toRingOfIntegers.mpr ((O.mem_conductor_iff c).mp hc s)
    exact ⟨⟨c * s, hcs⟩, by ring⟩
  · obtain ⟨w₁, hw₁⟩ := h₁
    obtain ⟨w₂, hw₂⟩ := h₂
    exact ⟨w₁ + w₂, by rw [hw₁, hw₂]; push_cast; ring⟩

private theorem sup_eq_top_of_mem_orderRayModulus (O : NumberFieldOrder K) (N : ℕ) [NeZero N]
    (J : integralIdealsPrimeTo (orderRayModulus O N)) :
    (J : Ideal (𝓞 K)).comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) ⊔
      Ideal.span {(N : O.toRingOfIntegers)} = ⊤ := by
  have hJcop : (J : Ideal (𝓞 K)) ⊔ (O.conductor * Ideal.span {(N : 𝓞 K)}) = ⊤ :=
    ((Modulus.isCoprimeTo_iff_sup_eq_top (𝔪 := orderRayModulus O N)).mp
      (Modulus.mem_integralIdealsPrimeTo.mp J.2)).2
  obtain ⟨x, hxJ, y, hy, hxy⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hJcop)
  obtain ⟨w, hyw⟩ := mem_mul_conductor_span_natCast hy
  have hyO : y ∈ O.toRingOfIntegers := by
    rw [hyw]
    exact O.toRingOfIntegers.mul_mem w.2 (O.toRingOfIntegers.natCast_mem N)
  have hxO : x ∈ O.toRingOfIntegers := by
    have hx1 : x = 1 - y := eq_sub_of_add_eq hxy
    rw [hx1]
    exact O.toRingOfIntegers.sub_mem O.toRingOfIntegers.one_mem hyO
  have hxI : (⟨x, hxO⟩ : O.toRingOfIntegers) ∈
      (J : Ideal (𝓞 K)).comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) :=
    hxJ
  have h1O : (⟨x, hxO⟩ : O.toRingOfIntegers) + w * (N : O.toRingOfIntegers) = 1 := by
    apply Subtype.ext
    simpa [hyw] using hxy
  rw [Ideal.eq_top_iff_one, ← h1O]
  exact Submodule.add_mem_sup hxI (Ideal.mul_mem_left _ w (Ideal.mem_span_singleton_self _))

/-- Contraction `J ↦ J ∩ O` from integral `𝓞_K`-ideals prime to `ℓ N 𝓞_K` to `I(O, N)`. -/
def contractToOrderPrimeTo (O : NumberFieldOrder K) (N : ℕ) [NeZero N] :
    integralIdealsPrimeTo (orderRayModulus O N) →* ↥(orderIdealsPrimeTo O N) where
  toFun J :=
    let J' := integralIdealsPrimeToInclusion (conductorModulus_dvd_orderRayModulus O N) J
    let I_J := O.integralIdealsAwayConductorEquiv.symm J'
    ⟨O.integralIdealsAwayConductorToInvertible I_J,
      mem_orderIdealsPrimeTo_of_integral
        (by
          rw [Ne, Ideal.map_eq_bot_iff_of_injective O.toRingOfIntegersEquiv.injective]
          exact (O.mem_integralIdealsAwayConductor_iff.mp I_J.2).1)
        (by
          have hsup : (I_J : Ideal O.toRingOfIntegers) ⊔
              Ideal.span {(N : O.toRingOfIntegers)} = ⊤ := by
            dsimp [I_J, J']
            rw [O.coe_integralIdealsAwayConductorEquiv_symm_apply,
              coe_integralIdealsPrimeToInclusion]
            exact sup_eq_top_of_mem_orderRayModulus O N J
          have hmap := congrArg (Ideal.map O.toRingOfIntegersEquiv) hsup
          simpa [Ideal.map_sup, Ideal.map_span, Ideal.map_top] using hmap)
        (O.coe_integralIdealsAwayConductorToInvertible_apply I_J)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

theorem contractToOrderPrimeTo_val (O : NumberFieldOrder K) (N : ℕ) [NeZero N]
    (J : integralIdealsPrimeTo (orderRayModulus O N)) :
    (contractToOrderPrimeTo O N J : O.invertibleProperFractionalIdeals) =
      O.integralIdealsAwayConductorToInvertible (O.integralIdealsAwayConductorEquiv.symm
        (integralIdealsPrimeToInclusion (conductorModulus_dvd_orderRayModulus O N) J)) :=
  (rfl)

private theorem sub_one_mem_span_natCast_of_mem {O : NumberFieldOrder K} {N : ℕ} {α : 𝓞 K}
    (hα1 : α - 1 ∈ O.conductor * Ideal.span {(N : 𝓞 K)})
    (hαO : α ∈ O.toRingOfIntegers) :
    O.toRingOfIntegersEquiv ⟨α, hαO⟩ - 1 ∈ Ideal.span {(N : O.toSubalgebra)} := by
  obtain ⟨w, hw⟩ := mem_mul_conductor_span_natCast hα1
  have heq : O.toRingOfIntegersEquiv ⟨α, hαO⟩ - 1 =
      (N : O.toSubalgebra) * O.toRingOfIntegersEquiv w := by
    apply Subtype.ext
    have hK : (α : K) - 1 = (N : K) * ((w : 𝓞 K) : K) := by
      have h := congrArg (algebraMap (𝓞 K) K) hw
      simpa [mul_comm] using h
    simpa [O.coe_toRingOfIntegersEquiv] using hK
  exact Ideal.mem_span_singleton.mpr ⟨O.toRingOfIntegersEquiv w, heq⟩

private theorem coe_contractToOrderPrimeTo_eq_spanSingleton {O : NumberFieldOrder K} {N : ℕ}
    [NeZero N] {J : integralIdealsPrimeTo (orderRayModulus O N)} {α : 𝓞 K}
    (hαO : α ∈ O.toRingOfIntegers) (hJα : (J : Ideal (𝓞 K)) = Ideal.span {α}) :
    ((contractToOrderPrimeTo O N J : O.invertibleProperFractionalIdeals) :
      FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) ((α : 𝓞 K) : K) := by
  have hI_J : (O.integralIdealsAwayConductorEquiv
      (O.integralIdealsAwayConductorEquiv.symm
        (integralIdealsPrimeToInclusion (conductorModulus_dvd_orderRayModulus O N) J)) :
      Ideal (𝓞 K)) = Ideal.span {α} := by
    rw [MulEquiv.apply_symm_apply, coe_integralIdealsPrimeToInclusion]
    exact hJα
  rw [contractToOrderPrimeTo_val,
    O.coe_integralIdealsAwayConductorToInvertible_eq_spanSingleton hαO hI_J]

private theorem contractToOrderPrimeTo_eq_one_of_idealClass_eq_one (O : NumberFieldOrder K)
    (N : ℕ) [NeZero N] (J : integralIdealsPrimeTo (orderRayModulus O N))
    (hJ : idealClass (orderRayModulus O N) J = 1) :
    orderRayClassMk O N (contractToOrderPrimeTo O N J) = 1 := by
  rw [orderRayClassMk_eq_one_iff]
  obtain ⟨α, hα1, -, hJα⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ
  rw [orderRayModulus_finitePart] at hα1
  have hαO : α ∈ O.toRingOfIntegers :=
    O.mem_toRingOfIntegers_of_sub_one_mem_conductor (Ideal.mul_le_left hα1)
  have hα0 : α ≠ 0 := by
    intro h0
    have hJbot : (J : Ideal (𝓞 K)) = ⊥ := by rw [hJα, h0, Ideal.span_singleton_zero]
    exact (Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp J.2)).1 hJbot
  set α' : O.toRingOfIntegers := ⟨α, hαO⟩
  set ν : O.toSubalgebra := O.toRingOfIntegersEquiv α'
  have hν0 : ν ≠ 0 := fun h0 ↦ hα0 <| congrArg Subtype.val <|
    O.toRingOfIntegersEquiv.injective (by simpa [ν] using h0)
  have hcongr : ν - 1 ∈ Ideal.span {(N : O.toSubalgebra)} :=
    sub_one_mem_span_natCast_of_mem hα1 hαO
  refine mem_orderPrincipalOneSubgroup_of_spanSingleton hν0 hcongr ?_
  have hcoe : (ν : K) = (α : K) := O.coe_toRingOfIntegersEquiv α'
  rw [coe_contractToOrderPrimeTo_eq_spanSingleton hαO hJα, hcoe]

/-- Surjection `RayClassGroup (orderRayModulus O N) →* OrderRayClassGroup O N` induced by
contraction `J ↦ J ∩ O`. -/
def rayToOrderRayClass (O : NumberFieldOrder K) (N : ℕ) [NeZero N] :
    RayClassGroup (orderRayModulus O N) →* OrderRayClassGroup O N :=
  idealClassLift ((orderRayClassMk O N).comp (contractToOrderPrimeTo O N))
    fun J hJ ↦ contractToOrderPrimeTo_eq_one_of_idealClass_eq_one O N J hJ

@[simp]
theorem rayToOrderRayClass_idealClass (O : NumberFieldOrder K) (N : ℕ) [NeZero N]
    (J : integralIdealsPrimeTo (orderRayModulus O N)) :
    rayToOrderRayClass O N (idealClass (orderRayModulus O N) J) =
      orderRayClassMk O N (contractToOrderPrimeTo O N J) :=
  idealClassLift_idealClass _ _ J

private theorem exists_crt_elt_of_not_top (O : NumberFieldOrder K) (N : ℕ)
    {I : O.invertibleProperFractionalIdeals} {A : Ideal O.toSubalgebra}
    (hcop : A ⊔ Ideal.span {(N : O.toSubalgebra)} = ⊤)
    (hI : (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) = A)
    (hNtop : Ideal.span {(N : O.toSubalgebra)} ≠ ⊤)
    {𝔣_R : Ideal O.toSubalgebra}
    (h𝔣_fin : {P : Ideal O.toSubalgebra | P.IsMaximal ∧ 𝔣_R ≤ P}.Finite) :
    ∃ ν ∈ A, ν ≠ 0 ∧ ν - 1 ∈ Ideal.span {(N : O.toSubalgebra)} ∧
      ∀ P : Ideal O.toSubalgebra, P.IsMaximal → 𝔣_R ≤ P →
        ¬ Ideal.span {(N : O.toSubalgebra)} ≤ P →
        ∃ y ∈ ((I⁻¹ : O.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors O.toSubalgebra) K),
          ∃ s : O.toSubalgebra, (s : K) = y * (ν : K) ∧ s ∉ P := by
  classical
  let S' : Set (Ideal O.toSubalgebra) :=
    {P | P.IsMaximal ∧ 𝔣_R ≤ P ∧ ¬ Ideal.span {(N : O.toSubalgebra)} ≤ P}
  have hS'_fin : S'.Finite := h𝔣_fin.subset fun _ h ↦ ⟨h.1, h.2.1⟩
  let _ : Fintype S' := @Fintype.ofFinite _ hS'_fin.to_subtype
  choose y hy xK hxK r hr hrP using fun P : S' ↦
    FractionalIdeal.exists_mem_inv_exists_mem_mul_notMem I P.2.1.ne_top
  choose x hxA hxxK using fun P : S' ↦ (FractionalIdeal.mem_coeIdeal _).mp (hI ▸ hxK P)
  have hx_eq : ∀ P : S', (r P : K) = y P * (x P : K) := fun P ↦ by
    simpa [← hxxK P] using hr P
  obtain ⟨u, huA, n, hnN, hun⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop)
  have hu1 : u - 1 ∈ Ideal.span {(N : O.toSubalgebra)} := by
    have : u - 1 = -n := by linear_combination hun
    rw [this]
    exact Submodule.neg_mem _ hnN
  let f : Option S' → Ideal O.toSubalgebra :=
    fun k ↦ Option.elim k (Ideal.span {(N : O.toSubalgebra)}) Subtype.val
  have hf_cop : Pairwise (Function.onFun IsCoprime f) := by
    intro a b hab
    rcases a with _ | P <;> rcases b with _ | Q
    · exact False.elim (hab rfl)
    · rw [Function.onFun, Ideal.isCoprime_iff_sup_eq, sup_comm]
      dsimp [f]
      by_contra hne
      have hle := Q.2.1.eq_of_le (J := Q.1 ⊔ Ideal.span {(N : O.toSubalgebra)}) hne le_sup_left
      exact Q.2.2.2 (hle.symm ▸ le_sup_right)
    · rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
      dsimp [f]
      by_contra hne
      have hle := P.2.1.eq_of_le (J := P.1 ⊔ Ideal.span {(N : O.toSubalgebra)}) hne le_sup_left
      exact P.2.2.2 (hle.symm ▸ le_sup_right)
    · exact Ideal.isCoprime_iff_sup_eq.mpr
        (P.2.1.coprime_of_ne Q.2.1 fun h ↦ hab (congrArg some (Subtype.ext h)))
  choose e he using fun k : Option S' ↦
    Ideal.exists_forall_sub_mem_ideal hf_cop (Pi.single k 1)
  let e₀ : O.toSubalgebra := e none
  let e₁ : S' → O.toSubalgebra := fun Q ↦ e (some Q)
  let ν : O.toSubalgebra := e₀ * u + ∑ Q : S', e₁ Q * x Q
  have hνA : ν ∈ A := A.add_mem (A.mul_mem_left _ huA)
    (A.sum_mem fun Q _ ↦ A.mul_mem_left _ (hxA Q))
  have hν1 : ν - 1 ∈ Ideal.span {(N : O.toSubalgebra)} := by
    have heq : ν - 1 = (e₀ - 1) * u + (u - 1) + ∑ Q : S', e₁ Q * x Q := by dsimp [ν]; ring
    rw [heq]
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ hu1) ?_
    · exact Ideal.mul_mem_right _ _ (by simpa [e₀, f] using he none none)
    · exact Ideal.sum_mem _ fun Q _ ↦ Ideal.mul_mem_right _ _
        (by simpa [e₁, f] using he (some Q) none)
  have hν0 : ν ≠ 0 := by
    intro h0
    have h1 : (1 : O.toSubalgebra) ∈ Ideal.span {(N : O.toSubalgebra)} := by
      have hneg : (-1 : O.toSubalgebra) ∈ Ideal.span {(N : O.toSubalgebra)} := by
        simpa [h0] using hν1
      simpa using Submodule.neg_mem _ hneg
    exact hNtop ((Ideal.eq_top_iff_one _).mpr h1)
  refine ⟨ν, hνA, hν0, hν1, fun P hPmax hP𝔣 hPN ↦ ?_⟩
  let P' : S' := ⟨P, hPmax, hP𝔣, hPN⟩
  have huI : (u : K) ∈ (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
    rw [hI]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨u, huA, rfl⟩
  have hxI : ∀ Q : S', (x Q : K) ∈ (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :=
    fun Q ↦ by rw [hI]; exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨x Q, hxA Q, rfl⟩
  have h1_eq : ((I⁻¹ : O.invertibleProperFractionalIdeals) :
      FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
      (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨t₀, ht₀⟩ := (FractionalIdeal.mem_one_iff _).mp
    (h1_eq ▸ FractionalIdeal.mul_mem_mul (hy P') huI)
  choose t ht using fun Q : S' ↦
    (FractionalIdeal.mem_one_iff _).mp (h1_eq ▸ FractionalIdeal.mul_mem_mul (hy P') (hxI Q))
  have htP : t P' = r P' := Subtype.ext ((ht P').trans (hx_eq P').symm)
  let s : O.toSubalgebra := e₀ * t₀ + ∑ Q : S', e₁ Q * t Q
  refine ⟨y P', hy P', s, ?_, fun hsP ↦ hrP P' ?_⟩
  · have hsK : (s : K) = (e₀ : K) * (t₀ : K) + ∑ Q : S', (e₁ Q : K) * (t Q : K) := by
      dsimp [s]; push_cast; rfl
    have hνK : (ν : K) = (e₀ : K) * (u : K) + ∑ Q : S', (e₁ Q : K) * (x Q : K) := by
      dsimp [ν]; push_cast; rfl
    rw [hsK, hνK, mul_add, Finset.mul_sum]
    congr 1
    · rw [← mul_assoc, mul_comm (y P') (e₀ : K), mul_assoc, ← ht₀]; rfl
    · refine Finset.sum_congr rfl fun Q _ ↦ ?_
      rw [← mul_assoc, mul_comm (y P') (e₁ Q : K), mul_assoc, ← ht Q]
      rfl
  · have hsub : s - r P' ∈ P := by
      have heq : s - r P' = e₀ * t₀ +
          ∑ Q : S', (e₁ Q - (Pi.single (some Q) (1 : O.toSubalgebra) :
            Option S' → O.toSubalgebra) (some P')) * t Q := by
        have hsum : ∑ Q : S', (Pi.single (some Q) (1 : O.toSubalgebra) :
            Option S' → O.toSubalgebra) (some P') * t Q = t P' := by
          simp [Pi.single_apply]
        dsimp [s]
        rw [← htP, ← hsum]
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      rw [heq]
      refine P.add_mem (P.mul_mem_right _ ?_) (P.sum_mem fun Q _ ↦ P.mul_mem_right _ ?_)
      · simpa [e₀, f] using he none (some P')
      · simpa [e₁, f] using he (some Q) (some P')
    simpa using P.sub_mem hsP hsub

private theorem exists_mul_integral_coprime_of_integral (O : NumberFieldOrder K) (N : ℕ)
    {I : O.invertibleProperFractionalIdeals} {A : Ideal O.toSubalgebra}
    (hcop : A ⊔ Ideal.span {(N : O.toSubalgebra)} = ⊤)
    (hI : (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) = A) :
    ∃ (ν : O.toSubalgebra) (C : Ideal O.toSubalgebra), ν ≠ 0 ∧
      ν - 1 ∈ Ideal.span {(N : O.toSubalgebra)} ∧ C ≠ ⊥ ∧
      C ⊔ (O.conductor.comap
        (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)).map
          O.toRingOfIntegersEquiv = ⊤ ∧
      C ⊔ Ideal.span {(N : O.toSubalgebra)} = ⊤ ∧
      (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
        (C : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
        FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (ν : K) := by
  classical
  let 𝔣_R : Ideal O.toSubalgebra :=
    (O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)).map
      O.toRingOfIntegersEquiv
  have h𝔣_ne : 𝔣_R ≠ ⊥ := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot O.conductor_ne_bot
    have hcomap : O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨⟨c, O.conductor_le_toRingOfIntegers hc⟩, hc,
        fun h ↦ hc0 (congrArg Subtype.val h)⟩
    rwa [Ne, Ideal.map_eq_bot_iff_of_injective O.toRingOfIntegersEquiv.injective]
  have : Finite (O.toSubalgebra ⧸ 𝔣_R) := Ideal.finiteQuotientOfFreeOfNeBot 𝔣_R h𝔣_ne
  have h𝔣_fin : {P : Ideal O.toSubalgebra | P.IsMaximal ∧ 𝔣_R ≤ P}.Finite :=
    Ideal.finite_setOfPred_isMaximal_and_le 𝔣_R
  by_cases hNtop : Ideal.span {(N : O.toSubalgebra)} = ⊤
  · obtain ⟨a, ha0, C, hC, hC𝔣⟩ :=
      FractionalIdeal.exists_coeIdeal_eq_spanSingleton_mul_and_sup_eq_top
        (I⁻¹ : (FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)ˣ) h𝔣_fin
    have hIC : (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
        (C : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
        FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) a := by
      rw [hC, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have hale1 : FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) a ≤ 1 := by
      rw [← hIC, hI]
      simpa using mul_le_mul' (FractionalIdeal.coeIdeal_le_one (I := A))
        (FractionalIdeal.coeIdeal_le_one (I := C))
    obtain ⟨ν, hνa⟩ := (FractionalIdeal.mem_one_iff _).mp
      (FractionalIdeal.spanSingleton_le_iff_mem.mp hale1)
    have hν0 : ν ≠ 0 := fun h0 ↦ ha0 (by rw [← hνa, h0, map_zero])
    have hCne : C ≠ ⊥ := by
      intro h0
      rw [h0, FractionalIdeal.coeIdeal_bot, mul_zero] at hIC
      exact ha0 (FractionalIdeal.spanSingleton_eq_zero_iff.mp hIC.symm)
    refine ⟨ν, C, hν0, ?_, hCne, hC𝔣, ?_, ?_⟩
    · rw [hNtop]; exact Submodule.mem_top
    · rw [hNtop, sup_top_eq]
    · rw [hIC]; congr 1; exact hνa.symm
  · obtain ⟨ν, hνA, hν0, hν1, hax⟩ :=
      exists_crt_elt_of_not_top O N hcop hI hNtop h𝔣_fin
    let C' : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K :=
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (ν : K) *
        ((I⁻¹ : O.invertibleProperFractionalIdeals) :
          FractionalIdeal (nonZeroDivisors O.toSubalgebra) K)
    have hC'le : C' ≤ 1 := by
      have hνI : FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (ν : K) ≤
          (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
        rw [FractionalIdeal.spanSingleton_le_iff_mem, hI]
        exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨ν, hνA, rfl⟩
      calc C' ≤ (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
            ((I⁻¹ : O.invertibleProperFractionalIdeals) :
              FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) :=
          mul_le_mul' hνI le_rfl
        _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    obtain ⟨C, hC⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hC'le
    have hIC : (I : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) *
        (C : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
        FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (ν : K) := by
      rw [hC]
      dsimp [C']
      rw [mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    have hCne : C ≠ ⊥ := by
      intro h0
      rw [h0, FractionalIdeal.coeIdeal_bot, mul_zero] at hIC
      exact hν0 (Subtype.ext (FractionalIdeal.spanSingleton_eq_zero_iff.mp hIC.symm))
    have hνC : ν ∈ C := by
      have hAC : ((A * C : Ideal O.toSubalgebra) :
          FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) =
          FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (ν : K) := by
        rw [FractionalIdeal.coeIdeal_mul, ← hI, hIC]
      have hmem : (ν : K) ∈ ((A * C : Ideal O.toSubalgebra) :
          FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
        rw [hAC]
        exact FractionalIdeal.mem_spanSingleton_self _ _
      obtain ⟨ν', hν'AC, hν'eq⟩ :=
        (FractionalIdeal.mem_coeIdeal (nonZeroDivisors O.toSubalgebra)).mp hmem
      have hνeq : ν' = ν := Subtype.ext hν'eq
      exact Ideal.mul_le_right (hνeq ▸ hν'AC)
    have hCN : C ⊔ Ideal.span {(N : O.toSubalgebra)} = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : O.toSubalgebra) = ν - (ν - 1) := by ring
      rw [h1]
      exact Submodule.sub_mem_sup hνC hν1
    have hC𝔣 : C ⊔ 𝔣_R = ⊤ := by
      by_contra hne
      obtain ⟨P, hPmax, hCP⟩ := Ideal.exists_le_maximal _ hne
      have hnot : ¬ Ideal.span {(N : O.toSubalgebra)} ≤ P := by
        intro hNP
        have htop : (⊤ : Ideal O.toSubalgebra) ≤ P := hCN ▸ sup_le (le_sup_left.trans hCP) hNP
        exact hPmax.ne_top (top_le_iff.mp htop)
      obtain ⟨y, hy, s, hs, hsP⟩ := hax P hPmax (le_sup_right.trans hCP) hnot
      have hsC : (s : K) ∈ (C : FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) := by
        rw [hC]
        dsimp [C']
        rw [hs, mul_comm y]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hy
      obtain ⟨s', hs'C, hs'eq⟩ :=
        (FractionalIdeal.mem_coeIdeal (nonZeroDivisors O.toSubalgebra)).mp hsC
      have hss' : s = s' := Subtype.ext hs'eq.symm
      exact hsP (le_sup_left.trans hCP (hss' ▸ hs'C))
    exact ⟨ν, C, hν0, hν1, hCne, hC𝔣, hCN, hIC⟩

theorem rayToOrderRayClass_surjective (O : NumberFieldOrder K) (N : ℕ) [NeZero N] :
    Function.Surjective (rayToOrderRayClass O N) := by
  rw [← MonoidHom.range_eq_top, Subgroup.eq_top_iff']
  intro x
  obtain ⟨Isub, rfl⟩ := orderRayClassMk_surjective O N x
  let H : Subgroup O.invertibleProperFractionalIdeals :=
    ((rayToOrderRayClass O N).range.comap (orderRayClassMk O N)).map
      (orderIdealsPrimeTo O N).subtype
  have hle : orderIdealsPrimeTo O N ≤ H := by
    rw [orderIdealsPrimeTo, Subgroup.closure_le]
    rintro I ⟨A, hA, hcop, hI⟩
    let Isub' : ↥(orderIdealsPrimeTo O N) := ⟨I, mem_orderIdealsPrimeTo_of_integral hA hcop hI⟩
    refine ⟨Isub', ?_, rfl⟩
    change orderRayClassMk O N Isub' ∈ (rayToOrderRayClass O N).range
    obtain ⟨ν, C, hν0, hν1, hCne, hC𝔣, hCN, hIC⟩ :=
      exists_mul_integral_coprime_of_integral O N hcop hI
    let f : O.toRingOfIntegers →+* O.toSubalgebra := O.toRingOfIntegersEquiv
    let C₀ : Ideal O.toRingOfIntegers := C.comap O.toRingOfIntegersEquiv
    have hC₀_map : C₀.map O.toRingOfIntegersEquiv = C :=
      Ideal.map_comap_of_surjective _ O.toRingOfIntegersEquiv.surjective C
    have hC₀_map' : C₀.map f = C := hC₀_map
    have hC₀_ne : C₀ ≠ ⊥ := fun h0 ↦ hCne (by rw [← hC₀_map, h0, Ideal.map_bot])
    have hC₀_𝔣 : C₀ ⊔ O.conductor.comap (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) =
        ⊤ := by
      have hC𝔣' : C ⊔ (O.conductor.comap
          (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)).map f = ⊤ := hC𝔣
      rw [← hC₀_map', ← Ideal.map_sup] at hC𝔣'
      have hmap := congrArg (Ideal.comap f) hC𝔣'
      rwa [Ideal.comap_map_of_bijective (f := f) O.toRingOfIntegersEquiv.bijective,
        Ideal.comap_top] at hmap
    have hC₀_mem : C₀ ∈ O.integralIdealsAwayConductor :=
      O.mem_integralIdealsAwayConductor_iff.mpr ⟨hC₀_ne, hC₀_𝔣⟩
    let J₀ : integralIdealsPrimeTo O.conductorModulus :=
      O.integralIdealsAwayConductorEquiv ⟨C₀, hC₀_mem⟩
    have hJ₀_cop_cond : (J₀ : Ideal (𝓞 K)) ≠ ⊥ ∧ (J₀ : Ideal (𝓞 K)) ⊔ O.conductor = ⊤ :=
      O.mem_integralIdealsPrimeTo_conductorModulus_iff.mp J₀.2
    have hC₀_N : C₀ ⊔ Ideal.span {(N : O.toRingOfIntegers)} = ⊤ := by
      have hNspan : Ideal.span {(N : O.toSubalgebra)} =
          (Ideal.span {(N : O.toRingOfIntegers)}).map f := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
      rw [← hC₀_map', hNspan, ← Ideal.map_sup] at hCN
      have hmap := congrArg (Ideal.comap f) hCN
      rwa [Ideal.comap_map_of_bijective (f := f) O.toRingOfIntegersEquiv.bijective,
        Ideal.comap_top] at hmap
    have hJ₀_N : (J₀ : Ideal (𝓞 K)) ⊔ Ideal.span {(N : 𝓞 K)} = ⊤ := by
      obtain ⟨c, hcC₀, r, hrN, hcr⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hC₀_N)
      have hcJ₀ : (c : 𝓞 K) ∈ (J₀ : Ideal (𝓞 K)) := by
        rw [O.coe_integralIdealsAwayConductorEquiv_apply]
        exact Ideal.mem_map_of_mem _ hcC₀
      have hrN' : (r : 𝓞 K) ∈ Ideal.span {(N : 𝓞 K)} := by
        obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hrN
        rw [Ideal.mem_span_singleton]
        exact ⟨k, by have := congrArg Subtype.val hk; simpa using this⟩
      rw [Ideal.eq_top_iff_one]
      have h1 : ((c + r : O.toRingOfIntegers) : 𝓞 K) = 1 := by rw [hcr]; rfl
      rw [← h1]
      exact Submodule.add_mem_sup hcJ₀ hrN'
    have hJ₀_ray : (J₀ : Ideal (𝓞 K)) ⊔ O.conductor * Ideal.span {(N : 𝓞 K)} = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr hJ₀_cop_cond.2).mul_right
        (Ideal.isCoprime_iff_sup_eq.mpr hJ₀_N))
    let J : integralIdealsPrimeTo (orderRayModulus O N) :=
      ⟨J₀, Modulus.mem_integralIdealsPrimeTo.mpr
        ((Modulus.isCoprimeTo_iff_sup_eq_top (𝔪 := orderRayModulus O N)).mpr
          ⟨hJ₀_cop_cond.1, hJ₀_ray⟩)⟩
    have hJinc : integralIdealsPrimeToInclusion (conductorModulus_dvd_orderRayModulus O N) J =
        J₀ := Subtype.ext (coe_integralIdealsPrimeToInclusion _ _)
    have hJ_val : ((contractToOrderPrimeTo O N J : O.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) = C := by
      rw [contractToOrderPrimeTo_val, hJinc, MulEquiv.symm_apply_apply,
        O.coe_integralIdealsAwayConductorToInvertible_apply]
      dsimp
      rw [hC₀_map]
    have hprod : I * (contractToOrderPrimeTo O N J : O.invertibleProperFractionalIdeals) ∈
        orderPrincipalOneSubgroup O N := by
      refine mem_orderPrincipalOneSubgroup_of_spanSingleton hν0 hν1 ?_
      rw [Units.val_mul, hJ_val, hIC]
    refine ⟨(idealClass (orderRayModulus O N) J)⁻¹, ?_⟩
    rw [map_inv, rayToOrderRayClass_idealClass, inv_eq_iff_mul_eq_one, ← map_mul,
      orderRayClassMk_eq_one_iff]
    simpa [mul_comm] using hprod
  obtain ⟨I', hI'mem, hI'eq⟩ := hle Isub.2
  have hI'sub : I' = Isub := Subtype.ext hI'eq
  exact hI'sub ▸ hI'mem

instance instFiniteOrderRayClassGroup (O : NumberFieldOrder K) (N : ℕ) [NeZero N] :
    Finite (OrderRayClassGroup O N) :=
  Finite.of_surjective _ (rayToOrderRayClass_surjective O N)

theorem exists_mul_span_singleton_of_contractToOrderPrimeTo_mem (O : NumberFieldOrder K) (N : ℕ)
    [NeZero N] {J : integralIdealsPrimeTo (orderRayModulus O N)}
    (hJ : (contractToOrderPrimeTo O N J : O.invertibleProperFractionalIdeals) ∈
      orderPrincipalOneSubgroup O N) :
    ∃ α β : 𝓞 K, α ≠ 0 ∧ β ≠ 0 ∧ α - 1 ∈ Ideal.span {(N : 𝓞 K)} ∧
      β - 1 ∈ Ideal.span {(N : 𝓞 K)} ∧
      (J : Ideal (𝓞 K)) * Ideal.span {β} = Ideal.span {α} := by
  obtain ⟨α, β, hα0, hβ0, hα1, hβ1, hmul⟩ :=
    (mem_orderPrincipalOneSubgroup_iff_exists_div (O := O) (N := N)).mp hJ
  let J' := integralIdealsPrimeToInclusion (conductorModulus_dvd_orderRayModulus O N) J
  let I := O.integralIdealsAwayConductorEquiv.symm J'
  let f : O.toRingOfIntegers →+* O.toSubalgebra := O.toRingOfIntegersEquiv
  have hIval : ((I : Ideal O.toRingOfIntegers).map O.toRingOfIntegersEquiv :
      Ideal O.toSubalgebra) * Ideal.span {β} = Ideal.span {α} :=
    FractionalIdeal.coeIdeal_injective (K := K) (by
      dsimp only
      rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton,
        FractionalIdeal.coeIdeal_span_singleton,
        ← O.coe_integralIdealsAwayConductorToInvertible_apply I]
      exact hmul)
  have hIval' : ((I : Ideal O.toRingOfIntegers).map f : Ideal O.toSubalgebra) *
      Ideal.span {β} = Ideal.span {α} := hIval
  let α₀ : O.toRingOfIntegers := O.toRingOfIntegersEquiv.symm α
  let β₀ : O.toRingOfIntegers := O.toRingOfIntegersEquiv.symm β
  have hI₀ : (I : Ideal O.toRingOfIntegers) * Ideal.span {β₀} = Ideal.span {α₀} := by
    rw [← Ideal.comap_map_of_bijective (f := f) O.toRingOfIntegersEquiv.bijective (I := _ * _),
      ← Ideal.comap_map_of_bijective (f := f) O.toRingOfIntegersEquiv.bijective
        (I := Ideal.span {α₀})]
    congr 1
    rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    have hα₀ : f α₀ = α := O.toRingOfIntegersEquiv.apply_symm_apply α
    have hβ₀ : f β₀ = β := O.toRingOfIntegersEquiv.apply_symm_apply β
    rw [hα₀, hβ₀]
    exact hIval'
  have hJ_map : (J : Ideal (𝓞 K)) = (I : Ideal O.toRingOfIntegers).map
      (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K) := by
    have := O.coe_integralIdealsAwayConductorEquiv_apply I
    rw [MulEquiv.apply_symm_apply] at this
    exact (coe_integralIdealsPrimeToInclusion _ _).symm.trans this
  have hJmul : (J : Ideal (𝓞 K)) * Ideal.span {(β₀ : 𝓞 K)} = Ideal.span {(α₀ : 𝓞 K)} := by
    have h := congrArg (Ideal.map (O.toRingOfIntegers.val : O.toRingOfIntegers →+* 𝓞 K)) hI₀
    simpa [Ideal.map_mul, Ideal.map_span, Set.image_singleton, hJ_map] using h
  have hmem_span : ∀ {γ : O.toSubalgebra}, γ - 1 ∈ Ideal.span {(N : O.toSubalgebra)} →
      ((O.toRingOfIntegersEquiv.symm γ : O.toRingOfIntegers) : 𝓞 K) - 1 ∈
        Ideal.span {(N : 𝓞 K)} := by
    intro γ hγ
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hγ
    let γ₀ : O.toRingOfIntegers := O.toRingOfIntegersEquiv.symm γ
    let k₀ : O.toRingOfIntegers := O.toRingOfIntegersEquiv.symm k
    have hγ₀K : ((γ₀ : 𝓞 K) : K) = (γ : K) := by
      have h := O.coe_toRingOfIntegersEquiv γ₀
      have h' : O.toRingOfIntegersEquiv γ₀ = γ := O.toRingOfIntegersEquiv.apply_symm_apply γ
      rw [h'] at h
      exact h.symm
    have hk₀K : ((k₀ : 𝓞 K) : K) = (k : K) := by
      have h := O.coe_toRingOfIntegersEquiv k₀
      have h' : O.toRingOfIntegersEquiv k₀ = k := O.toRingOfIntegersEquiv.apply_symm_apply k
      rw [h'] at h
      exact h.symm
    have hk₀ : (γ₀ : 𝓞 K) - 1 = (N : 𝓞 K) * (k₀ : 𝓞 K) := by
      apply RingOfIntegers.ext
      have hK := congrArg Subtype.val hk
      push_cast at hK
      simpa only [map_sub, map_one, map_mul, map_natCast, ← RingOfIntegers.coe_eq_algebraMap,
        hγ₀K, hk₀K] using hK
    exact Ideal.mem_span_singleton.mpr ⟨(k₀ : 𝓞 K), hk₀⟩
  have hα₀_ne : (α₀ : 𝓞 K) ≠ 0 := by
    intro h
    apply hα0
    apply O.toRingOfIntegersEquiv.symm.injective
    rw [RingEquiv.map_zero]
    exact Subtype.ext h
  have hβ₀_ne : (β₀ : 𝓞 K) ≠ 0 := by
    intro h
    apply hβ0
    apply O.toRingOfIntegersEquiv.symm.injective
    rw [RingEquiv.map_zero]
    exact Subtype.ext h
  exact ⟨(α₀ : 𝓞 K), (β₀ : 𝓞 K), hα₀_ne, hβ₀_ne, hmem_span hα1, hmem_span hβ1, hJmul⟩

end OrderRayModulus

/-! ### Söhngen Ray Class Field `K_{O, N}` in `SeparableClosure K` and in `ℂ` -/

section OrderRayClassField

variable {K : Type} [Field K] [NumberField K] (O : NumberFieldOrder K) (N : ℕ) [NeZero N]

/-- The idelic order-ray quotient `C_K →* OrderRayClassGroup O N`. -/
def orderRayIdeleQuotient : IdeleClassGroup (𝓞 K) K →* OrderRayClassGroup O N :=
  (rayToOrderRayClass O N).comp (rayClassQuotient (orderRayModulus O N))

theorem orderRayIdeleQuotient_apply (c : IdeleClassGroup (𝓞 K) K) :
    orderRayIdeleQuotient O N c =
      rayToOrderRayClass O N (rayClassQuotient (orderRayModulus O N) c) :=
  (rfl)

theorem orderRayIdeleQuotient_surjective : Function.Surjective (orderRayIdeleQuotient O N) :=
  (rayToOrderRayClass_surjective O N).comp (rayClassQuotient_surjective (orderRayModulus O N))

theorem ker_orderRayIdeleQuotient :
    (orderRayIdeleQuotient O N).ker =
      (rayToOrderRayClass O N).ker.comap (rayClassQuotient (orderRayModulus O N)) :=
  (MonoidHom.comap_ker _ _).symm

theorem raySubgroup_le_ker_orderRayIdeleQuotient :
    raySubgroup (orderRayModulus O N) ≤ (orderRayIdeleQuotient O N).ker := by
  rw [ker_orderRayIdeleQuotient, ← ker_rayClassQuotient]
  exact MonoidHom.ker_le_comap _ _

theorem isOpen_ker_orderRayIdeleQuotient :
    IsOpen ((orderRayIdeleQuotient O N).ker : Set (IdeleClassGroup (𝓞 K) K)) :=
  Subgroup.isOpen_mono (raySubgroup_le_ker_orderRayIdeleQuotient O N)
    (isOpen_raySubgroup (orderRayModulus O N))

instance finiteIndex_ker_orderRayIdeleQuotient : (orderRayIdeleQuotient O N).ker.FiniteIndex :=
  Subgroup.finiteIndex_ker _

/-- Bundled open finite-index norm subgroup `ker(orderRayIdeleQuotient O N)` in `C_K`. -/
def orderRayNormSubgroup : GlobalNormSubgroups K :=
  ⟨⟨(orderRayIdeleQuotient O N).ker, isOpen_ker_orderRayIdeleQuotient O N⟩, inferInstance⟩

@[simp]
theorem orderRayNormSubgroup_toSubgroup :
    (orderRayNormSubgroup O N).1.toSubgroup = (orderRayIdeleQuotient O N).ker := (rfl)

@[simp]
theorem orderRayNormSubgroup_le_iff {O' : NumberFieldOrder K} {M : ℕ} [NeZero M] :
    orderRayNormSubgroup O N ≤ orderRayNormSubgroup O' M ↔
      (orderRayIdeleQuotient O N).ker ≤ (orderRayIdeleQuotient O' M).ker :=
  Subtype.coe_le_coe.symm.trans OpenSubgroup.toSubgroup_le.symm

/-- Söhngen's ray class field `K_{O, N}` realized inside `SeparableClosure K`. -/
def orderRayClassFieldSep : IntermediateField K (SeparableClosure K) :=
  classField K (globalClassField (orderRayNormSubgroup O N)).1

theorem orderRayClassFieldSep_def :
    orderRayClassFieldSep O N = classField K (globalClassField (orderRayNormSubgroup O N)).1 :=
  (rfl)

instance finiteDimensional_orderRayClassFieldSep :
    FiniteDimensional K (orderRayClassFieldSep O N) :=
  finiteDimensional_classField _

instance numberField_orderRayClassFieldSep : NumberField (orderRayClassFieldSep O N) :=
  numberField_classField _

instance isAbelianGalois_orderRayClassFieldSep : IsAbelianGalois K (orderRayClassFieldSep O N) :=
  isAbelianGalois_classField_iff.2 (globalClassField (orderRayNormSubgroup O N)).2

theorem range_ideleClassNormMap_orderRayClassFieldSep :
    (ideleClassNormMap K (orderRayClassFieldSep O N) :
      IdeleClassGroup (𝓞 (orderRayClassFieldSep O N)) (orderRayClassFieldSep O N) →*
        IdeleClassGroup (𝓞 K) K).range =
      (orderRayIdeleQuotient O N).ker :=
  (globalNormSubgroup_eq_range_classField K _).symm.trans
    (globalClassField_normSubgroup (orderRayNormSubgroup O N))

theorem isAdmissibleModulus_orderRayClassFieldSep :
    IsAdmissibleModulus K (orderRayClassFieldSep O N) (orderRayModulus O N) :=
  isAdmissibleModulus_iff.2 <|
    (raySubgroup_le_ker_orderRayIdeleQuotient O N).trans
      (range_ideleClassNormMap_orderRayClassFieldSep O N).ge

theorem isUnramifiedAt_orderRayClassFieldSep
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (hv : ¬ v.asIdeal ∣ O.conductor * Ideal.span {(N : 𝓞 K)})
    (Q : Ideal (𝓞 (orderRayClassFieldSep O N))) [Q.IsPrime] [Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 K) Q :=
  (isAdmissibleModulus_orderRayClassFieldSep O N).isUnramifiedAway v
    (by rwa [Modulus.mem_support_iff, orderRayModulus_finitePart]) Q

instance isUnramifiedAtInfinitePlaces_orderRayClassFieldSep :
    IsUnramifiedAtInfinitePlaces K (orderRayClassFieldSep O N) :=
  ⟨fun w ↦ (isAdmissibleModulus_orderRayClassFieldSep O N).isUnramified_of_forall_ne
    (v := w.comap (algebraMap K (orderRayClassFieldSep O N)))
    (by simp [orderRayModulus_infinitePart]) w⟩

theorem abelianConductor_orderRayClassFieldSep_dvd :
    abelianConductor K (orderRayClassFieldSep O N) ∣ orderRayModulus O N :=
  (isAdmissibleModulus_iff_abelianConductor_dvd _).1
    (isAdmissibleModulus_orderRayClassFieldSep O N)

theorem ker_rayClassArtinMap_orderRayClassFieldSep :
    (rayClassArtinMap (orderRayModulus O N) (isAdmissibleModulus_orderRayClassFieldSep O N)).ker =
      (rayToOrderRayClass O N).ker := by
  rw [ker_rayClassArtinMap, range_ideleClassNormMap_orderRayClassFieldSep,
    ker_orderRayIdeleQuotient,
    Subgroup.map_comap_eq_self_of_surjective (rayClassQuotient_surjective _)]

/-- Artin reciprocity `OrderRayClassGroup O N ≃* Gal(orderRayClassFieldSep O N / K)`. -/
def orderRayArtinEquivSep : OrderRayClassGroup O N ≃* Gal(orderRayClassFieldSep O N / K) :=
  (QuotientGroup.quotientKerEquivOfSurjective _ (rayToOrderRayClass_surjective O N)).symm.trans
    (QuotientGroup.liftEquiv _
      (rayClassArtinMap_surjective (isAdmissibleModulus_orderRayClassFieldSep O N))
      (ker_rayClassArtinMap_orderRayClassFieldSep O N).symm)

@[simp]
theorem orderRayArtinEquivSep_rayToOrderRayClass (x : RayClassGroup (orderRayModulus O N)) :
    orderRayArtinEquivSep O N (rayToOrderRayClass O N x) =
      rayClassArtinMap (orderRayModulus O N)
        (isAdmissibleModulus_orderRayClassFieldSep O N) x := by
  have : (QuotientGroup.quotientKerEquivOfSurjective _ (rayToOrderRayClass_surjective O N)).symm
      (rayToOrderRayClass O N x) = x := (MulEquiv.symm_apply_eq _).2 rfl
  rw [orderRayArtinEquivSep, MulEquiv.trans_apply, this, QuotientGroup.liftEquiv_coe]

@[simp]
theorem orderRayArtinEquivSep_orderRayIdeleQuotient (c : IdeleClassGroup (𝓞 K) K) :
    orderRayArtinEquivSep O N (orderRayIdeleQuotient O N c) =
      ideleClassArtinMap K (orderRayClassFieldSep O N) c := by
  rw [orderRayIdeleQuotient_apply, orderRayArtinEquivSep_rayToOrderRayClass,
    rayClassArtinMap_rayClassQuotient]

@[simp]
theorem orderRayArtinEquivSep_idealClass (J : integralIdealsPrimeTo (orderRayModulus O N)) :
    orderRayArtinEquivSep O N (orderRayClassMk O N (contractToOrderPrimeTo O N J)) =
      rayClassArtinMap (orderRayModulus O N) (isAdmissibleModulus_orderRayClassFieldSep O N)
        (idealClass (orderRayModulus O N) J) := by
  rw [← rayToOrderRayClass_idealClass, orderRayArtinEquivSep_rayToOrderRayClass]

theorem isArithFrobAt_orderRayArtinEquivSep_idealClass
    (J : integralIdealsPrimeTo (orderRayModulus O N))
    (Q : Ideal (𝓞 (orderRayClassFieldSep O N))) [Q.IsPrime] [Q.LiesOver (J : Ideal (𝓞 K))] :
    IsArithFrobAt (𝓞 K)
      (orderRayArtinEquivSep O N (orderRayClassMk O N (contractToOrderPrimeTo O N J))) Q := by
  rw [orderRayArtinEquivSep_idealClass]
  exact isArithFrobAt_rayClassArtinMap_idealClass _ J Q

theorem ncard_primesOver_orderRayClassFieldSep_eq_finrank_iff
    (J : integralIdealsPrimeTo (orderRayModulus O N)) [(J : Ideal (𝓞 K)).IsMaximal] :
    ((J : Ideal (𝓞 K)).primesOver (𝓞 (orderRayClassFieldSep O N))).ncard =
        Module.finrank K (orderRayClassFieldSep O N) ↔
      (contractToOrderPrimeTo O N J : O.invertibleProperFractionalIdeals) ∈
        orderPrincipalOneSubgroup O N := by
  rw [ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
      (isAdmissibleModulus_orderRayClassFieldSep O N),
    ← orderRayArtinEquivSep_idealClass, MulEquiv.map_eq_one_iff, orderRayClassMk_eq_one_iff]

theorem finrank_orderRayClassFieldSep :
    Module.finrank K (orderRayClassFieldSep O N) = Nat.card (OrderRayClassGroup O N) := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (orderRayArtinEquivSep O N).toEquiv]

theorem fieldRange_eq_orderRayClassFieldSep_iff {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (ι : L →ₐ[K] SeparableClosure K) :
    ι.fieldRange = orderRayClassFieldSep O N ↔
      (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range =
        (orderRayIdeleQuotient O N).ker := by
  rw [← globalNormSubgroup_fixingOpenNormalSubgroup, ← orderRayNormSubgroup_toSubgroup,
    ← globalClassField_eq_iff (orderRayNormSubgroup O N)
      ⟨_, isAbelianClassFieldLayer_fixingOpenNormalSubgroup⟩,
    ← classField_fixingOpenNormalSubgroup ι, orderRayClassFieldSep_def, eq_comm,
    (classField_injective K).eq_iff, Subtype.ext_iff]

theorem orderRayClassFieldSep_unique {L : Type} [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] (ι : L →ₐ[K] SeparableClosure K)
    (hadm : IsAdmissibleModulus K L (orderRayModulus O N))
    (hker : (rayClassArtinMap (orderRayModulus O N) hadm).ker = (rayToOrderRayClass O N).ker) :
    ι.fieldRange = orderRayClassFieldSep O N := by
  refine (fieldRange_eq_orderRayClassFieldSep_iff O N ι).mpr ?_
  have h1 : (rayClassQuotient (orderRayModulus O N)).ker ≤
      (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
    rw [ker_rayClassQuotient]
    exact isAdmissibleModulus_iff.mp hadm
  have h2 := congrArg (Subgroup.comap (rayClassQuotient (orderRayModulus O N))) hker
  rw [ker_rayClassArtinMap, Subgroup.comap_map_eq, sup_eq_left.mpr h1,
    ← ker_orderRayIdeleQuotient] at h2
  exact h2

theorem orderRayClassFieldSep_le_iff {O' : NumberFieldOrder K} {M : ℕ} [NeZero M] :
    orderRayClassFieldSep O N ≤ orderRayClassFieldSep O' M ↔
      (orderRayIdeleQuotient O' M).ker ≤ (orderRayIdeleQuotient O N).ker :=
  (globalClassField_orderReversing (orderRayNormSubgroup O' M)
    (orderRayNormSubgroup O N)).symm.trans (orderRayNormSubgroup_le_iff O' M)

end OrderRayClassField

section ComplexOrderRayClassField

/-- Canonical `K`-embedding `SeparableClosure K →ₐ[K] ℂ` for a subfield `K ⊆ ℂ`. -/
def sepToComplex (K : Type) [Field K] [Algebra K ℂ] : SeparableClosure K →ₐ[K] ℂ :=
  IsAlgClosed.lift

/-- Söhngen ray class field `K_{O, N} ⊆ ℂ` viewed as an intermediate field over `K = ℚ(√D)`. -/
def orderRayClassFieldOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    IntermediateField ↥(imagQuadField D) ℂ :=
  (orderRayClassFieldSep (quadOrder D hD) N).map (sepToComplex ↥(imagQuadField D))

/-- Söhngen ray class field `K_{O, N} ⊆ ℂ` viewed as an intermediate field over `ℚ`. -/
def orderRayClassField (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    IntermediateField ℚ ℂ :=
  (orderRayClassFieldOver D hD N).restrictScalars ℚ

/-- Canonical `K`-isomorphism between `orderRayClassFieldSep` and `orderRayClassFieldOver`. -/
def orderRayClassFieldSepEquivOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    ↥(orderRayClassFieldSep (quadOrder D hD) N) ≃ₐ[↥(imagQuadField D)]
      ↥(orderRayClassFieldOver D hD N) :=
  IntermediateField.equivMap (orderRayClassFieldSep (quadOrder D hD) N)
    (sepToComplex ↥(imagQuadField D))

theorem orderRayClassFieldOver_def (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    orderRayClassFieldOver D hD N =
      (orderRayClassFieldSep (quadOrder D hD) N).map (sepToComplex ↥(imagQuadField D)) := (rfl)

theorem orderRayClassField_def (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    orderRayClassField D hD N = (orderRayClassFieldOver D hD N).restrictScalars ℚ := (rfl)

instance finiteDimensional_orderRayClassFieldOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    FiniteDimensional ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N) :=
  Module.Finite.equiv (orderRayClassFieldSepEquivOver D hD N).toLinearEquiv

instance numberField_orderRayClassFieldOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    NumberField ↥(orderRayClassFieldOver D hD N) :=
  have : FiniteDimensional ℚ ↥(orderRayClassFieldOver D hD N) :=
    FiniteDimensional.trans ℚ ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N)
  ⟨⟩

instance isAbelianGalois_orderRayClassFieldOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    IsAbelianGalois ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N) :=
  IsAbelianGalois.of_algHom (orderRayClassFieldSepEquivOver D hD N).symm.toAlgHom

instance finiteDimensional_orderRayClassField (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    FiniteDimensional ℚ ↥(orderRayClassField D hD N) :=
  FiniteDimensional.trans ℚ ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N)

instance numberField_orderRayClassField (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    NumberField ↥(orderRayClassField D hD N) := ⟨⟩

/-- Artin isomorphism `I(O, N) / P₁(O, N) ≃* Gal(K_{O, N} / K)` in `ℂ`. -/
def orderRayArtinEquiv (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    OrderRayClassGroup (quadOrder D hD) N ≃*
      Gal(orderRayClassFieldOver D hD N / ↥(imagQuadField D)) :=
  (orderRayArtinEquivSep (quadOrder D hD) N).trans
    (AlgEquiv.autCongr (orderRayClassFieldSepEquivOver D hD N))

theorem isAdmissibleModulus_orderRayClassFieldOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    [NeZero N] :
    IsAdmissibleModulus ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N)
      (orderRayModulus (quadOrder D hD) N) :=
  IsAdmissibleModulus.of_algHom (orderRayClassFieldSepEquivOver D hD N).symm.toAlgHom
    (isAdmissibleModulus_orderRayClassFieldSep (quadOrder D hD) N)

theorem orderRayArtinEquiv_rayToOrderRayClass (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : RayClassGroup (orderRayModulus (quadOrder D hD) N)) :
    orderRayArtinEquiv D hD N (rayToOrderRayClass (quadOrder D hD) N x) =
      rayClassArtinMap (orderRayModulus (quadOrder D hD) N)
        (isAdmissibleModulus_orderRayClassFieldOver D hD N) x := by
  let e := orderRayClassFieldSepEquivOver D hD N
  have he : e.toAlgHom.restrictNormalHom
      (rayClassArtinMap (orderRayModulus (quadOrder D hD) N)
        (isAdmissibleModulus_orderRayClassFieldOver D hD N) x) =
      orderRayArtinEquivSep (quadOrder D hD) N (rayToOrderRayClass (quadOrder D hD) N x) := by
    rw [restrictNormalHom_rayClassArtinMap, orderRayArtinEquivSep_rayToOrderRayClass]
  ext y
  obtain ⟨z, rfl⟩ := e.surjective y
  have h1 := AlgHom.restrictNormalHom_commutes e.toAlgHom
    (rayClassArtinMap (orderRayModulus (quadOrder D hD) N)
      (isAdmissibleModulus_orderRayClassFieldOver D hD N) x) z
  have hlhs : orderRayArtinEquiv D hD N (rayToOrderRayClass (quadOrder D hD) N x) (e z) =
      e (orderRayArtinEquivSep (quadOrder D hD) N
        (rayToOrderRayClass (quadOrder D hD) N x) z) := by
    simp [orderRayArtinEquiv, AlgEquiv.autCongr_apply, e]
  rw [hlhs, ← he]
  exact congrArg Subtype.val h1

@[simp]
theorem orderRayArtinEquiv_orderRayIdeleQuotient (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (c : IdeleClassGroup (𝓞 ↥(imagQuadField D)) ↥(imagQuadField D)) :
    orderRayArtinEquiv D hD N (orderRayIdeleQuotient (quadOrder D hD) N c) =
      ideleClassArtinMap ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N) c := by
  rw [orderRayIdeleQuotient_apply, orderRayArtinEquiv_rayToOrderRayClass,
    rayClassArtinMap_rayClassQuotient]

theorem ncard_primesOver_orderRayClassFieldOver_eq_finrank_iff (D : ℤ) (hD : IsNegDiscr D)
    (N : ℕ) [NeZero N] (J : integralIdealsPrimeTo (orderRayModulus (quadOrder D hD) N))
    [(J : Ideal (𝓞 ↥(imagQuadField D))).IsMaximal] :
    ((J : Ideal (𝓞 ↥(imagQuadField D))).primesOver
        (𝓞 ↥(orderRayClassFieldOver D hD N))).ncard =
        Module.finrank ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N) ↔
      (contractToOrderPrimeTo (quadOrder D hD) N J :
        (quadOrder D hD).invertibleProperFractionalIdeals) ∈
        orderPrincipalOneSubgroup (quadOrder D hD) N := by
  rw [ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
      (isAdmissibleModulus_orderRayClassFieldOver D hD N),
    ← orderRayArtinEquiv_rayToOrderRayClass, rayToOrderRayClass_idealClass,
    MulEquiv.map_eq_one_iff, orderRayClassMk_eq_one_iff]

theorem finrank_orderRayClassFieldOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Module.finrank ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N) =
      Nat.card (OrderRayClassGroup (quadOrder D hD) N) := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr (orderRayArtinEquiv D hD N).toEquiv]

theorem orderRayClassFieldOver_unique (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (L : IntermediateField ↥(imagQuadField D) ℂ) [NumberField L]
    [IsAbelianGalois ↥(imagQuadField D) L]
    (hnorm : (ideleClassNormMap ↥(imagQuadField D) L :
        IdeleClassGroup (𝓞 L) L →*
          IdeleClassGroup (𝓞 ↥(imagQuadField D)) ↥(imagQuadField D)).range =
      (orderRayIdeleQuotient (quadOrder D hD) N).ker) :
    L = orderRayClassFieldOver D hD N := by
  let ι : L →ₐ[↥(imagQuadField D)] SeparableClosure ↥(imagQuadField D) := IsSepClosed.lift
  have hsep : ι.fieldRange = orderRayClassFieldSep (quadOrder D hD) N :=
    (fieldRange_eq_orderRayClassFieldSep_iff (quadOrder D hD) N ι).mpr hnorm
  have hmap : ((sepToComplex ↥(imagQuadField D)).comp ι).fieldRange =
      orderRayClassFieldOver D hD N := by
    rw [← AlgHom.map_fieldRange, hsep]
    rfl
  rw [← IntermediateField.fieldRange_val L, ← IntermediateField.normalClosure_eq_fieldRange L.val,
    IntermediateField.normalClosure_eq_fieldRange ((sepToComplex ↥(imagQuadField D)).comp ι),
    hmap]

theorem orderRayClassField_unique (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (L : IntermediateField ↥(imagQuadField D) ℂ) [NumberField L]
    [IsAbelianGalois ↥(imagQuadField D) L]
    (hnorm : (ideleClassNormMap ↥(imagQuadField D) L :
        IdeleClassGroup (𝓞 L) L →*
          IdeleClassGroup (𝓞 ↥(imagQuadField D)) ↥(imagQuadField D)).range =
      (orderRayIdeleQuotient (quadOrder D hD) N).ker) :
    L.restrictScalars ℚ = orderRayClassField D hD N := by
  rw [orderRayClassField_def, orderRayClassFieldOver_unique D hD N L hnorm]

end ComplexOrderRayClassField

end Papers.arxiv_2505_09163

