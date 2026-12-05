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

public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2505_09163.OrderRayClassField
public import TauCeti.FieldTheory.Galois.Abelian.Maximal

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import PaperLib.NumberTheory.NumberField.BauerSplitting
import Mathlib.GroupTheory.Complement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Cyclotomic.ResidueDegree
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Global.Orders.Functoriality
import TauCeti.NumberTheory.NumberField.Global.Orders.Hom
import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.Conductor
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.RingTheory.DedekindDomain.Ideal.Away
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Galois Structure and Tower Functoriality of Söhngen Ray Class Fields

This module proves Lemma 4.1, cyclotomic inclusions `ζ_N ∈ K_{O, N}`,
complex conjugation invariance, Galoisness over `ℚ`, and the semidirect product decomposition of
`Gal(K_{O, N} / ℚ)` for Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin, *Inverse limits of CM
points on certain Shimura varieties* (`arXiv:2505.09163`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_09163.orderRayClassField_mono_level`,
  `Papers.arxiv_2505_09163.restrictNormalHom_orderRayArtinEquiv`,
  `Papers.arxiv_2505_09163.orderRayClassField_anti_order`,
  `Papers.arxiv_2505_09163.iSup_orderRayClassField_eq_maximalAbelian`: Lemma 4.1.
* `Papers.arxiv_2505_09163.imagQuadField_le_orderRayClassField`,
  `Papers.arxiv_2505_09163.zetaN_mem_orderRayClassField`: cyclotomic inclusion `ζ_N ∈ K_{O, N}`.
* `Papers.arxiv_2505_09163.imagQuadConjAut`, `Papers.arxiv_2505_09163.orderRayConjAction`,
  `Papers.arxiv_2505_09163.conjOrderRayClassGroup`,
  `Papers.arxiv_2505_09163.conj_mem_orderRayClassField`,
  `Papers.arxiv_2505_09163.isGalois_orderRayClassField_over_rat`,
  `Papers.arxiv_2505_09163.conjOrderRayAut`: conjugation invariance and Galois closure.
* `Papers.arxiv_2505_09163.conj_orderRayArtinEquiv`,
  `Papers.arxiv_2505_09163.galOrderRayOverRatEquivSemidirect`,
  `Papers.arxiv_2505_09163.isGalois_imagQuadMaxAbelian_over_rat`: semidirect product
  decomposition and Galois property of `K^{ab} / ℚ`.

## Source correspondence

* `CM-points_0514_.tex`, lines 295–345 and Lemma 4.1: inclusion relations, exhaustion of
  `K^{ab}`, cyclotomic inclusion,
  conjugation invariance, and `Gal(K_{O, N} / ℚ)`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex IntermediateField IsDedekindDomain NumberField Polynomial
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped ComplexConjugate NumberField nonZeroDivisors

/-! ### Lemma 4.1: Monotonicity in Level, Antitonicity in Order, and Exhaustion of `K^{ab}` -/

section Lemma41

theorem orderRayClassLevelMap_comp_rayToOrderRayClass {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {N M : ℕ} [NeZero N] [NeZero M] (hdvd : N ∣ M) :
    (orderRayClassLevelMap O hdvd).comp (rayToOrderRayClass O M) =
      (rayToOrderRayClass O N).comp (classMap (orderRayModulus_dvd_of_dvd O hdvd)) := by
  apply RayClassGroup.hom_ext
  ext J
  simp only [MonoidHom.comp_apply, rayToOrderRayClass_idealClass, orderRayClassLevelMap_mk,
    classMap_idealClass]
  congr 1
  apply Subtype.ext
  rw [Subgroup.coe_inclusion, contractToOrderPrimeTo_val, contractToOrderPrimeTo_val]
  congr 2
  ext1
  simp [coe_integralIdealsPrimeToInclusion]

theorem orderRayClassLevelMap_orderRayIdeleQuotient {K : Type} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {N M : ℕ} [NeZero N] [NeZero M] (hdvd : N ∣ M)
    (c : IdeleClassGroup (𝓞 K) K) :
    orderRayClassLevelMap O hdvd (orderRayIdeleQuotient O M c) =
      orderRayIdeleQuotient O N c := by
  rw [orderRayIdeleQuotient_apply, orderRayIdeleQuotient_apply, ← MonoidHom.comp_apply,
    orderRayClassLevelMap_comp_rayToOrderRayClass, MonoidHom.comp_apply,
    classMap_rayClassQuotient]

theorem ker_orderRayIdeleQuotient_anti_of_dvd {K : Type} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {N M : ℕ} [NeZero N] [NeZero M] (hdvd : N ∣ M) :
    (orderRayIdeleQuotient O M).ker ≤ (orderRayIdeleQuotient O N).ker := by
  intro c hc
  rw [MonoidHom.mem_ker, ← orderRayClassLevelMap_orderRayIdeleQuotient O hdvd c,
    MonoidHom.mem_ker.mp hc, map_one]

theorem orderRayClassFieldSep_mono_level {K : Type} [Field K] [NumberField K]
    (O : NumberFieldOrder K) {N M : ℕ} [NeZero N] [NeZero M] (hdvd : N ∣ M) :
    orderRayClassFieldSep O N ≤ orderRayClassFieldSep O M :=
  (orderRayClassFieldSep_le_iff O N).mpr (ker_orderRayIdeleQuotient_anti_of_dvd O hdvd)

theorem orderRayClassFieldOver_mono_level (D : ℤ) (hD : IsNegDiscr D)
    {N M : ℕ} [NeZero N] [NeZero M] (hdvd : N ∣ M) :
    orderRayClassFieldOver D hD N ≤ orderRayClassFieldOver D hD M := by
  rw [orderRayClassFieldOver_def, orderRayClassFieldOver_def]
  exact IntermediateField.map_mono (sepToComplex _)
    (orderRayClassFieldSep_mono_level (quadOrder D hD) hdvd)

theorem orderRayClassField_mono_level (D : ℤ) (hD : IsNegDiscr D)
    {N M : ℕ} [NeZero N] [NeZero M] (hdvd : N ∣ M) :
    orderRayClassField D hD N ≤ orderRayClassField D hD M := by
  rw [orderRayClassField_def, orderRayClassField_def]
  exact orderRayClassFieldOver_mono_level D hD hdvd

theorem restrictNormalHom_orderRayArtinEquiv (D : ℤ) (hD : IsNegDiscr D)
    {N M : ℕ} [NeZero N] [NeZero M] (hdvd : N ∣ M)
    (x : OrderRayClassGroup (quadOrder D hD) M) :
    (IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hdvd)).restrictNormalHom
        (orderRayArtinEquiv D hD M x) =
      orderRayArtinEquiv D hD N (orderRayClassLevelMap (quadOrder D hD) hdvd x) := by
  obtain ⟨c, rfl⟩ := orderRayIdeleQuotient_surjective (quadOrder D hD) M x
  rw [orderRayArtinEquiv_orderRayIdeleQuotient, restrictNormalHom_ideleClassArtinMap,
    orderRayClassLevelMap_orderRayIdeleQuotient, orderRayArtinEquiv_orderRayIdeleQuotient]

private theorem mem_coe_contractToOrderPrimeTo {K : Type*} [Field K] [NumberField K]
    (O : NumberFieldOrder K) (N : ℕ) [NeZero N]
    (J : integralIdealsPrimeTo (orderRayModulus O N)) (y : K) :
    y ∈ ((contractToOrderPrimeTo O N J : O.invertibleProperFractionalIdeals) :
      FractionalIdeal (nonZeroDivisors O.toSubalgebra) K) ↔
      ∃ z : 𝓞 K, z ∈ (J : Ideal (𝓞 K)) ∧ z ∈ O.toRingOfIntegers ∧ (z : K) = y := by
  rw [contractToOrderPrimeTo_val, O.coe_integralIdealsAwayConductorToInvertible_apply,
    NumberFieldOrder.mem_coeIdeal_map_toRingOfIntegersEquiv]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [O.coe_integralIdealsAwayConductorEquiv_symm_apply, Ideal.mem_comap,
      coe_integralIdealsPrimeToInclusion] at hz
    exact ⟨z.1, hz, z.2, rfl⟩
  · rintro ⟨z, hzJ, hzO, rfl⟩
    refine ⟨⟨z, hzO⟩, ?_, rfl⟩
    simpa [O.coe_integralIdealsAwayConductorEquiv_symm_apply,
      coe_integralIdealsPrimeToInclusion] using hzJ

private theorem mapInvertible_ofLE_contractToOrderPrimeTo {K : Type*} [Field K] [NumberField K]
    {O₁ O₂ : NumberFieldOrder K} (hO : O₁.toSubalgebra ≤ O₂.toSubalgebra) (N : ℕ) [NeZero N]
    (J₁ : integralIdealsPrimeTo (orderRayModulus O₁ N)) :
    (NumberFieldOrder.Hom.ofLE hO).mapInvertible (contractToOrderPrimeTo O₁ N J₁) =
      contractToOrderPrimeTo O₂ N (integralIdealsPrimeToInclusion
        (orderRayModulus_dvd_of_le hO N) J₁) := by
  let f := NumberFieldOrder.Hom.ofLE hO
  let J₂ := integralIdealsPrimeToInclusion (orderRayModulus_dvd_of_le hO N) J₁
  apply Units.ext
  rw [NumberFieldOrder.Hom.coe_mapInvertible, ← FractionalIdeal.coeToSubmodule_inj,
    NumberFieldOrder.Hom.coe_mapFractionalIdeal]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [NumberFieldOrder.Hom.ofLE_apply]
    obtain ⟨z, hzJ, hzO₁, rfl⟩ := (mem_coe_contractToOrderPrimeTo O₁ N J₁ y).mp hy
    have hzJ₂ : z ∈ (J₂ : Ideal (𝓞 K)) := by
      simpa [J₂, coe_integralIdealsPrimeToInclusion] using hzJ
    exact (mem_coe_contractToOrderPrimeTo O₂ N J₂ (z : K)).mpr
      ⟨z, hzJ₂, NumberFieldOrder.toRingOfIntegers_le_toRingOfIntegers_iff.mpr hO hzO₁, rfl⟩
  · intro y hy
    obtain ⟨z, hzJ₂, hzO₂, rfl⟩ := (mem_coe_contractToOrderPrimeTo O₂ N J₂ y).mp hy
    have hzJ : z ∈ (J₁ : Ideal (𝓞 K)) := by
      simpa [J₂, coe_integralIdealsPrimeToInclusion] using hzJ₂
    have hsup : (J₁ : Ideal (𝓞 K)) ⊔ O₁.conductor = ⊤ := by
      have h := (O₁.mem_integralIdealsPrimeTo_conductorModulus_iff.mp
        (integralIdealsPrimeToInclusion (conductorModulus_dvd_orderRayModulus O₁ N) J₁).2).2
      simpa [coe_integralIdealsPrimeToInclusion] using h
    obtain ⟨j, hjJ, c, hc, hjc⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hsup)
    have hjO₁ : j ∈ O₁.toRingOfIntegers := by
      rw [eq_sub_of_add_eq hjc]
      exact O₁.toRingOfIntegers.sub_mem O₁.toRingOfIntegers.one_mem
        (O₁.conductor_le_toRingOfIntegers hc)
    have hj_mem : (j : K) ∈ ((contractToOrderPrimeTo O₁ N J₁ :
        O₁.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :=
      (mem_coe_contractToOrderPrimeTo O₁ N J₁ (j : K)).mpr ⟨j, hjJ, hjO₁, rfl⟩
    have hzcO₁ : z * c ∈ O₁.toRingOfIntegers := O₁.mem_toRingOfIntegers.mpr <| by
      simpa [mul_comm] using (O₁.mem_conductor_iff c).mp hc z
    have hzc_mem : ((z * c : 𝓞 K) : K) ∈ ((contractToOrderPrimeTo O₁ N J₁ :
        O₁.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O₁.toSubalgebra) K) :=
      (mem_coe_contractToOrderPrimeTo O₁ N J₁ _).mpr
        ⟨z * c, Ideal.mul_mem_right c _ hzJ, hzcO₁, rfl⟩
    have heq : (z : K) = (⟨(z : K), O₂.mem_toRingOfIntegers.mp hzO₂⟩ : O₂.toSubalgebra) •
        f (j : K) + (1 : O₂.toSubalgebra) • f ((z * c : 𝓞 K) : K) := by
      change (z : K) = (z : K) * f (j : K) + (1 : K) * f ((z * c : 𝓞 K) : K)
      rw [NumberFieldOrder.Hom.ofLE_apply, NumberFieldOrder.Hom.ofLE_apply]
      have hjcK : (j : K) + (c : K) = 1 := by exact_mod_cast hjc
      calc (z : K) = (z : K) * ((j : K) + (c : K)) := by rw [hjcK, mul_one]
        _ = (z : K) * (j : K) + (1 : K) * ((z * c : 𝓞 K) : K) := by push_cast; ring
    change (z : K) ∈ Submodule.span O₂.toSubalgebra _
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j : K), hj_mem, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hzc_mem, rfl⟩))

theorem ker_orderRayIdeleQuotient_anti_of_le {K : Type} [Field K] [NumberField K]
    {O₁ O₂ : NumberFieldOrder K} (hO : O₁.toSubalgebra ≤ O₂.toSubalgebra) (N : ℕ) [NeZero N] :
    (orderRayIdeleQuotient O₁ N).ker ≤ (orderRayIdeleQuotient O₂ N).ker := by
  intro c hc
  rw [MonoidHom.mem_ker, orderRayIdeleQuotient_apply] at hc ⊢
  obtain ⟨J₁, hJ₁⟩ := idealClass_surjective (orderRayModulus O₁ N)
    (rayClassQuotient (orderRayModulus O₁ N) c)
  rw [← hJ₁, rayToOrderRayClass_idealClass, orderRayClassMk_eq_one_iff] at hc
  let hdvd := orderRayModulus_dvd_of_le hO N
  have hJ₂ : idealClass (orderRayModulus O₂ N) (integralIdealsPrimeToInclusion hdvd J₁) =
      rayClassQuotient (orderRayModulus O₂ N) c := by
    rw [← classMap_idealClass hdvd J₁, hJ₁, classMap_rayClassQuotient]
  rw [← hJ₂, rayToOrderRayClass_idealClass, orderRayClassMk_eq_one_iff]
  obtain ⟨α₁, β₁, hα₁0, hβ₁0, hα₁, hβ₁, hmul⟩ :=
    (mem_orderPrincipalOneSubgroup_iff_exists_div (O := O₁) (N := N)).mp hc
  let f := NumberFieldOrder.Hom.ofLE hO
  refine (mem_orderPrincipalOneSubgroup_iff_exists_div (O := O₂) (N := N)).mpr
    ⟨f.toOrderHom α₁, f.toOrderHom β₁,
      fun h ↦ hα₁0 (f.toOrderHom_injective (by simpa using h)),
      fun h ↦ hβ₁0 (f.toOrderHom_injective (by simpa using h)),
      by simpa [Ideal.map_span] using Ideal.mem_map_of_mem f.toOrderHom hα₁,
      by simpa [Ideal.map_span] using Ideal.mem_map_of_mem f.toOrderHom hβ₁, ?_⟩
  have hmap := congrArg f.mapFractionalIdeal hmul
  rw [map_mul, NumberFieldOrder.Hom.mapFractionalIdeal_spanSingleton,
    NumberFieldOrder.Hom.mapFractionalIdeal_spanSingleton, ← f.toOrderHom_apply α₁,
    ← f.toOrderHom_apply β₁, ← NumberFieldOrder.Hom.coe_mapInvertible,
    mapInvertible_ofLE_contractToOrderPrimeTo hO N J₁] at hmap
  exact hmap

theorem orderRayClassFieldSep_anti_order {K : Type} [Field K] [NumberField K]
    {O₁ O₂ : NumberFieldOrder K} (hO : O₁.toSubalgebra ≤ O₂.toSubalgebra) (N : ℕ) [NeZero N] :
    orderRayClassFieldSep O₂ N ≤ orderRayClassFieldSep O₁ N :=
  (orderRayClassFieldSep_le_iff O₂ N).mpr (ker_orderRayIdeleQuotient_anti_of_le hO N)

theorem orderRayClassFieldOver_anti_order (D : ℤ)
    {O₁ O₂ : NumberFieldOrder ↥(imagQuadField D)}
    (hO : O₁.toSubalgebra ≤ O₂.toSubalgebra) (N : ℕ) [NeZero N] :
    (orderRayClassFieldSep O₂ N).map (sepToComplex ↥(imagQuadField D)) ≤
      (orderRayClassFieldSep O₁ N).map (sepToComplex ↥(imagQuadField D)) :=
  IntermediateField.map_mono (sepToComplex _) (orderRayClassFieldSep_anti_order hO N)

theorem orderRayClassField_anti_order (D : ℤ)
    {O₁ O₂ : NumberFieldOrder ↥(imagQuadField D)}
    (hO : O₁.toSubalgebra ≤ O₂.toSubalgebra) (N : ℕ) [NeZero N] :
    ((orderRayClassFieldSep O₂ N).map (sepToComplex ↥(imagQuadField D))).restrictScalars ℚ ≤
      ((orderRayClassFieldSep O₁ N).map
        (sepToComplex ↥(imagQuadField D))).restrictScalars ℚ :=
  orderRayClassFieldOver_anti_order D hO N

theorem ker_rayToOrderRayClass_maximalNumberFieldOrder {K : Type*} [Field K] [NumberField K]
    (N : ℕ) [NeZero N] :
    (rayToOrderRayClass (maximalNumberFieldOrder K) N).ker = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  obtain ⟨J, rfl⟩ := idealClass_surjective (orderRayModulus (maximalNumberFieldOrder K) N) x
  rw [MonoidHom.mem_ker, rayToOrderRayClass_idealClass, orderRayClassMk_eq_one_iff] at hx
  obtain ⟨α, β, hα0, hβ0, hα1, hβ1, hmul⟩ :=
    exists_mul_span_singleton_of_contractToOrderPrimeTo_mem (maximalNumberFieldOrder K) N hx
  refine (idealClass_eq_one_iff_exists_integral J).mpr
    ⟨Units.mk0 (α : K) (RingOfIntegers.coe_ne_zero_iff.mpr hα0),
      Units.mk0 (β : K) (RingOfIntegers.coe_ne_zero_iff.mpr hβ0), α, β, ?_, ?_, rfl, rfl, hmul⟩
  · exact isCongrOne_of_sub_one_mem rfl
      (by simpa [orderRayModulus_finitePart, NumberFieldOrder.conductor_maximal] using hα1)
      (fun w hw ↦ by simp at hw)
  · exact isCongrOne_of_sub_one_mem rfl
      (by simpa [orderRayModulus_finitePart, NumberFieldOrder.conductor_maximal] using hβ1)
      (fun w hw ↦ by simp at hw)

theorem orderRayIdeleQuotient_ker_maximalNumberFieldOrder {K : Type} [Field K] [NumberField K]
    (N : ℕ) [NeZero N] :
    (orderRayIdeleQuotient (maximalNumberFieldOrder K) N).ker =
      raySubgroup (orderRayModulus (maximalNumberFieldOrder K) N) := by
  rw [ker_orderRayIdeleQuotient, ker_rayToOrderRayClass_maximalNumberFieldOrder,
    MonoidHom.comap_bot, ker_rayClassQuotient]

theorem orderRayClassFieldSep_maximalNumberFieldOrder {K : Type} [Field K] [NumberField K]
    (N : ℕ) [NeZero N] :
    orderRayClassFieldSep (maximalNumberFieldOrder K) N =
      rayClassField (orderRayModulus (maximalNumberFieldOrder K) N) := by
  have hsub : orderRayNormSubgroup (maximalNumberFieldOrder K) N =
      rayNormSubgroup (orderRayModulus (maximalNumberFieldOrder K) N) :=
    Subtype.ext <| OpenSubgroup.toSubgroup_injective <| by
      rw [orderRayNormSubgroup_toSubgroup, rayNormSubgroup_toSubgroup,
        orderRayIdeleQuotient_ker_maximalNumberFieldOrder]
  rw [orderRayClassFieldSep_def, hsub, rayClassField_def]

/-- Maximal abelian extension `K^{ab} ⊆ ℂ` of `K = ℚ(√D)` viewed over `ℚ`. -/
def imagQuadMaxAbelian (D : ℤ) : IntermediateField ℚ ℂ :=
  (TauCeti.maximalAbelianExtension ↥(imagQuadField D) ℂ).restrictScalars ℚ

theorem imagQuadMaxAbelian_def (D : ℤ) :
    imagQuadMaxAbelian D =
      (TauCeti.maximalAbelianExtension ↥(imagQuadField D) ℂ).restrictScalars ℚ := (rfl)

private theorem exists_mem_orderRayClassFieldOver_of_mem_maximalAbelian (D : ℤ)
    (hD : IsNegDiscr D) {x : ℂ}
    (hx : x ∈ TauCeti.maximalAbelianExtension ↥(imagQuadField D) ℂ) :
    ∃ N : DivPoset, x ∈ orderRayClassFieldOver D hD (N.val : ℕ) := by
  let K := ↥(imagQuadField D)
  obtain ⟨L, hLab, hxL⟩ := mem_maximalAbelianExtension_iff.mp hx
  let E : IntermediateField K ℂ := IntermediateField.adjoin K ({x} : Set ℂ)
  have hEab : IsAbelianGalois K E := le_maximalAbelianExtension_iff.mp
    ((IntermediateField.adjoin_simple_le_iff.mpr hxL).trans (le_maximalAbelianExtension L))
  have hx_int : IsIntegral K x :=
    have : Algebra.IsAlgebraic K L := hLab.1.2.toIsAlgebraic
    (Algebra.IsIntegral.isIntegral (⟨x, hxL⟩ : L)).map L.val
  have hfinK : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hx_int
  have hfinQ : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have hnf : NumberField E := ⟨⟩
  let N : ℕ := Ideal.absNorm (abelianConductor K E).finitePart
  let Np : DivPoset := DivPoset.ofNat N
    (Nat.pos_of_ne_zero
      (Ideal.absNorm_eq_zero_iff.not.mpr (abelianConductor K E).finitePart_ne_bot))
  have hdvd : abelianConductor K E ∣ orderRayModulus (maximalNumberFieldOrder K) Np.val := by
    rw [Modulus.dvd_iff, orderRayModulus_finitePart, orderRayModulus_infinitePart,
      NumberFieldOrder.conductor_maximal, Ideal.top_mul]
    refine ⟨Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)),
      fun w hw ↦ False.elim (have := isTotallyComplex_imagQuadField hD
        not_isReal_of_isTotallyComplex w.1 w.2)⟩
    simpa [Np, N] using Ideal.absNorm_mem (abelianConductor K E).finitePart
  let ι : E →ₐ[K] SeparableClosure K := IsSepClosed.lift
  have hι : ι.fieldRange ≤ orderRayClassFieldSep (maximalNumberFieldOrder K) Np.val := by
    rw [orderRayClassFieldSep_maximalNumberFieldOrder]
    exact (isAdmissibleModulus_iff_le_rayClassField
      (orderRayModulus (maximalNumberFieldOrder K) Np.val) ι).mp
      ((isAdmissibleModulus_iff_abelianConductor_dvd _).mpr hdvd)
  have hleSep : ι.fieldRange ≤ orderRayClassFieldSep (quadOrder D hD) Np.val :=
    hι.trans (orderRayClassFieldSep_anti_order
      ((quadOrder D hD).le_ringOfIntegers.trans_eq
        (maximalNumberFieldOrder_toSubalgebra K).symm) _)
  have hmap : ((sepToComplex K).comp ι).fieldRange ≤ orderRayClassFieldOver D hD Np.val := by
    rw [← AlgHom.map_fieldRange, orderRayClassFieldOver_def]
    exact IntermediateField.map_mono (sepToComplex K) hleSep
  have hnorm : Normal K E := hEab.1.2
  have hfr : ((sepToComplex K).comp ι).fieldRange = E := by
    rw [← IntermediateField.normalClosure_eq_fieldRange ((sepToComplex K).comp ι)]
    exact IntermediateField.normalClosure_eq_fieldRange E.val ▸ IntermediateField.fieldRange_val E
  rw [hfr] at hmap
  exact ⟨Np, hmap (IntermediateField.mem_adjoin_simple_self K x)⟩

theorem iSup_orderRayClassFieldOver_eq_maximalAbelian (D : ℤ) (hD : IsNegDiscr D) :
    (⨆ N : DivPoset, orderRayClassFieldOver D hD (N.val : ℕ)) =
      TauCeti.maximalAbelianExtension ↥(imagQuadField D) ℂ := by
  refine le_antisymm (iSup_le fun N ↦ le_maximalAbelianExtension _) fun x hx ↦ ?_
  obtain ⟨N, hxN⟩ := exists_mem_orderRayClassFieldOver_of_mem_maximalAbelian D hD hx
  exact le_iSup (fun N : DivPoset ↦ orderRayClassFieldOver D hD (N.val : ℕ)) N hxN

theorem iSup_orderRayClassField_eq_maximalAbelian (D : ℤ) (hD : IsNegDiscr D) :
    (⨆ N : DivPoset, orderRayClassField D hD (N.val : ℕ)) = imagQuadMaxAbelian D := by
  refine le_antisymm (iSup_le fun N x hx ↦ ?_) fun x hx ↦ ?_
  · rw [orderRayClassField_def] at hx
    exact (le_maximalAbelianExtension (orderRayClassFieldOver D hD N.val) hx : _)
  · obtain ⟨N, hxN⟩ := exists_mem_orderRayClassFieldOver_of_mem_maximalAbelian D hD hx
    exact le_iSup (fun N : DivPoset ↦ orderRayClassField D hD (N.val : ℕ)) N
      (by rw [orderRayClassField_def]; exact hxN)

end Lemma41

/-! ### Cyclotomic Inclusion `ζ_N ∈ K_{O, N}` -/

section CyclotomicInclusion

private theorem le_of_splittingPrimeSet_sdiff_finite {K : Type} [Field K] [NumberField K]
    [Algebra K ℂ] (E₁ E₂ : IntermediateField K ℂ)
    [FiniteDimensional K E₁] [FiniteDimensional K E₂] [Normal K E₁] [Normal K E₂]
    (hfin : (splittingPrimeSet K E₂ \ splittingPrimeSet K E₁).Finite) :
    E₁ ≤ E₂ := by
  let M : IntermediateField K ℂ := E₁ ⊔ E₂
  have : FiniteDimensional K M := IntermediateField.finiteDimensional_sup E₁ E₂
  have : NumberField M := have := FiniteDimensional.trans ℚ K M; ⟨⟩
  have : Normal K M := IntermediateField.normal_sup K ℂ E₁ E₂
  have : IsGalois K M := ⟨⟩
  let E₁' : IntermediateField K M := E₁.restrict le_sup_left
  let E₂' : IntermediateField K M := E₂.restrict le_sup_right
  have : Normal K E₂' := Normal.of_algEquiv (IntermediateField.restrictAlgEquiv le_sup_right)
  have hsdiff : (splittingPrimeSet K E₂' \ splittingPrimeSet K E₁').Finite := by
    rwa [← splittingPrimeSet_congr (IntermediateField.restrictAlgEquiv (le_sup_right : E₂ ≤ M)),
      ← splittingPrimeSet_congr (IntermediateField.restrictAlgEquiv (le_sup_left : E₁ ≤ M))]
  have hle' : E₁' ≤ E₂' := (NumberField.bauer_le_iff_sdiff_finite E₁' E₂').mpr hsdiff
  intro x hx
  have hxM_mem : x ∈ M := (le_sup_left : E₁ ≤ M) hx
  have hxM : (⟨x, hxM_mem⟩ : M) ∈ E₁' := (IntermediateField.mem_restrict _ _).mpr hx
  exact (IntermediateField.mem_restrict _ _).mp (hle' hxM)

theorem imagQuadField_le_orderRayClassField (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    imagQuadField D ≤ orderRayClassField D hD N := by
  intro x hx
  rw [orderRayClassField_def]
  exact (orderRayClassFieldOver D hD N).algebraMap_mem ⟨x, hx⟩

private theorem norm_int_nonneg_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] (γ : 𝓞 K) : 0 ≤ Algebra.norm ℤ γ := by
  have htp : IsTotallyPositive (γ : K) :=
    isTotallyPositive_iff.mpr fun w hw ↦ False.elim (not_isReal_of_isTotallyComplex w hw)
  have hq : 0 ≤ ((Algebra.norm ℤ γ : ℤ) : ℚ) := by
    rw [Algebra.coe_norm_int]
    exact norm_nonneg_of_isTotallyPositive htp
  exact_mod_cast hq

private theorem isCoprimeTo_of_not_mem_support {K : Type*} [Field K] [NumberField K]
    (𝔪 : Modulus K) {𝔭 : HeightOneSpectrum (𝓞 K)} (hnot : 𝔭 ∉ 𝔪.support) :
    𝔪.IsCoprimeTo 𝔭.asIdeal :=
  Modulus.isCoprimeTo_iff.mpr ⟨𝔭.ne_bot, fun w _ hdvd ↦ hnot <| by
    rwa [HeightOneSpectrum.ext (𝔭.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.le_of_dvd hdvd))]⟩

theorem zetaN_mem_orderRayClassField (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    zetaN N ∈ orderRayClassField D hD N := by
  let K := ↥(imagQuadField D)
  let O := quadOrder D hD
  have htc : IsTotallyComplex K := isTotallyComplex_imagQuadField hD
  let E₁ : IntermediateField K ℂ := IntermediateField.adjoin K ({zetaN N} : Set ℂ)
  let E₂ : IntermediateField K ℂ := orderRayClassFieldOver D hD N
  have hζC : IsPrimitiveRoot (zetaN N) N := isPrimitiveRoot_zetaN (NeZero.ne N)
  let ζ₁ : E₁ := ⟨zetaN N, IntermediateField.mem_adjoin_simple_self K (zetaN N)⟩
  have hζ₁ : IsPrimitiveRoot ζ₁ N :=
    ⟨by ext; exact hζC.pow_eq_one,
      fun l hl ↦ hζC.dvd_of_pow_eq_one l (by simpa [ζ₁] using congrArg Subtype.val hl)⟩
  have hcyc : IsCyclotomicExtension {N} K E₁ := hζC.isCyclotomicExtension_adjoin_singleton
  have hgal₁ : IsGalois K E₁ := IsCyclotomicExtension.isGalois {N} K E₁
  have hfin₁ : FiniteDimensional K E₁ :=
    IntermediateField.adjoin.finiteDimensional (hζC.isIntegral (NeZero.pos N)).tower_top
  have hnf₁ : NumberField E₁ := have := FiniteDimensional.trans ℚ K E₁; ⟨⟩
  have hle : E₁ ≤ E₂ := le_of_splittingPrimeSet_sdiff_finite E₁ E₂ <| by
    refine (orderRayModulus O N).support.finite_toSet.subset ?_
    rintro 𝔭 ⟨h𝔭₂, h𝔭₁⟩
    by_contra hnot
    apply h𝔭₁
    let J : integralIdealsPrimeTo (orderRayModulus O N) :=
      ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
        (isCoprimeTo_of_not_mem_support (orderRayModulus O N) hnot)⟩
    have hJmax : (J : Ideal (𝓞 K)).IsMaximal := 𝔭.isMaximal
    obtain ⟨α, β, _, _, hα1, hβ1, hmul⟩ := exists_mul_span_singleton_of_contractToOrderPrimeTo_mem
      O N ((ncard_primesOver_orderRayClassFieldOver_eq_finrank_iff D hD N J).mp
        ((mem_splittingPrimeSet_iff).mp h𝔭₂))
    have hαn : (Ideal.absNorm (Ideal.span {α}) : ZMod N) = 1 := by
      simpa using Ideal.natCast_absNorm_span_singleton_eq_of_sub_mem (m := N)
        (mul_nonneg (norm_int_nonneg_of_isTotallyComplex α)
          (norm_int_nonneg_of_isTotallyComplex 1)) hα1
    have hβn : (Ideal.absNorm (Ideal.span {β}) : ZMod N) = 1 := by
      simpa using Ideal.natCast_absNorm_span_singleton_eq_of_sub_mem (m := N)
        (mul_nonneg (norm_int_nonneg_of_isTotallyComplex β)
          (norm_int_nonneg_of_isTotallyComplex 1)) hβ1
    have h𝔭n : (Ideal.absNorm 𝔭.asIdeal : ZMod N) = 1 := by
      have h := congrArg (fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ZMod N)) hmul
      change (Ideal.absNorm (𝔭.asIdeal * Ideal.span {β}) : ZMod N) =
        (Ideal.absNorm (Ideal.span {α}) : ZMod N) at h
      rwa [map_mul, Nat.cast_mul, hβn, hαn, mul_one] at h
    have hN_not : (N : 𝓞 K) ∉ 𝔭.asIdeal := fun hNm ↦ hnot <| by
      rw [Finset.mem_coe, Modulus.mem_support_iff, orderRayModulus_finitePart]
      exact dvd_mul_of_dvd_right
        (Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hNm))) _
    obtain ⟨Q, hQp, hQo⟩ := (inferInstance : Nonempty (𝔭.asIdeal.primesOver (𝓞 E₁)))
    have hram : 𝔭.asIdeal.ramificationIdxIn (𝓞 E₁) = 1 := by
      rw [Ideal.ramificationIdxIn_eq_ramificationIdx 𝔭.asIdeal Q (E₁ ≃ₐ[K] E₁)]
      exact Ideal.ramificationIdx_eq_one_iff.mpr
        (IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem E₁ N hN_not Q)
    obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt K Q
      (Ideal.ne_bot_of_liesOver_of_ne_bot 𝔭.ne_bot Q)
    have hf : Q.inertiaDeg (𝓞 K) = 1 := by
      simpa using hζ₁.inertiaDeg_eq_orderOf_of_val_eq_absNorm 𝔭 hN_not Q hσ 1 (by simp [h𝔭n])
    have hinert : 𝔭.asIdeal.inertiaDegIn (𝓞 E₁) = 1 := by
      rw [Ideal.inertiaDegIn_eq_inertiaDeg 𝔭.asIdeal Q (E₁ ≃ₐ[K] E₁), hf]
    exact (mem_splittingPrimeSet_iff_of_isGalois (K := K) (L := E₁)).mpr ⟨hram, hinert⟩
  rw [orderRayClassField_def]
  exact hle (IntermediateField.mem_adjoin_simple_self K (zetaN N))

end CyclotomicInclusion

/-! ### Complex Conjugation Invariance, Galois Closure over `ℚ`, and Semidirect Product -/

section ConjugationAndGalois

/-- Complex conjugation viewed as a `ℚ`-algebra automorphism of `ℂ`. -/
def complexConjRatAe : ℂ ≃ₐ[ℚ] ℂ :=
  Complex.conjAe.restrictScalars ℚ

@[simp]
theorem complexConjRatAe_apply (x : ℂ) : complexConjRatAe x = conj x := (rfl)

theorem complexConjRatAe_sqrtDiscr (D : ℤ) : complexConjRatAe (sqrtDiscr D) = -sqrtDiscr D := by
  apply Complex.ext
  · simp [sqrtDiscr_re]
  · simp [sqrtDiscr_im]

private theorem conj_mem_imagQuadField (D : ℤ) {x : ℂ} (hx : x ∈ imagQuadField D) :
    conj x ∈ imagQuadField D := by
  have hsub : complexConjRatAe (sqrtDiscr D) ∈ imagQuadField D := by
    rw [complexConjRatAe_sqrtDiscr]
    exact (imagQuadField D).neg_mem (sqrtDiscr_mem_imagQuadField D)
  have hle : imagQuadField D ≤ (imagQuadField D).comap complexConjRatAe.toAlgHom := by
    nth_rw 1 [imagQuadField_def]
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hsub
  exact hle hx

/-- Complex conjugation restricted to `K = ℚ(√D)`. -/
def imagQuadConjAut (D : ℤ) : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D) where
  toFun x := ⟨conj (x : ℂ), conj_mem_imagQuadField D x.2⟩
  invFun x := ⟨conj (x : ℂ), conj_mem_imagQuadField D x.2⟩
  left_inv x := Subtype.ext (Complex.conj_conj (x : ℂ))
  right_inv x := Subtype.ext (Complex.conj_conj (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  commutes' q := Subtype.ext (by simp)

@[simp]
theorem coe_imagQuadConjAut (D : ℤ) (x : ↥(imagQuadField D)) :
    (imagQuadConjAut D x : ℂ) = conj (x : ℂ) := (rfl)

theorem imagQuadConjAut_sq (D : ℤ) : imagQuadConjAut D * imagQuadConjAut D = 1 := by
  ext x; simp

theorem imagQuadConjAut_ne_one {D : ℤ} (hD : IsNegDiscr D) : imagQuadConjAut D ≠ 1 := by
  intro h
  have h1 := congrArg (fun τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D) ↦
    (τ (sqrtDiscrSub D) : ℂ)) h
  simp only [coe_imagQuadConjAut, coe_sqrtDiscrSub, ← complexConjRatAe_apply,
    complexConjRatAe_sqrtDiscr, AlgEquiv.one_apply] at h1
  have him := congrArg Complex.im h1
  simp only [Complex.neg_im, sqrtDiscr_im] at him
  have hpos : 0 < Real.sqrt (-D : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast neg_pos.mpr (isNegDiscr_iff.mp hD).1)
  linarith

theorem algHom_imagQuadField_eq_val_or_conj {D : ℤ} (hD : IsNegDiscr D)
    (φ : ↥(imagQuadField D) →ₐ[ℚ] ℂ) :
    φ = (imagQuadField D).val ∨ φ = complexConjRatAe.toAlgHom.comp (imagQuadField D).val := by
  have hDlt := (isNegDiscr_iff.mp hD).1
  have hsq : φ (sqrtDiscrSub D) ^ 2 = sqrtDiscr D ^ 2 := by
    rw [← map_pow, sq_sqrtDiscrSub hDlt, sq_sqrtDiscr hDlt, map_intCast]
  have hext : ∀ ψ : ↥(imagQuadField D) →ₐ[ℚ] ℂ, φ (sqrtDiscrSub D) = ψ (sqrtDiscrSub D) → φ = ψ :=
    fun ψ hψ ↦ AlgHom.ext fun z ↦ by
      let S : IntermediateField ℚ ↥(imagQuadField D) :=
        { carrier := {w | φ w = ψ w}
          mul_mem' := fun {a b} ha hb ↦ by
            change φ (a * b) = ψ (a * b); rw [map_mul, map_mul, ha, hb]
          one_mem' := by simp
          add_mem' := fun {a b} ha hb ↦ by
            change φ (a + b) = ψ (a + b); rw [map_add, map_add, ha, hb]
          zero_mem' := by simp
          inv_mem' := fun {a} ha ↦ by
            change φ a⁻¹ = ψ a⁻¹; rw [map_inv₀, map_inv₀, ha]
          algebraMap_mem' := fun q ↦ by simp }
      have hle : imagQuadField D ≤ S.map (imagQuadField D).val := by
        nth_rw 1 [imagQuadField_def]
        rw [IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact ⟨sqrtDiscrSub D, hψ, coe_sqrtDiscrSub D⟩
      obtain ⟨w, hw, hwz⟩ := hle z.2
      exact (Subtype.ext hwz) ▸ hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · left; exact hext _ (by simpa using h)
  · right
    refine hext _ ?_
    change φ (sqrtDiscrSub D) = complexConjRatAe ((imagQuadField D).val (sqrtDiscrSub D))
    rw [IntermediateField.coe_val, coe_sqrtDiscrSub, complexConjRatAe_sqrtDiscr]
    exact h

theorem algEquiv_imagQuadField_eq_one_or_conj {D : ℤ} (hD : IsNegDiscr D)
    (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) :
    τ = 1 ∨ τ = imagQuadConjAut D := by
  rcases algHom_imagQuadField_eq_val_or_conj hD ((imagQuadField D).val.comp τ.toAlgHom) with h | h
  · left; ext x; exact congrArg (fun f : ↥(imagQuadField D) →ₐ[ℚ] ℂ ↦ f x) h
  · right; ext x; exact congrArg (fun f : ↥(imagQuadField D) →ₐ[ℚ] ℂ ↦ f x) h

theorem algEquiv_imagQuadField_mem_quadOrder (D : ℤ) (hD : IsNegDiscr D)
    (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) {x : ↥(imagQuadField D)}
    (hx : x ∈ (quadOrder D hD).toSubalgebra) :
    τ x ∈ (quadOrder D hD).toSubalgebra := by
  set O := quadOrder D hD
  rw [NumberFieldOrder.eq_intAddMulOrder_index (finrank_imagQuadField hD) O] at hx ⊢
  exact (NumberFieldOrder.map_mem_intAddMulOrder_iff τ.toRingEquiv).mpr hx

private def autQuadOrderHom (D : ℤ) (hD : IsNegDiscr D)
    (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) :
    NumberFieldOrder.Hom (quadOrder D hD) (quadOrder D hD) where
  fieldHom := τ.toRingHom
  map_mem' _ hx := algEquiv_imagQuadField_mem_quadOrder D hD τ hx

private theorem autQuadOrderHom_one (D : ℤ) (hD : IsNegDiscr D) :
    autQuadOrderHom D hD 1 = NumberFieldOrder.Hom.id (quadOrder D hD) :=
  NumberFieldOrder.Hom.ext fun x ↦ (NumberFieldOrder.Hom.id_apply _ x).symm

private theorem autQuadOrderHom_mul (D : ℤ) (hD : IsNegDiscr D)
    (τ₁ τ₂ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) :
    autQuadOrderHom D hD (τ₁ * τ₂) =
      (autQuadOrderHom D hD τ₁).comp (autQuadOrderHom D hD τ₂) :=
  NumberFieldOrder.Hom.ext fun x ↦
    (NumberFieldOrder.Hom.comp_apply (autQuadOrderHom D hD τ₁) (autQuadOrderHom D hD τ₂) x).symm

private theorem map_orderRayModulus_finitePart (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) :
    (orderRayModulus (quadOrder D hD) N).finitePart.map
        (RingOfIntegers.mapRingEquiv τ.toRingEquiv) =
      (orderRayModulus (quadOrder D hD) N).finitePart := by
  rw [orderRayModulus_finitePart,
    NumberFieldOrder.conductor_eq_span_index (quadOrder D hD) (finrank_imagQuadField hD),
    Ideal.map_mul, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton,
    map_natCast, map_natCast]

/-- Induced automorphism of integral ideals prime to `ℓ N 𝓞_K` under `τ ∈ Gal(K / ℚ)`. -/
def autIntegralIdeal (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) :
    integralIdealsPrimeTo (orderRayModulus (quadOrder D hD) N) →*
      integralIdealsPrimeTo (orderRayModulus (quadOrder D hD) N) where
  toFun J :=
    let e := RingOfIntegers.mapRingEquiv τ.toRingEquiv
    ⟨(J : Ideal (𝓞 ↥(imagQuadField D))).map e, by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top,
        orderRayModulus_finitePart]
      have hJ := Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp J.2)
      refine ⟨fun h0 ↦ hJ.1 ((Ideal.map_eq_bot_iff_of_injective e.injective).mp h0), ?_⟩
      rw [← orderRayModulus_finitePart (quadOrder D hD) N,
        ← map_orderRayModulus_finitePart D hD N τ, ← Ideal.map_sup, hJ.2, Ideal.map_top]⟩
  map_one' := Subtype.ext (by simp [Ideal.one_eq_top, Ideal.map_top])
  map_mul' _ _ := Subtype.ext (by simp [Ideal.map_mul])

theorem coe_autIntegralIdeal (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D))
    (J : integralIdealsPrimeTo (orderRayModulus (quadOrder D hD) N)) :
    (autIntegralIdeal D hD N τ J : Ideal (𝓞 ↥(imagQuadField D))) =
      (J : Ideal (𝓞 ↥(imagQuadField D))).map (RingOfIntegers.mapRingEquiv τ.toRingEquiv) := (rfl)

private theorem mapInvertible_autQuadOrderHom_contractToOrderPrimeTo (D : ℤ) (hD : IsNegDiscr D)
    (N : ℕ) [NeZero N] (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D))
    (J : integralIdealsPrimeTo (orderRayModulus (quadOrder D hD) N)) :
    (autQuadOrderHom D hD τ).mapInvertible (contractToOrderPrimeTo (quadOrder D hD) N J) =
      contractToOrderPrimeTo (quadOrder D hD) N (autIntegralIdeal D hD N τ J) := by
  let O := quadOrder D hD
  let f := autQuadOrderHom D hD τ
  let e := RingOfIntegers.mapRingEquiv τ.toRingEquiv
  apply Units.ext
  rw [NumberFieldOrder.Hom.coe_mapInvertible, ← FractionalIdeal.coeToSubmodule_inj,
    NumberFieldOrder.Hom.coe_mapFractionalIdeal]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hzJ, hzO, rfl⟩ := (mem_coe_contractToOrderPrimeTo O N J y).mp hy
    exact (mem_coe_contractToOrderPrimeTo O N (autIntegralIdeal D hD N τ J) _).mpr
      ⟨e z, Ideal.mem_map_of_mem e hzJ,
        O.mem_toRingOfIntegers.mpr (f.map_mem (O.mem_toRingOfIntegers.mp hzO)), rfl⟩
  · intro y hy
    obtain ⟨z', hzJ', hzO', rfl⟩ :=
      (mem_coe_contractToOrderPrimeTo O N (autIntegralIdeal D hD N τ J) y).mp hy
    rw [coe_autIntegralIdeal, ← Ideal.comap_symm e] at hzJ'
    have hzO : e.symm z' ∈ O.toRingOfIntegers :=
      O.mem_toRingOfIntegers.mpr
        (algEquiv_imagQuadField_mem_quadOrder D hD τ⁻¹ (O.mem_toRingOfIntegers.mp hzO'))
    have hmem : (e.symm z' : ↥(imagQuadField D)) ∈ ((contractToOrderPrimeTo O N J :
        O.invertibleProperFractionalIdeals) :
        FractionalIdeal (nonZeroDivisors O.toSubalgebra) _) :=
      (mem_coe_contractToOrderPrimeTo O N J _).mpr ⟨e.symm z', hzJ', hzO, rfl⟩
    have heq : f (e.symm z' : ↥(imagQuadField D)) = (z' : ↥(imagQuadField D)) :=
      τ.apply_symm_apply _
    rw [← heq]
    exact Submodule.subset_span ⟨(e.symm z' : ↥(imagQuadField D)), hmem, rfl⟩

private theorem mapInvertible_autQuadOrderHom_mem_orderIdealsPrimeTo (D : ℤ) (hD : IsNegDiscr D)
    (N : ℕ) (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D))
    {I : (quadOrder D hD).invertibleProperFractionalIdeals}
    (hI : I ∈ orderIdealsPrimeTo (quadOrder D hD) N) :
    (autQuadOrderHom D hD τ).mapInvertible I ∈ orderIdealsPrimeTo (quadOrder D hD) N := by
  let O := quadOrder D hD
  let f := autQuadOrderHom D hD τ
  let H : Subgroup O.invertibleProperFractionalIdeals :=
    (orderIdealsPrimeTo O N).comap f.mapInvertible
  have hle : orderIdealsPrimeTo O N ≤ H := by
    rw [orderIdealsPrimeTo_def, Subgroup.closure_le]
    rintro J ⟨A, hA, hcop, hJ⟩
    refine mem_orderIdealsPrimeTo_of_integral (A := A.map f.toOrderHom)
      (fun h0 ↦ hA ((Ideal.map_eq_bot_iff_of_injective f.toOrderHom_injective).mp h0)) ?_ ?_
    · have hN : Ideal.span {(N : O.toSubalgebra)} =
          (Ideal.span {(N : O.toSubalgebra)}).map f.toOrderHom := by
        rw [Ideal.map_span, Set.image_singleton, map_natCast]
      rw [hN, ← Ideal.map_sup, hcop, Ideal.map_top]
    · rw [NumberFieldOrder.Hom.coe_mapInvertible, ← FractionalIdeal.coeToSubmodule_inj,
        NumberFieldOrder.Hom.coe_mapFractionalIdeal, hJ]
      refine le_antisymm (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
        exact (FractionalIdeal.mem_coeIdeal _).mpr
          ⟨f.toOrderHom a, Ideal.mem_map_of_mem _ ha, by simp [f.toOrderHom_apply]⟩
      · intro y hy
        obtain ⟨y', hy', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
        let S : Ideal O.toSubalgebra :=
          (Submodule.span O.toSubalgebra (f '' ((A : FractionalIdeal
            (nonZeroDivisors O.toSubalgebra) ↥(imagQuadField D)) :
            Set ↥(imagQuadField D)))).comap
              (Algebra.linearMap O.toSubalgebra ↥(imagQuadField D))
        change y' ∈ S
        refine (Ideal.map_le_iff_le_comap (f := f.toOrderHom)).mpr (fun a ha ↦ ?_) hy'
        exact Submodule.subset_span
          ⟨(a : ↥(imagQuadField D)),
            (FractionalIdeal.mem_coeIdeal _).mpr ⟨a, ha, rfl⟩,
            by simp [f.toOrderHom_apply]⟩
  exact hle hI

private theorem mapInvertible_autQuadOrderHom_mem_orderPrincipalOneSubgroup (D : ℤ)
    (hD : IsNegDiscr D) (N : ℕ) (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D))
    {I : (quadOrder D hD).invertibleProperFractionalIdeals}
    (hI : I ∈ orderPrincipalOneSubgroup (quadOrder D hD) N) :
    (autQuadOrderHom D hD τ).mapInvertible I ∈ orderPrincipalOneSubgroup (quadOrder D hD) N := by
  let O := quadOrder D hD
  let f := autQuadOrderHom D hD τ
  obtain ⟨α, β, hα0, hβ0, hα1, hβ1, hmul⟩ :=
    (mem_orderPrincipalOneSubgroup_iff_exists_div (O := O) (N := N)).mp hI
  refine (mem_orderPrincipalOneSubgroup_iff_exists_div (O := O) (N := N)).mpr
    ⟨f.toOrderHom α, f.toOrderHom β,
      fun h ↦ hα0 (f.toOrderHom_injective (by simpa using h)),
      fun h ↦ hβ0 (f.toOrderHom_injective (by simpa using h)),
      by simpa [Ideal.map_span] using Ideal.mem_map_of_mem f.toOrderHom hα1,
      by simpa [Ideal.map_span] using Ideal.mem_map_of_mem f.toOrderHom hβ1, ?_⟩
  have hmap := congrArg f.mapFractionalIdeal hmul
  rw [map_mul, NumberFieldOrder.Hom.mapFractionalIdeal_spanSingleton,
    NumberFieldOrder.Hom.mapFractionalIdeal_spanSingleton,
    ← NumberFieldOrder.Hom.coe_mapInvertible,
    ← f.toOrderHom_apply α, ← f.toOrderHom_apply β] at hmap
  exact hmap

private def autOrderRayClassHom (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) :
    OrderRayClassGroup (quadOrder D hD) N →* OrderRayClassGroup (quadOrder D hD) N :=
  let O := quadOrder D hD
  let f := autQuadOrderHom D hD τ
  let φ : ↥(orderIdealsPrimeTo O N) →* OrderRayClassGroup O N :=
    (orderRayClassMk O N).comp
      ((f.mapInvertible.comp (orderIdealsPrimeTo O N).subtype).codRestrict
        (orderIdealsPrimeTo O N) fun I ↦
        mapInvertible_autQuadOrderHom_mem_orderIdealsPrimeTo D hD N τ I.2)
  orderRayClassLift O N φ fun I hI ↦ by
    rw [MonoidHom.comp_apply, orderRayClassMk_eq_one_iff]
    exact mapInvertible_autQuadOrderHom_mem_orderPrincipalOneSubgroup D hD N τ hI

private theorem autOrderRayClassHom_mk (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D))
    (I : ↥(orderIdealsPrimeTo (quadOrder D hD) N)) :
    autOrderRayClassHom D hD N τ (orderRayClassMk (quadOrder D hD) N I) =
      orderRayClassMk (quadOrder D hD) N
        ⟨(autQuadOrderHom D hD τ).mapInvertible I,
          mapInvertible_autQuadOrderHom_mem_orderIdealsPrimeTo D hD N τ I.2⟩ :=
  orderRayClassLift_mk (quadOrder D hD) N _ _ I

private theorem autOrderRayClassHom_one (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) :
    autOrderRayClassHom D hD N 1 = MonoidHom.id (OrderRayClassGroup (quadOrder D hD) N) := by
  apply orderRayClassGroup_hom_ext
  ext I
  rw [MonoidHom.comp_apply, autOrderRayClassHom_mk, MonoidHom.comp_apply, MonoidHom.id_apply]
  congr 1; apply Subtype.ext
  change (autQuadOrderHom D hD 1).mapInvertible I = I
  rw [autQuadOrderHom_one, NumberFieldOrder.Hom.mapInvertible_id, MonoidHom.id_apply]

private theorem autOrderRayClassHom_mul (D : ℤ) (hD : IsNegDiscr D) (N : ℕ)
    (τ₁ τ₂ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) :
    autOrderRayClassHom D hD N (τ₁ * τ₂) =
      (autOrderRayClassHom D hD N τ₁).comp (autOrderRayClassHom D hD N τ₂) := by
  apply orderRayClassGroup_hom_ext
  ext I
  rw [MonoidHom.comp_apply, autOrderRayClassHom_mk, MonoidHom.comp_apply, MonoidHom.comp_apply,
    autOrderRayClassHom_mk, autOrderRayClassHom_mk]
  congr 1; apply Subtype.ext
  change (autQuadOrderHom D hD (τ₁ * τ₂)).mapInvertible I =
    (autQuadOrderHom D hD τ₁).mapInvertible ((autQuadOrderHom D hD τ₂).mapInvertible I)
  rw [autQuadOrderHom_mul, NumberFieldOrder.Hom.mapInvertible_comp, MonoidHom.comp_apply]

/-- Action of `Gal(K / ℚ)` on `OrderRayClassGroup (quadOrder D hD) N`. -/
def orderRayConjAction (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) :
    (↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) →*
      MulAut (OrderRayClassGroup (quadOrder D hD) N) where
  toFun τ :=
    { toFun := autOrderRayClassHom D hD N τ
      invFun := autOrderRayClassHom D hD N τ⁻¹
      left_inv x := by
        change ((autOrderRayClassHom D hD N τ⁻¹).comp (autOrderRayClassHom D hD N τ)) x =
          MonoidHom.id _ x
        rw [← autOrderRayClassHom_mul, inv_mul_cancel, autOrderRayClassHom_one]
      right_inv x := by
        change ((autOrderRayClassHom D hD N τ).comp (autOrderRayClassHom D hD N τ⁻¹)) x =
          MonoidHom.id _ x
        rw [← autOrderRayClassHom_mul, mul_inv_cancel, autOrderRayClassHom_one]
      map_mul' _ _ := map_mul _ _ _ }
  map_one' := MulEquiv.ext fun x ↦ by
    change autOrderRayClassHom D hD N 1 x = MonoidHom.id _ x
    rw [autOrderRayClassHom_one]
  map_mul' τ₁ τ₂ := MulEquiv.ext fun x ↦ by
    change autOrderRayClassHom D hD N (τ₁ * τ₂) x =
      ((autOrderRayClassHom D hD N τ₁).comp (autOrderRayClassHom D hD N τ₂)) x
    rw [autOrderRayClassHom_mul]

/-- Conjugation automorphism on `OrderRayClassGroup (quadOrder D hD) N`. -/
def conjOrderRayClassGroup (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) :
    OrderRayClassGroup (quadOrder D hD) N ≃* OrderRayClassGroup (quadOrder D hD) N :=
  orderRayConjAction D hD N (imagQuadConjAut D)

theorem orderRayConjAction_idealClass (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D))
    (J : integralIdealsPrimeTo (orderRayModulus (quadOrder D hD) N)) :
    orderRayConjAction D hD N τ
        (orderRayClassMk (quadOrder D hD) N (contractToOrderPrimeTo (quadOrder D hD) N J)) =
      orderRayClassMk (quadOrder D hD) N
        (contractToOrderPrimeTo (quadOrder D hD) N (autIntegralIdeal D hD N τ J)) := by
  change autOrderRayClassHom D hD N τ _ = _
  rw [autOrderRayClassHom_mk]
  congr 1; apply Subtype.ext
  exact mapInvertible_autQuadOrderHom_contractToOrderPrimeTo D hD N τ J

theorem conjOrderRayClassGroup_idealClass (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (J : integralIdealsPrimeTo (orderRayModulus (quadOrder D hD) N)) :
    conjOrderRayClassGroup D hD N
        (orderRayClassMk (quadOrder D hD) N (contractToOrderPrimeTo (quadOrder D hD) N J)) =
      orderRayClassMk (quadOrder D hD) N
        (contractToOrderPrimeTo (quadOrder D hD) N
          (autIntegralIdeal D hD N (imagQuadConjAut D) J)) :=
  orderRayConjAction_idealClass D hD N (imagQuadConjAut D) J

private def conjOrderRayFieldOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    IntermediateField ↥(imagQuadField D) ℂ where
  carrier := complexConjRatAe '' (orderRayClassFieldOver D hD N : Set ℂ)
  mul_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, mul_mem ha hb, map_mul _ _ _⟩
  one_mem' := ⟨1, one_mem _, map_one _⟩
  add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  zero_mem' := ⟨0, zero_mem _, map_zero _⟩
  inv_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨a⁻¹, inv_mem ha, map_inv₀ _ _⟩
  algebraMap_mem' k := ⟨((imagQuadConjAut D k : ↥(imagQuadField D)) : ℂ),
    (orderRayClassFieldOver D hD N).algebraMap_mem (imagQuadConjAut D k), by simp⟩

private def conjEquivOverRat (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    ↥(orderRayClassFieldOver D hD N) ≃ₐ[ℚ] ↥(conjOrderRayFieldOver D hD N) where
  toFun x := ⟨complexConjRatAe (x : ℂ), ⟨(x : ℂ), x.2, rfl⟩⟩
  invFun y := ⟨complexConjRatAe (y : ℂ), by
    obtain ⟨x, hx, hy⟩ := y.2
    simpa [← hy] using hx⟩
  left_inv x := Subtype.ext (Complex.conj_conj (x : ℂ))
  right_inv y := Subtype.ext (Complex.conj_conj (y : ℂ))
  map_mul' x y := Subtype.ext (map_mul complexConjRatAe (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add complexConjRatAe (x : ℂ) (y : ℂ))
  commutes' q := Subtype.ext (complexConjRatAe.commutes q)

private theorem normal_of_forall_algHom_fieldRange_le {F L : Type*} [Field F] [Field L]
    [Algebra F L] [IsAlgClosed L] (E : IntermediateField F L) [Algebra.IsAlgebraic F E]
    (h : ∀ φ : E →ₐ[F] L, φ.fieldRange ≤ E) : Normal F E := by
  have hnc : IntermediateField.normalClosure F E L = E :=
    le_antisymm (normalClosure_le_iff.mpr h) (le_normalClosure E)
  have _ : Normal F ↥(IntermediateField.normalClosure F E L) :=
    (Algebra.IsAlgebraic.isNormalClosure_normalClosure
      (F := F) (K := E) (L := L) fun _ ↦ IsAlgClosed.splits _).normal
  exact Normal.of_algEquiv (IntermediateField.equivOfEq hnc)

private theorem algHom_apply_mem_of_normal {F L : Type*} [Field F] [Field L]
    [Algebra F L] [IsAlgClosed L] {E : IntermediateField F L} [Normal F E]
    (φ : E →ₐ[F] L) (x : E) : φ x ∈ E := by
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hmin : minpoly F (x : L) = minpoly F x := minpoly.algHom_eq E.val E.val.injective x
  have hsplitE : ((minpoly F (x : L)).map (algebraMap F E)).Splits := by
    rw [hmin]
    exact Normal.splits inferInstance x
  have hmem := (IntermediateField.splits_iff_mem (IsAlgClosed.splits _)).mp hsplitE
  refine hmem (φ x) ?_
  rw [hmin, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hint),
    Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

private theorem normal_conjOrderRayFieldOver (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Normal ↥(imagQuadField D) ↥(conjOrderRayFieldOver D hD N) := by
  let K := ↥(imagQuadField D)
  let E₁ := conjOrderRayFieldOver D hD N
  let E₂ := orderRayClassFieldOver D hD N
  let e_Q := conjEquivOverRat D hD N
  have hfin₁ : FiniteDimensional K E₁ :=
    have : FiniteDimensional ℚ E₁ := Module.Finite.equiv e_Q.toLinearEquiv
    FiniteDimensional.right ℚ K E₁
  refine normal_of_forall_algHom_fieldRange_le E₁ fun φ y hy ↦ ?_
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨w, hw, hwz⟩ := z.2
  let ψ : ↥E₂ →ₐ[K] ℂ :=
    { toRingHom := complexConjRatAe.toRingHom.comp (φ.toRingHom.comp e_Q.toRingHom)
      commutes' := fun k ↦ by
        have hcomm : e_Q (algebraMap K ↥E₂ k) = algebraMap K ↥E₁ (imagQuadConjAut D k) :=
          Subtype.ext rfl
        change complexConjRatAe (φ (e_Q (algebraMap K ↥E₂ k))) = algebraMap K ℂ k
        rw [hcomm, φ.commutes, complexConjRatAe_apply]
        change conj (imagQuadConjAut D k : ℂ) = (k : ℂ)
        rw [coe_imagQuadConjAut, Complex.conj_conj] }
  have hmem : ψ ⟨w, hw⟩ ∈ E₂ := algHom_apply_mem_of_normal ψ ⟨w, hw⟩
  have hφz : φ z = complexConjRatAe (ψ ⟨w, hw⟩) := by
    have heq : e_Q ⟨w, hw⟩ = z := Subtype.ext hwz
    change φ z = complexConjRatAe (complexConjRatAe (φ (e_Q ⟨w, hw⟩)))
    rw [heq]
    simp only [complexConjRatAe_apply, Complex.conj_conj]
  change φ z ∈ E₁
  rw [hφz]
  exact ⟨ψ ⟨w, hw⟩, hmem, rfl⟩

private theorem mem_ideal_map_ringEquiv_iff {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) (b : B) :
    b ∈ I.map (e : A →+* B) ↔ e.symm b ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective (e : A →+* B) e.surjective]
  exact ⟨fun ⟨a, ha, hab⟩ ↦ by simpa [← hab] using ha,
    fun h ↦ ⟨e.symm b, h, e.apply_symm_apply b⟩⟩

private theorem mapRingEquiv_conj_symm (D : ℤ) :
    (RingOfIntegers.mapRingEquiv (imagQuadConjAut D).toRingEquiv).symm =
      RingOfIntegers.mapRingEquiv (imagQuadConjAut D).toRingEquiv := by
  have hc_inv : (imagQuadConjAut D).symm = imagQuadConjAut D :=
    AlgEquiv.ext fun _ ↦ Subtype.ext rfl
  rw [RingOfIntegers.mapRingEquiv_symm]
  exact congrArg (fun τ : ↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D) ↦
    RingOfIntegers.mapRingEquiv τ.toRingEquiv) hc_inv

private theorem ncard_primesOver_eq_of_conjEquiv {D : ℤ} {E₁ E₂ : Type}
    [Field E₁] [NumberField E₁] [Field E₂] [NumberField E₂]
    [Algebra ↥(imagQuadField D) E₁] [Algebra ↥(imagQuadField D) E₂]
    (e : E₂ ≃ₐ[ℚ] E₁)
    (he : ∀ k : ↥(imagQuadField D),
      e (algebraMap ↥(imagQuadField D) E₂ k) =
        algebraMap ↥(imagQuadField D) E₁ (imagQuadConjAut D k))
    (P₁ P₂ : Ideal (𝓞 ↥(imagQuadField D)))
    (hP : P₂ = P₁.map (RingOfIntegers.mapRingEquiv (imagQuadConjAut D).toRingEquiv)) :
    (P₁.primesOver (𝓞 E₁)).ncard = (P₂.primesOver (𝓞 E₂)).ncard := by
  let K := ↥(imagQuadField D)
  let e_O : 𝓞 E₂ ≃+* 𝓞 E₁ := RingOfIntegers.mapRingEquiv e.toRingEquiv
  let c_O : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (imagQuadConjAut D).toRingEquiv
  have hc_sq : c_O.symm = c_O := mapRingEquiv_conj_symm D
  have hc_invol : ∀ a : 𝓞 K, c_O (c_O a) = a := fun a ↦ by
    have h : c_O (c_O a) = (c_O.symm.trans c_O) a := by rw [hc_sq]; rfl
    exact h.trans (c_O.apply_symm_apply a)
  have hcomm : ∀ (a : 𝓞 K) (Q : Ideal (𝓞 E₂)),
      a ∈ (Q.map (e_O : 𝓞 E₂ →+* 𝓞 E₁)).under (𝓞 K) ↔ c_O a ∈ Q.under (𝓞 K) := fun a Q ↦ by
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
      mem_ideal_map_ringEquiv_iff]
    have hmap : e_O.symm (algebraMap (𝓞 K) (𝓞 E₁) a) = algebraMap (𝓞 K) (𝓞 E₂) (c_O a) := by
      apply RingOfIntegers.ext
      apply e.injective
      change e (e.symm (algebraMap K E₁ (a : K))) =
        e (algebraMap K E₂ (imagQuadConjAut D (a : K)))
      rw [e.apply_symm_apply, he]
      exact congrArg (algebraMap K E₁) (Subtype.ext (Complex.conj_conj (a : ℂ))).symm
    rw [hmap]
  have himg : P₁.primesOver (𝓞 E₁) =
      Ideal.map (e_O : 𝓞 E₂ →+* 𝓞 E₁) '' (P₂.primesOver (𝓞 E₂)) := by
    ext Q
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, hQo⟩
      refine ⟨Q.comap (e_O : 𝓞 E₂ →+* 𝓞 E₁), ⟨Ideal.IsPrime.comap _, ⟨by
        ext a
        have ha : Q = (Q.comap (e_O : 𝓞 E₂ →+* 𝓞 E₁)).map (e_O : 𝓞 E₂ →+* 𝓞 E₁) :=
          (Ideal.map_comap_of_surjective _ e_O.surjective Q).symm
        rw [hP]
        change a ∈ P₁.map (c_O : 𝓞 K →+* 𝓞 K) ↔ _
        rw [mem_ideal_map_ringEquiv_iff c_O, hc_sq, hQo.over]
        have hc := hcomm (c_O a) (Q.comap (e_O : 𝓞 E₂ →+* 𝓞 E₁))
        rw [← ha, hc_invol a] at hc
        exact hc⟩⟩,
        Ideal.map_comap_of_surjective _ e_O.surjective Q⟩
    · rintro ⟨R, ⟨_, hRo⟩, rfl⟩
      refine ⟨Ideal.map_isPrime_of_equiv e_O, ⟨?_⟩⟩
      ext a
      rw [hcomm a R, ← hRo.over, hP]
      change a ∈ P₁ ↔ c_O a ∈ P₁.map (c_O : 𝓞 K →+* 𝓞 K)
      rw [mem_ideal_map_ringEquiv_iff c_O, hc_sq, hc_invol a]
  have hinj : Function.Injective (Ideal.map (e_O : 𝓞 E₂ →+* 𝓞 E₁)) := fun A B hAB ↦ by
    have h := congrArg (Ideal.comap (e_O : 𝓞 E₂ →+* 𝓞 E₁)) hAB
    simpa [Ideal.comap_map_of_bijective (f := (e_O : 𝓞 E₂ →+* 𝓞 E₁)) e_O.bijective] using h
  rw [himg, Set.ncard_image_of_injective _ hinj]

theorem conj_mem_orderRayClassField {D : ℤ} (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    {x : ℂ} (hx : x ∈ orderRayClassField D hD N) :
    conj x ∈ orderRayClassField D hD N := by
  let K := ↥(imagQuadField D)
  let O := quadOrder D hD
  let E₁ := conjOrderRayFieldOver D hD N
  let E₂ := orderRayClassFieldOver D hD N
  let e_Q := conjEquivOverRat D hD N
  have hfin₁ : FiniteDimensional K E₁ :=
    have : FiniteDimensional ℚ E₁ := Module.Finite.equiv e_Q.toLinearEquiv
    FiniteDimensional.right ℚ K E₁
  have hnf₁ : NumberField E₁ := have := FiniteDimensional.trans ℚ K E₁; ⟨⟩
  have : Normal K E₁ := normal_conjOrderRayFieldOver D hD N
  have hdeg_eq : Module.finrank K E₁ = Module.finrank K E₂ := Nat.mul_left_cancel
    (Module.finrank_pos (R := ℚ) (M := K))
    ((Module.finrank_mul_finrank ℚ K E₁).trans
      (e_Q.symm.toLinearEquiv.finrank_eq.trans (Module.finrank_mul_finrank ℚ K E₂).symm))
  have hle : E₁ ≤ E₂ := le_of_splittingPrimeSet_sdiff_finite E₁ E₂ <| by
    refine (orderRayModulus O N).support.finite_toSet.subset ?_
    rintro 𝔭 ⟨h𝔭₂, h𝔭₁⟩
    by_contra hnot
    apply h𝔭₁
    let J : integralIdealsPrimeTo (orderRayModulus O N) :=
      ⟨𝔭.asIdeal, Modulus.mem_integralIdealsPrimeTo.mpr
        (isCoprimeTo_of_not_mem_support (orderRayModulus O N) hnot)⟩
    have hJmax : (J : Ideal (𝓞 K)).IsMaximal := 𝔭.isMaximal
    let J' := autIntegralIdeal D hD N (imagQuadConjAut D) J
    have hJ'max : (J' : Ideal (𝓞 K)).IsMaximal := by
      rw [coe_autIntegralIdeal]; exact Ideal.map_isMaximal_of_equiv _
    have hmem' : (contractToOrderPrimeTo O N J' : O.invertibleProperFractionalIdeals) ∈
        orderPrincipalOneSubgroup O N := by
      rw [← mapInvertible_autQuadOrderHom_contractToOrderPrimeTo D hD N (imagQuadConjAut D) J]
      exact mapInvertible_autQuadOrderHom_mem_orderPrincipalOneSubgroup D hD N (imagQuadConjAut D)
        ((ncard_primesOver_orderRayClassFieldOver_eq_finrank_iff D hD N J).mp
          ((mem_splittingPrimeSet_iff).mp h𝔭₂))
    have hcard' := (ncard_primesOver_orderRayClassFieldOver_eq_finrank_iff D hD N J').mpr hmem'
    have hnc : (𝔭.asIdeal.primesOver (𝓞 E₁)).ncard =
        ((J' : Ideal (𝓞 K)).primesOver (𝓞 E₂)).ncard :=
      ncard_primesOver_eq_of_conjEquiv e_Q (fun _ ↦ Subtype.ext rfl) 𝔭.asIdeal J' rfl
    rw [mem_splittingPrimeSet_iff, hnc, hcard', hdeg_eq]
  rw [orderRayClassField_def] at hx ⊢
  exact hle ⟨x, hx, rfl⟩

/-- Canonical `ℚ`-algebra isomorphism identifying `orderRayClassFieldOver` and
`orderRayClassField`. -/
def orderRayOverEquivRat (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    ↥(orderRayClassFieldOver D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N) :=
  IntermediateField.equivOfEq (S := (orderRayClassFieldOver D hD N).restrictScalars ℚ)
    (T := orderRayClassField D hD N) (orderRayClassField_def D hD N).symm

@[simp]
theorem coe_orderRayOverEquivRat (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : ↥(orderRayClassFieldOver D hD N)) :
    (orderRayOverEquivRat D hD N x : ℂ) = (x : ℂ) := by
  dsimp [orderRayOverEquivRat]
  rfl

@[simp]
theorem coe_orderRayOverEquivRat_symm (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : ↥(orderRayClassField D hD N)) :
    ((orderRayOverEquivRat D hD N).symm x : ℂ) = (x : ℂ) := by
  dsimp [orderRayOverEquivRat]
  rfl

theorem isGalois_orderRayClassField_over_rat (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    IsGalois ℚ ↥(orderRayClassField D hD N) := by
  let K := ↥(imagQuadField D)
  let E_K := orderRayClassFieldOver D hD N
  let E_Q := orderRayClassField D hD N
  let iK : K →ₐ[ℚ] ↥E_Q :=
    IntermediateField.inclusion (imagQuadField_le_orderRayClassField D hD N)
  let e := orderRayOverEquivRat D hD N
  have hnorm : Normal ℚ E_Q := by
    refine normal_of_forall_algHom_fieldRange_le E_Q fun φ y hy ↦ ?_
    obtain ⟨z, rfl⟩ := hy
    change φ z ∈ E_Q
    rcases algHom_imagQuadField_eq_val_or_conj hD (φ.comp iK) with h | h
    · let φK : ↥E_K →ₐ[K] ℂ :=
        { toRingHom := (φ.comp e.toAlgHom).toRingHom
          commutes' := fun k ↦ by
            have hk := congrArg (fun f : K →ₐ[ℚ] ℂ ↦ f k) h
            have hek : e (algebraMap K ↥E_K k) = iK k :=
              Subtype.ext (coe_orderRayOverEquivRat D hD N _)
            change φ (e (algebraMap K ↥E_K k)) = algebraMap K ℂ k
            rw [hek]
            exact hk }
      have hmem : φK (e.symm z) ∈ E_K := algHom_apply_mem_of_normal φK (e.symm z)
      have heq : φ z = φK (e.symm z) := by simp [φK, e]
      rw [heq]
      generalize φK (e.symm z) = v at hmem ⊢
      change v ∈ orderRayClassField D hD N
      rw [orderRayClassField_def]
      exact hmem
    · let ψK : ↥E_K →ₐ[K] ℂ :=
        { toRingHom := (complexConjRatAe.toAlgHom.comp (φ.comp e.toAlgHom)).toRingHom
          commutes' := fun k ↦ by
            have hk := congrArg (fun f : K →ₐ[ℚ] ℂ ↦ f k) h
            have h' := congrArg complexConjRatAe hk
            change complexConjRatAe (φ (iK k)) =
              complexConjRatAe (complexConjRatAe ((imagQuadField D).val k)) at h'
            rw [complexConjRatAe_apply, complexConjRatAe_apply, complexConjRatAe_apply,
              Complex.conj_conj, IntermediateField.coe_val] at h'
            have hek : e (algebraMap K ↥E_K k) = iK k :=
              Subtype.ext (coe_orderRayOverEquivRat D hD N _)
            change complexConjRatAe (φ (e (algebraMap K ↥E_K k))) = (k : ℂ)
            rw [hek, complexConjRatAe_apply]
            exact h' }
      have hmem : ψK (e.symm z) ∈ E_K := algHom_apply_mem_of_normal ψK (e.symm z)
      have heq : φ z = conj (ψK (e.symm z)) := by
        change φ z = conj (conj (φ (e (e.symm z))))
        rw [e.apply_symm_apply, Complex.conj_conj]
      rw [heq]
      have hmem' : ψK (e.symm z) ∈ orderRayClassField D hD N := by
        generalize ψK (e.symm z) = v at hmem ⊢
        rw [orderRayClassField_def]
        exact hmem
      exact conj_mem_orderRayClassField hD N hmem'
  exact ⟨⟩

/-- Complex conjugation viewed as an element of `Gal(K_{O, N} / ℚ)`. -/
def conjOrderRayAut (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    ↥(orderRayClassField D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N) where
  toFun x := ⟨conj (x : ℂ), conj_mem_orderRayClassField hD N x.2⟩
  invFun x := ⟨conj (x : ℂ), conj_mem_orderRayClassField hD N x.2⟩
  left_inv x := Subtype.ext (Complex.conj_conj (x : ℂ))
  right_inv x := Subtype.ext (Complex.conj_conj (x : ℂ))
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  commutes' q := Subtype.ext (by simp)

@[simp]
theorem coe_conjOrderRayAut (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : ↥(orderRayClassField D hD N)) :
    (conjOrderRayAut D hD N x : ℂ) = conj (x : ℂ) := (rfl)

theorem conjOrderRayAut_sq (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    conjOrderRayAut D hD N * conjOrderRayAut D hD N = 1 := by
  ext x; simp

/-- Canonical restriction `Gal(K_{O, N} / ℚ) →* Gal(K / ℚ)`. -/
def galOrderRayResQuad (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    (↥(orderRayClassField D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N)) →*
      (↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) :=
  have _ : Normal ℚ ↥(imagQuadField D) := (isGalois_imagQuadField hD).to_normal
  (IntermediateField.inclusion (imagQuadField_le_orderRayClassField D hD N)).restrictNormalHom

theorem galOrderRayResQuad_commutes (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (σ : ↥(orderRayClassField D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N))
    (k : ↥(imagQuadField D)) :
    IntermediateField.inclusion (imagQuadField_le_orderRayClassField D hD N)
        (galOrderRayResQuad D hD N σ k) =
      σ (IntermediateField.inclusion (imagQuadField_le_orderRayClassField D hD N) k) := by
  have _ : Normal ℚ ↥(imagQuadField D) := (isGalois_imagQuadField hD).to_normal
  exact AlgHom.restrictNormalHom_commutes
    (IntermediateField.inclusion (imagQuadField_le_orderRayClassField D hD N)) σ k

theorem galOrderRayResQuad_surjective (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Function.Surjective (galOrderRayResQuad D hD N) := by
  have _ : Normal ℚ ↥(imagQuadField D) := (isGalois_imagQuadField hD).to_normal
  have _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  exact AlgHom.restrictNormalHom_surjective _

theorem restrictNormalHom_conjOrderRayAut (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    galOrderRayResQuad D hD N (conjOrderRayAut D hD N) = imagQuadConjAut D := by
  ext k
  exact congrArg (fun u : ↥(orderRayClassField D hD N) ↦ (u : ℂ))
    (galOrderRayResQuad_commutes D hD N (conjOrderRayAut D hD N) k)

theorem conjOrderRayAut_ne_one (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    conjOrderRayAut D hD N ≠ 1 := fun h ↦ imagQuadConjAut_ne_one hD <| by
  rw [← restrictNormalHom_conjOrderRayAut D hD N, h, map_one]

/-- Canonical tower restriction `Gal(K_{O, M} / ℚ) →* Gal(K_{O, N} / ℚ)` for `N ∣ M`. -/
def galOrderRayLevelRestrict (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ} [NeZero N] [NeZero M]
    (hdvd : N ∣ M) :
    (↥(orderRayClassField D hD M) ≃ₐ[ℚ] ↥(orderRayClassField D hD M)) →*
      (↥(orderRayClassField D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N)) :=
  have _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  (IntermediateField.inclusion (orderRayClassField_mono_level D hD hdvd)).restrictNormalHom

theorem galOrderRayLevelRestrict_commutes (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ} [NeZero N]
    [NeZero M] (hdvd : N ∣ M)
    (σ : ↥(orderRayClassField D hD M) ≃ₐ[ℚ] ↥(orderRayClassField D hD M))
    (x : ↥(orderRayClassField D hD N)) :
    IntermediateField.inclusion (orderRayClassField_mono_level D hD hdvd)
        (galOrderRayLevelRestrict D hD hdvd σ x) =
      σ (IntermediateField.inclusion (orderRayClassField_mono_level D hD hdvd) x) := by
  have _ : Normal ℚ ↥(orderRayClassField D hD N) :=
    (isGalois_orderRayClassField_over_rat D hD N).to_normal
  exact AlgHom.restrictNormalHom_commutes
    (IntermediateField.inclusion (orderRayClassField_mono_level D hD hdvd)) σ x

theorem conjOrderRayAut_restrictNormal (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ} [NeZero N] [NeZero M]
    (hdvd : N ∣ M) :
    galOrderRayLevelRestrict D hD hdvd (conjOrderRayAut D hD M) = conjOrderRayAut D hD N := by
  ext x
  exact congrArg (fun u : ↥(orderRayClassField D hD M) ↦ (u : ℂ))
    (galOrderRayLevelRestrict_commutes D hD hdvd (conjOrderRayAut D hD M) x)

theorem orderRayArtinEquiv_idealClass (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (J : integralIdealsPrimeTo (orderRayModulus (quadOrder D hD) N)) :
    orderRayArtinEquiv D hD N
        (orderRayClassMk (quadOrder D hD) N (contractToOrderPrimeTo (quadOrder D hD) N J)) =
      rayClassArtinMap (orderRayModulus (quadOrder D hD) N)
        (isAdmissibleModulus_orderRayClassFieldOver D hD N)
        (idealClass (orderRayModulus (quadOrder D hD) N) J) := by
  rw [← rayToOrderRayClass_idealClass, orderRayArtinEquiv_rayToOrderRayClass]

theorem isArithFrobAt_orderRayArtinEquiv_idealClass (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (J : integralIdealsPrimeTo (orderRayModulus (quadOrder D hD) N))
    (Q : Ideal (𝓞 ↥(orderRayClassFieldOver D hD N))) [Q.IsPrime]
    [Q.LiesOver (J : Ideal (𝓞 ↥(imagQuadField D)))] :
    IsArithFrobAt (𝓞 ↥(imagQuadField D))
      (orderRayArtinEquiv D hD N
        (orderRayClassMk (quadOrder D hD) N
          (contractToOrderPrimeTo (quadOrder D hD) N J))) Q := by
  rw [orderRayArtinEquiv_idealClass]
  exact isArithFrobAt_rayClassArtinMap_idealClass _ J Q

private def conjGalOrderRay (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (σ : ↥(orderRayClassFieldOver D hD N) ≃ₐ[↥(imagQuadField D)]
      ↥(orderRayClassFieldOver D hD N)) :
    ↥(orderRayClassFieldOver D hD N) ≃ₐ[↥(imagQuadField D)]
      ↥(orderRayClassFieldOver D hD N) :=
  let c_ov := AlgEquiv.autCongr (orderRayOverEquivRat D hD N).symm (conjOrderRayAut D hD N)
  { toRingEquiv := (c_ov.symm.trans (σ.restrictScalars ℚ)).trans c_ov
    commutes' := fun k ↦ Subtype.ext <| by
      have h1 : c_ov.symm (algebraMap ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N) k) =
          algebraMap ↥(imagQuadField D) ↥(orderRayClassFieldOver D hD N)
            (imagQuadConjAut D k) := Subtype.ext rfl
      change ((c_ov (σ (c_ov.symm (algebraMap _ _ k))) : ↥(orderRayClassFieldOver D hD N)) :
        ℂ) = (k : ℂ)
      rw [h1, σ.commutes]
      simp [c_ov] }

private def conjGalOrderRayHom (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Gal(orderRayClassFieldOver D hD N / ↥(imagQuadField D)) →*
      Gal(orderRayClassFieldOver D hD N / ↥(imagQuadField D)) where
  toFun := conjGalOrderRay D hD N
  map_one' := by ext x; simp [conjGalOrderRay]
  map_mul' _ _ := by ext x; simp [conjGalOrderRay]

theorem conj_orderRayArtinEquiv (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : OrderRayClassGroup (quadOrder D hD) N) :
    conjOrderRayAut D hD N *
        AlgEquiv.autCongr (orderRayOverEquivRat D hD N)
          ((orderRayArtinEquiv D hD N x).restrictScalars ℚ) *
        conjOrderRayAut D hD N =
      AlgEquiv.autCongr (orderRayOverEquivRat D hD N)
        ((orderRayArtinEquiv D hD N (conjOrderRayClassGroup D hD N x)).restrictScalars ℚ) := by
  let K := ↥(imagQuadField D)
  let O := quadOrder D hD
  let E := ↥(orderRayClassFieldOver D hD N)
  let c_ov : E ≃ₐ[ℚ] E :=
    AlgEquiv.autCongr (orderRayOverEquivRat D hD N).symm (conjOrderRayAut D hD N)
  have hcomp : (conjGalOrderRayHom D hD N).comp (orderRayArtinEquiv D hD N).toMonoidHom =
      (orderRayArtinEquiv D hD N).toMonoidHom.comp
        (conjOrderRayClassGroup D hD N).toMonoidHom := by
    rw [← MonoidHom.cancel_right (rayToOrderRayClass_surjective O N)]
    apply RayClassGroup.hom_ext
    apply NumberFieldArithmetic.integralIdealsAway_hom_ext
    intro v hv
    let J : integralIdealsPrimeTo (orderRayModulus O N) := ⟨v.asIdeal, hv⟩
    let J' := autIntegralIdeal D hD N (imagQuadConjAut D) J
    have hJ'_cop := Modulus.isCoprimeTo_iff.mp (Modulus.mem_integralIdealsPrimeTo.mp J'.2)
    let c_O : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (imagQuadConjAut D).toRingEquiv
    have hc_sq : c_O.symm = c_O := mapRingEquiv_conj_symm D
    have hJ'prime : (J' : Ideal (𝓞 K)).IsPrime := by
      rw [coe_autIntegralIdeal]; exact Ideal.map_isPrime_of_equiv c_O
    let v' : HeightOneSpectrum (𝓞 K) := ⟨J', hJ'prime, hJ'_cop.1⟩
    have hv'_not : v' ∉ (orderRayModulus O N).support := fun hm ↦ hJ'_cop.2 v' hm dvd_rfl
    obtain ⟨Q, _, hQo⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
    let c_E : 𝓞 E ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv c_ov.toRingEquiv
    let Q' : Ideal (𝓞 E) := Q.map (c_E : 𝓞 E →+* 𝓞 E)
    have hQ'p : Q'.IsPrime := Ideal.map_isPrime_of_equiv c_E
    have hQ'o : Q'.LiesOver (J' : Ideal (𝓞 K)) := ⟨by
      ext a
      rw [Ideal.under_def, Ideal.mem_comap]
      change a ∈ (J' : Ideal (𝓞 K)) ↔ (algebraMap (𝓞 K) (𝓞 E)) a ∈ Q.map (c_E : 𝓞 E →+* 𝓞 E)
      rw [mem_ideal_map_ringEquiv_iff]
      have hce : c_E.symm (algebraMap (𝓞 K) (𝓞 E) a) = algebraMap (𝓞 K) (𝓞 E) (c_O a) :=
        RingOfIntegers.ext rfl
      rw [hce, ← Ideal.mem_comap, ← Ideal.under_def, ← hQo.over, coe_autIntegralIdeal]
      change a ∈ (J : Ideal (𝓞 K)).map (c_O : 𝓞 K →+* 𝓞 K) ↔ c_O a ∈ (J : Ideal (𝓞 K))
      rw [mem_ideal_map_ringEquiv_iff c_O, hc_sq]⟩
    have hfrob₁ := isArithFrobAt_orderRayArtinEquiv_idealClass D hD N J Q
    have hfrob₂ := isArithFrobAt_orderRayArtinEquiv_idealClass D hD N J' Q'
    have hfrob₁' : IsArithFrobAt (𝓞 K)
        (conjGalOrderRayHom D hD N (orderRayArtinEquiv D hD N
          (orderRayClassMk O N (contractToOrderPrimeTo O N J)))) Q' := by
      intro w
      obtain ⟨z, rfl⟩ := c_E.surjective w
      have hcard : Nat.card (𝓞 K ⧸ Q'.under (𝓞 K)) = Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
        rw [← hQ'o.over, ← hQo.over]
        exact (Nat.card_congr (Ideal.quotientEquiv v.asIdeal (J' : Ideal (𝓞 K)) c_O
          (coe_autIntegralIdeal D hD N (imagQuadConjAut D) J)).toEquiv).symm
      rw [hcard]
      have hsmul : ∀ (τ : E ≃ₐ[K] E) (u : 𝓞 E), ((τ • u : 𝓞 E) : E) = τ (u : E) := fun τ u ↦ by
        rw [RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_smul_eq_apply,
          ← RingOfIntegers.coe_eq_algebraMap]
      have hact : (conjGalOrderRayHom D hD N (orderRayArtinEquiv D hD N
          (orderRayClassMk O N (contractToOrderPrimeTo O N J)))) • c_E z =
          c_E ((orderRayArtinEquiv D hD N
            (orderRayClassMk O N (contractToOrderPrimeTo O N J))) • z) := by
        apply RingOfIntegers.ext
        rw [hsmul, RingOfIntegers.mapRingEquiv_apply, RingOfIntegers.mapRingEquiv_apply, hsmul]
        change c_ov (orderRayArtinEquiv D hD N _ (c_ov.symm (c_ov (z : E)))) =
          c_ov (orderRayArtinEquiv D hD N _ (z : E))
        rw [c_ov.symm_apply_apply]
      rw [MulSemiringAction.toAlgHom_apply, hact, ← map_pow, ← map_sub]
      exact Ideal.mem_map_of_mem c_E (hfrob₁ z)
    have : Algebra.IsUnramifiedAt (𝓞 K) Q' :=
      (isAdmissibleModulus_orderRayClassFieldOver D hD N).isUnramifiedAway v' hv'_not Q'
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, rayToOrderRayClass_idealClass]
    rw [NumberField.isArithFrobAt_eq_of_isUnramifiedAt hfrob₁' hfrob₂,
      conjOrderRayClassGroup_idealClass]
  have hx' := DFunLike.congr_fun hcomp x
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at hx'
  ext z
  have hz := congrArg (fun σ : E ≃ₐ[K] E ↦ (σ ((orderRayOverEquivRat D hD N).symm z) : ℂ)) hx'
  have hc_symm : (conjOrderRayAut D hD N).symm = conjOrderRayAut D hD N :=
    AlgEquiv.ext fun _ ↦ Subtype.ext rfl
  simpa [conjGalOrderRayHom, conjGalOrderRay, c_ov, hc_symm] using hz

private theorem card_zpowers_conjOrderRayAut (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Nat.card ↥(Subgroup.zpowers (conjOrderRayAut D hD N)) = 2 := by
  rw [Nat.card_zpowers, orderOf_eq_prime (by rw [sq]; exact conjOrderRayAut_sq D hD N)
    (conjOrderRayAut_ne_one D hD N)]

private theorem card_gal_imagQuadField (D : ℤ) (hD : IsNegDiscr D) :
    Nat.card (↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) = 2 := by
  have := isGalois_imagQuadField hD
  rw [IsGalois.card_aut_eq_finrank]
  exact finrank_imagQuadField hD

private theorem galOrderRay_isComplement' (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    (galOrderRayResQuad D hD N).ker.IsComplement'
      (Subgroup.zpowers (conjOrderRayAut D hD N)) := by
  let rK := galOrderRayResQuad D hD N
  let c := conjOrderRayAut D hD N
  have hc_ord : orderOf c = 2 := orderOf_eq_prime
    (by rw [sq]; exact conjOrderRayAut_sq D hD N) (conjOrderRayAut_ne_one D hD N)
  have hH_index : rK.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (galOrderRayResQuad_surjective D hD N),
      Subgroup.card_top, card_gal_imagQuadField D hD]
  have hmul_card : Nat.card rK.ker * Nat.card (Subgroup.zpowers c) =
      Nat.card (↥(orderRayClassField D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N)) := by
    rw [card_zpowers_conjOrderRayAut D hD N, ← hH_index, Subgroup.card_mul_index]
  have hdisj : Disjoint rK.ker (Subgroup.zpowers c) := by
    rw [Subgroup.disjoint_def]
    intro σ hσH hσC
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσC
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · rw [← zpow_mod_orderOf, hc_ord, Nat.cast_ofNat, h0, zpow_zero]
    · exfalso
      have hc1 : c ^ n = c := by rw [← zpow_mod_orderOf, hc_ord, Nat.cast_ofNat, h1, zpow_one]
      have hr : rK c = 1 := MonoidHom.mem_ker.mp (hc1 ▸ hσH)
      exact imagQuadConjAut_ne_one hD ((restrictNormalHom_conjOrderRayAut D hD N).symm.trans hr)
  exact Subgroup.isComplement'_of_card_mul_and_disjoint hmul_card hdisj

private def galOrderRayRsHom (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    (↥(orderRayClassFieldOver D hD N) ≃ₐ[↥(imagQuadField D)]
      ↥(orderRayClassFieldOver D hD N)) →*
      (↥(orderRayClassField D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N)) :=
  (AlgEquiv.autCongr (orderRayOverEquivRat D hD N)).toMonoidHom.comp
    (AlgEquiv.restrictScalarsHom ℚ)

private theorem galOrderRayRsHom_injective (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Function.Injective (galOrderRayRsHom D hD N) :=
  (AlgEquiv.autCongr (orderRayOverEquivRat D hD N)).injective.comp
    fun _ _ h ↦ AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h x

private theorem galOrderRayRsHom_range (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    (galOrderRayRsHom D hD N).range = (galOrderRayResQuad D hD N).ker := by
  let K := ↥(imagQuadField D)
  let E_K := orderRayClassFieldOver D hD N
  let E_Q := orderRayClassField D hD N
  let iK : K →ₐ[ℚ] ↥E_Q :=
    IntermediateField.inclusion (imagQuadField_le_orderRayClassField D hD N)
  let eOv := orderRayOverEquivRat D hD N
  ext σ
  refine ⟨fun ⟨τ, hτ⟩ ↦ ?_, fun hσ ↦ ?_⟩
  · rw [← hτ, MonoidHom.mem_ker]
    ext k
    have hcomm := galOrderRayResQuad_commutes D hD N (galOrderRayRsHom D hD N τ) k
    have hfix : galOrderRayRsHom D hD N τ (iK k) = iK k := Subtype.ext <| by
      change ((τ (eOv.symm (iK k)) : ↥E_K) : ℂ) = (k : ℂ)
      rw [show eOv.symm (iK k) = algebraMap K ↥E_K k from Subtype.ext rfl, τ.commutes]
      rfl
    exact congrArg (fun u : ↥E_Q ↦ (u : ℂ)) (hcomm.trans hfix)
  · refine ⟨{ ((AlgEquiv.autCongr eOv.symm) σ).toRingEquiv with
        commutes' := fun k ↦ Subtype.ext <| by
          change (σ (iK k) : ℂ) = (k : ℂ)
          have hcomm := galOrderRayResQuad_commutes D hD N σ k
          rw [MonoidHom.mem_ker.mp hσ, AlgEquiv.one_apply] at hcomm
          exact congrArg (fun u : ↥E_Q ↦ (u : ℂ)) hcomm.symm }, ?_⟩
    ext x; rfl

private def galOrderRayKerEquiv (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    ↥(galOrderRayResQuad D hD N).ker ≃* OrderRayClassGroup (quadOrder D hD) N :=
  ((MulEquiv.ofBijective (galOrderRayRsHom D hD N).rangeRestrict
      ⟨fun _ _ h ↦ galOrderRayRsHom_injective D hD N (congrArg Subtype.val h),
        (galOrderRayRsHom D hD N).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (galOrderRayRsHom_range D hD N))).symm.trans
    (orderRayArtinEquiv D hD N).symm

private def galOrderRayConjEquiv (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    ↥(Subgroup.zpowers (conjOrderRayAut D hD N)) ≃*
      (↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) :=
  let rK := galOrderRayResQuad D hD N
  let C := Subgroup.zpowers (conjOrderRayAut D hD N)
  have hrc_inj : Function.Injective (rK.comp C.subtype) :=
    fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ Subtype.ext <| eq_of_mul_inv_eq_one <|
      Subgroup.disjoint_def.mp (galOrderRay_isComplement' D hD N).disjoint
        (MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv]; exact mul_inv_eq_one.mpr hab))
        (C.mul_mem ha (C.inv_mem hb))
  MulEquiv.ofBijective (rK.comp C.subtype)
    ⟨hrc_inj, (Nat.bijective_iff_injective_and_card (rK.comp C.subtype)).mpr
      ⟨hrc_inj, (card_zpowers_conjOrderRayAut D hD N).trans
        (card_gal_imagQuadField D hD).symm⟩ |>.2⟩

/-- Semidirect product decomposition `Gal(K_{O, N} / ℚ) ≃* (I(O, N) / P₁(O, N)) ⋊ Gal(K / ℚ)`. -/
def galOrderRayOverRatEquivSemidirect (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    (↥(orderRayClassField D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N)) ≃*
      OrderRayClassGroup (quadOrder D hD) N ⋊[orderRayConjAction D hD N]
        (↥(imagQuadField D) ≃ₐ[ℚ] ↥(imagQuadField D)) := by
  let rK := galOrderRayResQuad D hD N
  let H := rK.ker
  let c := conjOrderRayAut D hD N
  have _ : H.Normal := MonoidHom.normal_ker rK
  let eHC := SemidirectProduct.mulEquivSubgroup (galOrderRay_isComplement' D hD N)
  let equivH := galOrderRayKerEquiv D hD N
  let equivC := galOrderRayConjEquiv D hD N
  refine eHC.symm.trans (SemidirectProduct.congr equivH equivC fun g ↦ ?_)
  ext ⟨h, hh⟩
  simp only [MulEquiv.trans_apply, MonoidHom.comp_apply]
  rcases algEquiv_imagQuadField_eq_one_or_conj hD (equivC g) with h1 | hc1
  · have hg1 : g = 1 := equivC.injective (by simpa using h1)
    rw [h1, hg1, map_one, map_one, map_one, MulAut.one_apply, MulAut.one_apply]
  · have hcg_sub : g = ⟨c, Subgroup.mem_zpowers c⟩ := equivC.injective <| by
      change equivC g = rK c
      rw [hc1, restrictNormalHom_conjOrderRayAut]
    have hcg : (g : ↥(orderRayClassField D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N)) = c :=
      congrArg Subtype.val hcg_sub
    have hh_eq : h = galOrderRayRsHom D hD N (orderRayArtinEquiv D hD N (equivH ⟨h, hh⟩)) := by
      have hinv := congrArg Subtype.val (equivH.symm_apply_apply ⟨h, hh⟩)
      change (galOrderRayRsHom D hD N (orderRayArtinEquiv D hD N (equivH ⟨h, hh⟩))) = h at hinv
      exact hinv.symm
    have hconj2 : (⟨g.1 * h * g.1⁻¹, (MonoidHom.normal_ker rK).conj_mem h hh g.1⟩ : H) =
        equivH.symm (conjOrderRayClassGroup D hD N (equivH ⟨h, hh⟩)) := by
      apply Subtype.ext
      change g.1 * h * g.1⁻¹ = _
      rw [hcg, inv_eq_of_mul_eq_one_left (conjOrderRayAut_sq D hD N)]
      conv_lhs => rw [hh_eq]
      change _ = galOrderRayRsHom D hD N
        (orderRayArtinEquiv D hD N (conjOrderRayClassGroup D hD N (equivH ⟨h, hh⟩)))
      exact conj_orderRayArtinEquiv D hD N (equivH ⟨h, hh⟩)
    have hres := congrArg equivH hconj2
    rw [equivH.apply_symm_apply] at hres
    change equivH ⟨g.1 * h * g.1⁻¹, _⟩ = _
    rw [hres, hc1]
    rfl

theorem galOrderRayOverRatEquivSemidirect_rightHom (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (σ : ↥(orderRayClassField D hD N) ≃ₐ[ℚ] ↥(orderRayClassField D hD N)) :
    SemidirectProduct.rightHom (galOrderRayOverRatEquivSemidirect D hD N σ) =
      galOrderRayResQuad D hD N σ := by
  let rK := galOrderRayResQuad D hD N
  have _ : rK.ker.Normal := MonoidHom.normal_ker rK
  let eHC := SemidirectProduct.mulEquivSubgroup (galOrderRay_isComplement' D hD N)
  have hmul : ((eHC.symm σ).left : _ ≃ₐ[ℚ] _) * ((eHC.symm σ).right : _ ≃ₐ[ℚ] _) = σ := by
    have h := eHC.apply_symm_apply σ
    rwa [SemidirectProduct.mulEquivSubgroup_apply] at h
  have hker : rK ((eHC.symm σ).left : _ ≃ₐ[ℚ] _) = 1 := MonoidHom.mem_ker.mp (eHC.symm σ).left.2
  change rK ((eHC.symm σ).right : _ ≃ₐ[ℚ] _) = rK σ
  rw [← one_mul (rK _), ← hker, ← map_mul, hmul]

theorem isGalois_imagQuadMaxAbelian_over_rat (D : ℤ) (hD : IsNegDiscr D) :
    IsGalois ℚ ↥(imagQuadMaxAbelian D) := by
  have hnorm : Normal ℚ ↥(imagQuadMaxAbelian D) := by
    rw [← iSup_orderRayClassField_eq_maximalAbelian D hD]
    exact IntermediateField.normal_iSup _
      (h := fun N ↦ (isGalois_orderRayClassField_over_rat D hD N.val).to_normal)
  exact ⟨⟩

end ConjugationAndGalois

end Papers.arxiv_2505_09163
