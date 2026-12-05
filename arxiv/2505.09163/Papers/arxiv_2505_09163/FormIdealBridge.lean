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

public import Papers.arxiv_2505_09163.OrderRayGalois
public import Papers.arxiv_2505_09163.FormPointBijection

import Mathlib.Algebra.Group.TransferInstance
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Proper
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Change
import TauCeti.NumberTheory.BinaryQuadraticForm.Ideal.Normalization
import TauCeti.NumberTheory.NumberField.Global.Orders.Hom
import TauCeti.NumberTheory.NumberField.Global.Orders.Functoriality
import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

/-!
# The Form–Ideal Bridge and Proposition 2.1(i)

This module constructs the canonical bridge between primitive positive definite binary quadratic
forms of discriminant `D` and proper fractional ideals of the quadratic order `O` of
discriminant `D` in `K = ℚ(√D) ⊆ ℂ`, proving Proposition 2.1(i) of
Ho Yun Jung, Ja Kyung Koo, and Dong Hwa Shin, *Inverse limits of CM points on certain Shimura
varieties* (`arXiv:2505.09163`):
`Q(D, N) / ~_{Γ₁(N)} ≃ I(O, N) / P₁(O, N) ≃ Gal(K_{O, N} / K)`,
together with compatibility under level transitions `N ∣ M` and the induced group structure on
`Q(D, N) / ~_{Γ₁(N)}`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2505_09163.formRootInK`: the upper half-plane root `ω_Q` inside `ℚ(√D)`.
* `Papers.arxiv_2505_09163.formUnitIdeal`, `Papers.arxiv_2505_09163.mem_formUnitIdeal_iff`,
  `Papers.arxiv_2505_09163.formUnitIdeal_mem_orderIdealsPrimeTo`: the proper fractional
  `O`-ideal `ℤ ω_Q + ℤ` coprime to `N`.
* `Papers.arxiv_2505_09163.formClassToOrderRayEquiv`,
  `Papers.arxiv_2505_09163.formClassToOrderRayEquiv_mk`,
  `Papers.arxiv_2505_09163.formClassToOrderRayEquiv_level`,
  `Papers.arxiv_2505_09163.formClassToOrderRayEquiv_levelMap`: bijection
  `Q(D, N) / ~_{Γ₁(N)} ≃ I(O, N) / P₁(O, N)` and level compatibility.
* `Papers.arxiv_2505_09163.formClassCommGroup`,
  `Papers.arxiv_2505_09163.formClassMulEquivOrderRay`: induced group structure and isomorphism
  `Q(D, N) / ~_{Γ₁(N)} ≃* I(O, N) / P₁(O, N)`.
* `Papers.arxiv_2505_09163.formClassEquivGalOverQuad`,
  `Papers.arxiv_2505_09163.formClassMulEquivGalOverQuad`,
  `Papers.arxiv_2505_09163.restrictNormalHom_formClassEquivGalOverQuad`: identification with
  `Gal(K_{O, N} / K)` and level compatibility.

## Source correspondence

* `CM-points_0514_.tex`, lines 301–312, Proposition 2.1(i): the bijection `[Q] ↦ [ℤ ω_Q + ℤ]`,
  induced group structure on
  `Q(D, N) / ~_{Γ₁(N)}`, and isomorphism with `Gal(K_{O, N} / K)`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_09163

open Complex IntermediateField Matrix Matrix.SpecialLinearGroup CongruenceSubgroup NumberField
open TauCeti TauCeti.GlobalNumberFields
open UpperHalfPlane hiding I
open scoped MatrixGroups NumberField nonZeroDivisors

/-! ### Quadratic Order Isomorphism between Model and `imagQuadField D` -/

section QuadOrderBridge

private abbrev quadModelField (D : ℤ) : Type := QuadraticAlgebra ℚ (D : ℚ) 0

private abbrev quadModelOrder (D : ℤ) (hD : IsNegDiscr D) [Fact (¬ IsSquare D)] :
    NumberFieldOrder (quadModelField D) :=
  TauCeti.QuadraticOrder.numberFieldOrder D (isNegDiscr_iff.mp hD).2

private abbrev fracIdealO (D : ℤ) (hD : IsNegDiscr D) : Type :=
  FractionalIdeal (nonZeroDivisors (quadOrder D hD).toSubalgebra) ↥(imagQuadField D)

private lemma fact_not_isSquare {D : ℤ} (hD : IsNegDiscr D) : Fact (¬ IsSquare D) :=
  ⟨hD.not_isSquare⟩

private def quadAlgEquiv (D : ℤ) (hD : IsNegDiscr D) [Fact (¬ IsSquare D)] :
    quadModelField D ≃ₐ[ℚ] ↥(imagQuadField D) :=
  TauCeti.QuadraticOrder.algEquivOfSqrt D (sqrtDiscrSub D)
    (by exact_mod_cast sq_sqrtDiscrSub hD.lt_zero) (finrank_imagQuadField hD)

private theorem quadOrder_eq_numberFieldOrderOfSqrt (D : ℤ) (hD : IsNegDiscr D)
    [Fact (¬ IsSquare D)] :
    quadOrder D hD = TauCeti.QuadraticOrder.numberFieldOrderOfSqrt D (isNegDiscr_iff.mp hD).2
      (sqrtDiscrSub D) (by exact_mod_cast sq_sqrtDiscrSub hD.lt_zero)
      (finrank_imagQuadField hD) := by
  let O₁ := quadOrder D hD
  let O₂ := TauCeti.QuadraticOrder.numberFieldOrderOfSqrt D (isNegDiscr_iff.mp hD).2
    (sqrtDiscrSub D) (by exact_mod_cast sq_sqrtDiscrSub hD.lt_zero) (finrank_imagQuadField hD)
  have hdisc : O₁.discr = O₂.discr :=
    (quadOrder_discr D hD).trans
      (TauCeti.QuadraticOrder.numberFieldOrderOfSqrt_discr D (isNegDiscr_iff.mp hD).2
        (sqrtDiscrSub D) (by exact_mod_cast sq_sqrtDiscrSub hD.lt_zero)
        (finrank_imagQuadField hD)).symm
  rw [NumberFieldOrder.discr_eq_index_sq_mul, NumberFieldOrder.discr_eq_index_sq_mul] at hdisc
  have hsq : O₁.index ^ 2 = O₂.index ^ 2 := by
    exact_mod_cast mul_right_cancel₀ (NumberField.discr_ne_zero ↥(imagQuadField D)) hdisc
  have hidx : O₁.index = O₂.index := Nat.pow_left_injective two_ne_zero hsq
  calc
    O₁ = intAddMulOrder ↥(imagQuadField D) O₂.index :=
      (NumberFieldOrder.eq_intAddMulOrder_iff (finrank_imagQuadField hD)).mpr hidx
    _ = O₂ := (NumberFieldOrder.eq_intAddMulOrder_index (finrank_imagQuadField hD) O₂).symm

private def quadOrderHomTo (D : ℤ) (hD : IsNegDiscr D) [Fact (¬ IsSquare D)] :
    NumberFieldOrder.Hom (quadModelOrder D hD) (quadOrder D hD) where
  fieldHom := (quadAlgEquiv D hD).toRingHom
  map_mem' {x} hx := by
    rw [TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra] at hx
    rw [quadOrder_eq_numberFieldOrderOfSqrt D hD,
      TauCeti.QuadraticOrder.numberFieldOrderOfSqrt_toSubalgebra]
    exact Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩

private def quadOrderHomFrom (D : ℤ) (hD : IsNegDiscr D) [Fact (¬ IsSquare D)] :
    NumberFieldOrder.Hom (quadOrder D hD) (quadModelOrder D hD) where
  fieldHom := (quadAlgEquiv D hD).symm.toRingHom
  map_mem' {y} hy := by
    rw [quadOrder_eq_numberFieldOrderOfSqrt D hD,
      TauCeti.QuadraticOrder.numberFieldOrderOfSqrt_toSubalgebra, Subalgebra.mem_map] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra]
    have hsymm : (quadAlgEquiv D hD).symm y = x :=
      (quadAlgEquiv D hD).symm_apply_eq.mpr hxy.symm
    change (quadAlgEquiv D hD).symm y ∈ _
    rw [hsymm]
    exact hx

private theorem quadOrderHomTo_apply (D : ℤ) (hD : IsNegDiscr D) [Fact (¬ IsSquare D)]
    (x : quadModelField D) : (quadOrderHomTo D hD) x = quadAlgEquiv D hD x := (rfl)

private theorem quadOrderHomFrom_apply (D : ℤ) (hD : IsNegDiscr D) [Fact (¬ IsSquare D)]
    (y : ↥(imagQuadField D)) : (quadOrderHomFrom D hD) y = (quadAlgEquiv D hD).symm y := (rfl)

private theorem quadOrderHomTo_comp_from (D : ℤ) (hD : IsNegDiscr D) [Fact (¬ IsSquare D)] :
    (quadOrderHomTo D hD).comp (quadOrderHomFrom D hD) =
      NumberFieldOrder.Hom.id (quadOrder D hD) := by
  apply NumberFieldOrder.Hom.ext
  intro x
  simp only [NumberFieldOrder.Hom.comp_apply, NumberFieldOrder.Hom.id_apply,
    quadOrderHomTo_apply, quadOrderHomFrom_apply, AlgEquiv.apply_symm_apply]

private theorem quadOrderHomFrom_comp_to (D : ℤ) (hD : IsNegDiscr D) [Fact (¬ IsSquare D)] :
    (quadOrderHomFrom D hD).comp (quadOrderHomTo D hD) =
      NumberFieldOrder.Hom.id (quadModelOrder D hD) := by
  apply NumberFieldOrder.Hom.ext
  intro x
  simp only [NumberFieldOrder.Hom.comp_apply, NumberFieldOrder.Hom.id_apply,
    quadOrderHomTo_apply, quadOrderHomFrom_apply, AlgEquiv.symm_apply_apply]

private theorem mem_mapFractionalIdeal_quadOrderHomTo_iff (D : ℤ) (hD : IsNegDiscr D)
    [Fact (¬ IsSquare D)]
    (I : FractionalIdeal (nonZeroDivisors (quadModelOrder D hD).toSubalgebra) (quadModelField D))
    (y : ↥(imagQuadField D)) :
    y ∈ (quadOrderHomTo D hD).mapFractionalIdeal I ↔ (quadAlgEquiv D hD).symm y ∈ I := by
  constructor
  · intro hy
    have hmem := (quadOrderHomFrom D hD).map_mem_mapFractionalIdeal hy
    rw [← RingHom.comp_apply, ← NumberFieldOrder.Hom.mapFractionalIdeal_comp,
      quadOrderHomFrom_comp_to, NumberFieldOrder.Hom.mapFractionalIdeal_id,
      RingHom.id_apply] at hmem
    exact hmem
  · intro hy
    simpa [quadOrderHomTo_apply] using (quadOrderHomTo D hD).map_mem_mapFractionalIdeal hy

private theorem mem_mapFractionalIdeal_quadOrderHomFrom_iff (D : ℤ) (hD : IsNegDiscr D)
    [Fact (¬ IsSquare D)] (J : fracIdealO D hD) (x : quadModelField D) :
    x ∈ (quadOrderHomFrom D hD).mapFractionalIdeal J ↔ quadAlgEquiv D hD x ∈ J := by
  constructor
  · intro hx
    have hmem := (quadOrderHomTo D hD).map_mem_mapFractionalIdeal hx
    rw [← RingHom.comp_apply, ← NumberFieldOrder.Hom.mapFractionalIdeal_comp,
      quadOrderHomTo_comp_from, NumberFieldOrder.Hom.mapFractionalIdeal_id,
      RingHom.id_apply] at hmem
    exact hmem
  · intro hx
    simpa [quadOrderHomFrom_apply] using (quadOrderHomFrom D hD).map_mem_mapFractionalIdeal hx

end QuadOrderBridge

/-! ### The Form Root `ω_Q` and Unit Lattice Ideal `ℤ ω_Q + ℤ` -/

section FormUnitIdeal

/-- The upper half-plane root `ω_Q = (-b + √D) / (2a)` viewed as an element of
`imagQuadField D = ℚ(√D)`. -/
def formRootInK {D : ℤ} (_hD : IsNegDiscr D) {N : ℕ} (Q : ↥(definiteForms D N)) :
    ↥(imagQuadField D) :=
  (-(Q.1.b : ↥(imagQuadField D)) + sqrtDiscrSub D) / (2 * (Q.1.a : ↥(imagQuadField D)))

theorem formRootInK_def {D : ℤ} (hD : IsNegDiscr D) {N : ℕ} (Q : ↥(definiteForms D N)) :
    formRootInK hD Q =
      (-(Q.1.b : ↥(imagQuadField D)) + sqrtDiscrSub D) / (2 * (Q.1.a : ↥(imagQuadField D))) :=
  (rfl)

/-- The field element `formRootInK hD Q` coerces to the complex upper half-plane root `formRoot`. -/
@[simp]
theorem coe_formRootInK {D : ℤ} (hD : IsNegDiscr D) {N : ℕ} (Q : ↥(definiteForms D N)) :
    (formRootInK hD Q : ℂ) = (formRoot hD.lt_zero Q : ℂ) := by
  rw [coe_formRoot, formRootInK]
  push_cast
  simp only [coe_sqrtDiscrSub]
  norm_cast

theorem formRootInK_ne_zero {D : ℤ} (hD : IsNegDiscr D) {N : ℕ} (Q : ↥(definiteForms D N)) :
    formRootInK hD Q ≠ 0 := by
  intro h0
  have him := congrArg (fun z : ↥(imagQuadField D) ↦ (z : ℂ).im) h0
  rw [coe_formRootInK, ZeroMemClass.coe_zero, Complex.zero_im] at him
  exact (formRoot hD.lt_zero Q).im_pos.ne' him

private theorem quadAlgEquiv_idealGenerator {D : ℤ} (hD : IsNegDiscr D) [Fact (¬ IsSquare D)]
    {N : ℕ} (Q : ↥(definiteForms D N)) :
    quadAlgEquiv D hD (Q.1.idealGenerator D) = (Q.1.a : ↥(imagQuadField D)) * formRootInK hD Q := by
  have ha : (Q.1.a : ↥(imagQuadField D)) ≠ 0 :=
    Int.cast_ne_zero.mpr (mem_definiteForms_iff.mp Q.2).2.2.1.ne'
  rw [quadAlgEquiv, TauCeti.QuadraticOrder.algEquivOfSqrt_apply,
    BinaryQuadraticForm.idealGenerator_re, BinaryQuadraticForm.idealGenerator_im, formRootInK]
  simp only [Algebra.smul_def, eq_ratCast]
  push_cast
  field_simp [ha]

private def formIdealInK (D : ℤ) (hD : IsNegDiscr D) {N : ℕ} (Q : ↥(definiteForms D N)) :
    (quadOrder D hD).invertibleProperFractionalIdeals :=
  let _ : Fact (¬ IsSquare D) := fact_not_isSquare hD
  (quadOrderHomTo D hD).mapInvertible
    (Q.1.invertibleFractionalIdeal D (mem_definiteForms_iff.mp Q.2).2.1
      (mem_definiteForms_iff.mp Q.2).1)

/-- The unit lattice ideal `ℤ ω_Q + ℤ = a⁻¹ I_Q` attached to a positive definite form
`Q ∈ Q(D, N)`, as an invertible proper fractional ideal of `quadOrder D hD`. -/
def formUnitIdeal (D : ℤ) (hD : IsNegDiscr D) {N : ℕ} (Q : ↥(definiteForms D N)) :
    (quadOrder D hD).invertibleProperFractionalIdeals :=
  have haK : (Q.1.a : ↥(imagQuadField D)) ≠ 0 :=
    Int.cast_ne_zero.mpr (mem_definiteForms_iff.mp Q.2).2.2.1.ne'
  (toPrincipalIdeal (quadOrder D hD).toSubalgebra ↥(imagQuadField D)
    (Units.mk0 (Q.1.a : ↥(imagQuadField D)) haK))⁻¹ * formIdealInK D hD Q

private theorem coe_formUnitIdeal (D : ℤ) (hD : IsNegDiscr D) [Fact (¬ IsSquare D)]
    {N : ℕ} (Q : ↥(definiteForms D N)) :
    ((formUnitIdeal D hD Q : (quadOrder D hD).invertibleProperFractionalIdeals) :
        fracIdealO D hD) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (quadOrder D hD).toSubalgebra)
        ((Q.1.a : ↥(imagQuadField D))⁻¹) *
        (quadOrderHomTo D hD).mapFractionalIdeal
          (Q.1.fractionalIdeal D (mem_definiteForms_iff.mp Q.2).2.1) := by
  rw [formUnitIdeal, Units.val_mul, ← map_inv, coe_toPrincipalIdeal, Units.val_inv_eq_inv_val,
    Units.val_mk0, formIdealInK, NumberFieldOrder.Hom.coe_mapInvertible,
    TauCeti.BinaryQuadraticForm.coe_invertibleFractionalIdeal]

/-- Membership in `formUnitIdeal D hD Q` characterizes the lattice `ℤ ω_Q + ℤ`. -/
theorem mem_formUnitIdeal_iff {D : ℤ} (hD : IsNegDiscr D) {N : ℕ}
    (Q : ↥(definiteForms D N)) (z : ↥(imagQuadField D)) :
    z ∈ ((formUnitIdeal D hD Q : (quadOrder D hD).invertibleProperFractionalIdeals) :
      FractionalIdeal (nonZeroDivisors (quadOrder D hD).toSubalgebra) ↥(imagQuadField D)) ↔
      ∃ m n : ℤ, m • formRootInK hD Q + n • (1 : ↥(imagQuadField D)) = z := by
  let _ : Fact (¬ IsSquare D) := fact_not_isSquare hD
  let K := ↥(imagQuadField D)
  have haK : (Q.1.a : K) ≠ 0 := Int.cast_ne_zero.mpr (mem_definiteForms_iff.mp Q.2).2.2.1.ne'
  rw [coe_formUnitIdeal D hD Q, FractionalIdeal.mem_singleton_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨n, m, hnm⟩ := (TauCeti.BinaryQuadraticForm.mem_fractionalIdeal_iff Q.1 D
      (mem_definiteForms_iff.mp Q.2).2.1 _).mp
      ((mem_mapFractionalIdeal_quadOrderHomTo_iff D hD _ w).mp hw)
    have hweq : w = n • (Q.1.a : K) + m • ((Q.1.a : K) * formRootInK hD Q) := by
      have hmap := congrArg (quadAlgEquiv D hD) hnm
      rw [AlgEquiv.apply_symm_apply, map_add, map_zsmul, map_zsmul, map_intCast,
        quadAlgEquiv_idealGenerator hD Q] at hmap
      exact hmap.symm
    refine ⟨m, n, ?_⟩
    rw [hweq]
    simp only [zsmul_eq_mul, mul_one]
    field_simp [haK]
    ring
  · rintro ⟨m, n, rfl⟩
    let u : quadModelField D := n • (Q.1.a : quadModelField D) + m • Q.1.idealGenerator D
    have hu : u ∈ Q.1.fractionalIdeal D (mem_definiteForms_iff.mp Q.2).2.1 :=
      (TauCeti.BinaryQuadraticForm.mem_fractionalIdeal_iff Q.1 D _ u).mpr ⟨n, m, rfl⟩
    refine ⟨quadAlgEquiv D hD u, (mem_mapFractionalIdeal_quadOrderHomTo_iff D hD _ _).mpr ?_, ?_⟩
    · simpa only [AlgEquiv.symm_apply_apply] using hu
    · dsimp [u]
      rw [map_add, map_zsmul, map_zsmul, map_intCast, quadAlgEquiv_idealGenerator hD Q]
      simp only [zsmul_eq_mul, mul_one]
      field_simp [haK]
      ring

theorem formUnitIdeal_val_eq {D : ℤ} (hD : IsNegDiscr D) {N M : ℕ}
    {Q₁ : ↥(definiteForms D N)} {Q₂ : ↥(definiteForms D M)} (hQ : Q₁.1 = Q₂.1) :
    formUnitIdeal D hD Q₁ = formUnitIdeal D hD Q₂ := by
  have hroot : formRootInK hD Q₁ = formRootInK hD Q₂ := by simp only [formRootInK, hQ]
  apply Units.ext
  ext z
  rw [mem_formUnitIdeal_iff, mem_formUnitIdeal_iff, hroot]

theorem formUnitIdeal_mem_orderIdealsPrimeTo (D : ℤ) (hD : IsNegDiscr D) {N : ℕ}
    (Q : ↥(definiteForms D N)) :
    formUnitIdeal D hD Q ∈ orderIdealsPrimeTo (quadOrder D hD) N := by
  let _ : Fact (¬ IsSquare D) := fact_not_isSquare hD
  let O := quadOrder D hD
  let K := ↥(imagQuadField D)
  have hQ := mem_definiteForms_iff.mp Q.2
  have haK : (Q.1.a : K) ≠ 0 := Int.cast_ne_zero.mpr hQ.2.2.1.ne'
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hQ.2.2.2
  have hspan_mem : toPrincipalIdeal O.toSubalgebra K (Units.mk0 (Q.1.a : K) haK) ∈
      orderIdealsPrimeTo O N := by
    let aO : O.toSubalgebra := (Q.1.a : O.toSubalgebra)
    have haO : aO ≠ 0 := fun h ↦ haK (by simpa [aO] using congrArg Subtype.val h)
    refine mem_orderIdealsPrimeTo_of_integral (A := Ideal.span {aO}) ?_ ?_ ?_
    · simpa [Ideal.span_singleton_eq_bot] using haO
    · rw [Ideal.eq_top_iff_one]
      have h1 : (1 : O.toSubalgebra) = (u : O.toSubalgebra) * aO +
          (v : O.toSubalgebra) * (N : O.toSubalgebra) := by
        apply Subtype.ext
        have huvK : (u : K) * (Q.1.a : K) + (v : K) * (N : K) = 1 := by exact_mod_cast huv
        simpa [aO] using huvK.symm
      rw [h1]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self aO))
        (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (N : O.toSubalgebra)))
    · rw [coe_toPrincipalIdeal, Units.val_mk0, FractionalIdeal.coeIdeal_span_singleton]
      rfl
  have hIK_le : ((formIdealInK D hD Q : O.invertibleProperFractionalIdeals) :
      fracIdealO D hD) ≤ 1 := by
    intro y hy
    rw [formIdealInK, NumberFieldOrder.Hom.coe_mapInvertible,
      TauCeti.BinaryQuadraticForm.coe_invertibleFractionalIdeal,
      mem_mapFractionalIdeal_quadOrderHomTo_iff] at hy
    obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff _).mp
      (TauCeti.BinaryQuadraticForm.fractionalIdeal_le_one Q.1 D hQ.2.1 hy)
    refine (FractionalIdeal.mem_one_iff _).mpr ⟨⟨_, (quadOrderHomTo D hD).map_mem x.2⟩, ?_⟩
    have hx' : (x : quadModelField D) = (quadAlgEquiv D hD).symm y := hx
    change ((quadAlgEquiv D hD (x : quadModelField D)) : K) = y
    rw [hx', AlgEquiv.apply_symm_apply]
  obtain ⟨A, hAeq⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hIK_le
  have hAne : A ≠ ⊥ := by
    intro hbot
    rw [hbot, FractionalIdeal.coeIdeal_bot] at hAeq
    exact Units.ne_zero (formIdealInK D hD Q) hAeq.symm
  have ha_mem_A : (Q.1.a : O.toSubalgebra) ∈ A := by
    have ha_in_IK : (Q.1.a : K) ∈ ((formIdealInK D hD Q : O.invertibleProperFractionalIdeals) :
        fracIdealO D hD) := by
      rw [formIdealInK, NumberFieldOrder.Hom.coe_mapInvertible,
        TauCeti.BinaryQuadraticForm.coe_invertibleFractionalIdeal,
        mem_mapFractionalIdeal_quadOrderHomTo_iff]
      have ha_eq : (quadAlgEquiv D hD).symm (Q.1.a : K) = (Q.1.a : quadModelField D) :=
        (quadAlgEquiv D hD).symm_apply_eq.mpr (by simp)
      rw [ha_eq]
      exact TauCeti.BinaryQuadraticForm.a_mem_fractionalIdeal Q.1 D hQ.2.1
    rw [← hAeq, FractionalIdeal.mem_coeIdeal] at ha_in_IK
    obtain ⟨a', ha'A, ha'eq⟩ := ha_in_IK
    dsimp only [K] at ha'eq
    have heq : a' = (Q.1.a : O.toSubalgebra) := Subtype.ext (by exact ha'eq)
    exact heq ▸ ha'A
  have hAcop : A ⊔ Ideal.span {(N : O.toSubalgebra)} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h1 : (1 : O.toSubalgebra) = (u : O.toSubalgebra) * (Q.1.a : O.toSubalgebra) +
        (v : O.toSubalgebra) * (N : O.toSubalgebra) := by
      apply Subtype.ext
      have huvK : (u : K) * (Q.1.a : K) + (v : K) * (N : K) = 1 := by exact_mod_cast huv
      simpa using huvK.symm
    rw [h1]
    exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ ha_mem_A)
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self (N : O.toSubalgebra)))
  rw [formUnitIdeal]
  exact (orderIdealsPrimeTo O N).mul_mem ((orderIdealsPrimeTo O N).inv_mem hspan_mem)
    (mem_orderIdealsPrimeTo_of_integral hAne hAcop hAeq.symm)

end FormUnitIdeal

/-! ### Well-Definedness under `Γ₁(N)` -/

section WellDefined

private theorem gamma1_action_formRootInK {D : ℤ} (hD : IsNegDiscr D) {N : ℕ}
    (Q : ↥(definiteForms D N)) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma1 N) :
    let Q' : ↥(definiteForms D N) :=
      ⟨formRightAct Q.1 γ, formRightAct_mem_definiteForms_of_mem_gamma1 hD.lt_zero Q.2 hγ⟩
    ((γ 1 0 : ↥(imagQuadField D)) * formRootInK hD Q' + (γ 1 1 : ↥(imagQuadField D))) *
        formRootInK hD Q =
      (γ 0 0 : ↥(imagQuadField D)) * formRootInK hD Q' + (γ 0 1 : ↥(imagQuadField D)) := by
  intro Q'
  have hact := signedFormPoint_formRightAct hD.lt_zero
    ⟨Q.1, mem_signedDefiniteForms_iff.mpr (Or.inl Q.2)⟩ hγ
  rw [signedFormPoint_of_mem_definiteForms hD.lt_zero Q'.2,
    signedFormPoint_of_mem_definiteForms hD.lt_zero Q.2] at hact
  have hmoeb : γ • ofUpper (formRoot hD.lt_zero Q') = ofUpper (formRoot hD.lt_zero Q) := by
    rw [hact, ← mul_smul, mul_inv_cancel, one_smul]
  have hdenC : (γ 1 0 : ℂ) * (formRootInK hD Q' : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by
    have h := sl2z_denom_ne_zero γ (ofUpper (formRoot hD.lt_zero Q'))
    simpa [coe_ofUpper, coe_formRootInK] using h
  have hC : ((γ 0 0 : ℂ) * (formRootInK hD Q' : ℂ) + (γ 0 1 : ℂ)) /
      ((γ 1 0 : ℂ) * (formRootInK hD Q' : ℂ) + (γ 1 1 : ℂ)) = (formRootInK hD Q : ℂ) := by
    have h := congrArg Subtype.val hmoeb
    rwa [coe_sl2z_smul, coe_ofUpper, coe_ofUpper, ← coe_formRootInK hD Q',
      ← coe_formRootInK hD Q] at h
  apply Subtype.ext
  push_cast
  have hmul := (div_eq_iff hdenC).mp hC
  linear_combination -hmul

private theorem orderRayClassMk_formUnitIdeal_invariant {D : ℤ} (hD : IsNegDiscr D) {N : ℕ}
    (Q₁ Q₂ : ↥(definiteForms D N))
    (hrel : ∃ γ ∈ CongruenceSubgroup.Gamma1 N, Q₂.1 = formRightAct Q₁.1 γ) :
    orderRayClassMk (quadOrder D hD) N
        ⟨formUnitIdeal D hD Q₁, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q₁⟩ =
      orderRayClassMk (quadOrder D hD) N
        ⟨formUnitIdeal D hD Q₂, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q₂⟩ := by
  let _ : Fact (¬ IsSquare D) := fact_not_isSquare hD
  let O := quadOrder D hD
  let K := ↥(imagQuadField D)
  obtain ⟨γ, hγ, hQ₂⟩ := hrel
  let Q' : ↥(definiteForms D N) :=
    ⟨formRightAct Q₁.1 γ, formRightAct_mem_definiteForms_of_mem_gamma1 hD.lt_zero Q₁.2 hγ⟩
  have hQ2_eq : formUnitIdeal D hD Q₂ = formUnitIdeal D hD Q' := formUnitIdeal_val_eq hD hQ₂
  have hroot_eq := gamma1_action_formRootInK hD Q₁ hγ
  dsimp only at hroot_eq
  let p : ℤ := γ 0 0
  let q : ℤ := γ 0 1
  let r : ℤ := γ 1 0
  let s : ℤ := γ 1 1
  let μ : K := (r : K) * formRootInK hD Q' + (s : K)
  have hμdef : μ = (r : K) * formRootInK hD Q' + (s : K) := rfl
  have hμ0 : μ ≠ 0 := by
    intro h0
    have hC := congrArg (fun z : K ↦ (z : ℂ)) h0
    push_cast at hC
    have hden := sl2z_denom_ne_zero γ (ofUpper (formRoot hD.lt_zero Q'))
    rw [coe_ofUpper, ← coe_formRootInK hD Q'] at hden
    exact hden hC
  have hdetK : (p : K) * (s : K) - (q : K) * (r : K) = 1 := by
    exact_mod_cast Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one γ
  have hμω : μ * formRootInK hD Q₁ = (p : K) * formRootInK hD Q' + (q : K) := hroot_eq
  have hspan_eq : ((formUnitIdeal D hD Q' : O.invertibleProperFractionalIdeals) :
        fracIdealO D hD) =
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) μ *
        ((formUnitIdeal D hD Q₁ : O.invertibleProperFractionalIdeals) : fracIdealO D hD) := by
    ext z
    rw [mem_formUnitIdeal_iff, FractionalIdeal.mem_singleton_mul]
    constructor
    · rintro ⟨m, n, rfl⟩
      refine ⟨(m * s - n * r) • formRootInK hD Q₁ + (-m * q + n * p) • (1 : K),
        (mem_formUnitIdeal_iff hD Q₁ _).mpr ⟨_, _, rfl⟩, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_mul, mul_one]
      rw [mul_add, mul_left_comm μ, hμω, mul_comm μ, hμdef]
      push_cast
      linear_combination -((m : K) * formRootInK hD Q' + (n : K)) * hdetK
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨m, n, rfl⟩ := (mem_formUnitIdeal_iff hD Q₁ w).mp hw
      refine ⟨m * p + n * r, m * q + n * s, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, mul_one]
      linear_combination -(m : K) * hμω - (n : K) * hμdef
  let a' : ℤ := Q'.1.a
  have ha'0 : a' ≠ 0 := (mem_definiteForms_iff.mp Q'.2).2.2.1.ne'
  obtain ⟨u₀, v₀, huv₀⟩ :=
    Int.isCoprime_iff_gcd_eq_one.mpr (mem_definiteForms_iff.mp Q'.2).2.2.2
  obtain ⟨u, v, hu0, huv⟩ : ∃ u v : ℤ, u ≠ 0 ∧ u * a' + v * N = 1 := by
    by_cases hu0 : u₀ = 0
    · by_cases hN0 : N = 0
      · exfalso; simp [hu0, hN0] at huv₀
      · refine ⟨u₀ + N, v₀ - a', by omega, by linear_combination huv₀⟩
    · exact ⟨u₀, v₀, hu0, huv₀⟩
  have hmem_a'ω' : (a' : K) * formRootInK hD Q' ∈ O.toSubalgebra := by
    rw [← quadAlgEquiv_idealGenerator hD Q']
    refine (quadOrderHomTo D hD).map_mem ?_
    rw [TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra]
    exact TauCeti.BinaryQuadraticForm.idealGenerator_mem_order Q'.1 D
      (mem_definiteForms_iff.mp Q'.2).2.1
  let αK : K := (u : K) * ((r : K) * ((a' : K) * formRootInK hD Q') + ((s * a' : ℤ) : K))
  let βK : K := ((u * a' : ℤ) : K)
  have hα_eq : αK = βK * μ := by dsimp [αK, βK, μ]; push_cast; ring
  have hα_mem : αK ∈ O.toSubalgebra :=
    O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem u)
      (O.toSubalgebra.add_mem
        (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem r) hmem_a'ω')
        (O.toSubalgebra.intCast_mem (s * a')))
  have hβ_mem : βK ∈ O.toSubalgebra := O.toSubalgebra.intCast_mem (u * a')
  let αO : O.toSubalgebra := ⟨αK, hα_mem⟩
  let βO : O.toSubalgebra := ⟨βK, hβ_mem⟩
  have hβ0 : βO ≠ 0 := by
    intro h0
    have hK0 : ((u * a' : ℤ) : K) = ((0 : ℤ) : K) := by
      simpa [βO, βK] using congrArg Subtype.val h0
    exact mul_ne_zero hu0 ha'0 (Int.cast_injective hK0)
  have hα0 : αO ≠ 0 := by
    intro h0
    have hK0 : αK = 0 := congrArg Subtype.val h0
    rw [hα_eq, mul_eq_zero] at hK0
    exact hK0.elim (fun hKβ ↦ hβ0 (Subtype.ext hKβ)) hμ0
  rw [CongruenceSubgroup.Gamma1_mem] at hγ
  obtain ⟨-, hsmod, hrmod⟩ := hγ
  have hr_dvd : (N : ℤ) ∣ r := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hrmod
  have hs_dvd : (N : ℤ) ∣ s - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one]
    exact sub_eq_zero.mpr hsmod
  obtain ⟨r₁, hr₁⟩ := hr_dvd
  obtain ⟨s₁, hs₁⟩ := hs_dvd
  have hβ1 : βO - 1 ∈ Ideal.span {(N : O.toSubalgebra)} := by
    refine Ideal.mem_span_singleton.mpr ⟨(-v : O.toSubalgebra), Subtype.ext ?_⟩
    push_cast
    have huvK : (u : K) * (a' : K) - 1 = (N : K) * (-v : K) := by
      exact_mod_cast (by linear_combination huv : u * a' - 1 = (N : ℤ) * (-v))
    simpa [βO, βK] using huvK
  have hα1 : αO - 1 ∈ Ideal.span {(N : O.toSubalgebra)} := by
    let wO : O.toSubalgebra :=
      ⟨((u * r₁ : ℤ) : K) * ((a' : K) * formRootInK hD Q') + ((-v * s + s₁ : ℤ) : K),
        O.toSubalgebra.add_mem
          (O.toSubalgebra.mul_mem (O.toSubalgebra.intCast_mem (u * r₁)) hmem_a'ω')
          (O.toSubalgebra.intCast_mem (-v * s + s₁))⟩
    refine Ideal.mem_span_singleton.mpr ⟨wO, Subtype.ext ?_⟩
    push_cast
    have hrK : (r : K) = (N : K) * (r₁ : K) := by exact_mod_cast hr₁
    have hsK : (s : K) - 1 = (N : K) * (s₁ : K) := by exact_mod_cast hs₁
    have huvK : (u : K) * (a' : K) - 1 = -(v : K) * (N : K) := by
      exact_mod_cast (by linear_combination huv : u * a' - 1 = -v * (N : ℤ))
    dsimp [αO, αK, wO]
    push_cast
    linear_combination (u : K) * ((a' : K) * formRootInK hD Q') * hrK +
      (s : K) * huvK + hsK
  have hmul_eq : (((formUnitIdeal D hD Q' * (formUnitIdeal D hD Q₁)⁻¹ :
        O.invertibleProperFractionalIdeals) : fracIdealO D hD)) *
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (βO : K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (αO : K) := by
    rw [mul_comm (formUnitIdeal D hD Q'), Units.val_mul, mul_assoc, hspan_eq,
      mul_comm (FractionalIdeal.spanSingleton _ μ), mul_assoc,
      ← map_mul (FractionalIdeal.spanSingleton _),
      show μ * (βO : K) = (αO : K) by dsimp [αO, βO]; rw [mul_comm, ← hα_eq],
      ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have heq1 : orderRayClassMk O N
      ⟨formUnitIdeal D hD Q', formUnitIdeal_mem_orderIdealsPrimeTo D hD Q'⟩ =
      orderRayClassMk O N
      ⟨formUnitIdeal D hD Q₁, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q₁⟩ := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, orderRayClassMk_eq_one_iff]
    exact (mem_orderPrincipalOneSubgroup_iff_exists_div (O := O) (N := N)).mpr
      ⟨αO, βO, hα0, hβ0, hα1, hβ1, hmul_eq⟩
  exact heq1.symm.trans (congrArg (orderRayClassMk O N) (Subtype.ext hQ2_eq.symm))

end WellDefined

/-! ### Injectivity of `[Q] ↦ [ℤ ω_Q + ℤ]` -/

section Injectivity

private theorem formRootInK_linear_indep {D : ℤ} (hD : IsNegDiscr D) {N : ℕ}
    (Q : ↥(definiteForms D N)) {m n : ℤ}
    (h : m • formRootInK hD Q + n • (1 : ↥(imagQuadField D)) = 0) : m = 0 ∧ n = 0 := by
  simp only [zsmul_eq_mul, mul_one] at h
  have hC := congrArg (fun z : ↥(imagQuadField D) ↦ (z : ℂ)) h
  push_cast at hC
  rw [coe_formRootInK] at hC
  have him := congrArg Complex.im hC
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him
  have hmR : (m : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right (formRoot hD.lt_zero Q).im_pos.ne'
  have hm : m = 0 := by exact_mod_cast hmR
  subst hm
  have hre := congrArg Complex.re hC
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.intCast_re, Complex.zero_re] at hre
  exact ⟨rfl, by exact_mod_cast hre⟩

private theorem formClassToOrderRay_injective {D : ℤ} (hD : IsNegDiscr D) (N : ℕ)
    {Q₁ Q₂ : ↥(definiteForms D N)}
    (heq : orderRayClassMk (quadOrder D hD) N
        ⟨formUnitIdeal D hD Q₁, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q₁⟩ =
      orderRayClassMk (quadOrder D hD) N
        ⟨formUnitIdeal D hD Q₂, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q₂⟩) :
    ∃ γ ∈ CongruenceSubgroup.Gamma1 N, Q₂.1 = formRightAct Q₁.1 γ := by
  let _ : Fact (¬ IsSquare D) := fact_not_isSquare hD
  let O := quadOrder D hD
  let K := ↥(imagQuadField D)
  let I₁ := formUnitIdeal D hD Q₁
  let I₂ := formUnitIdeal D hD Q₂
  let J₁ : ↥(orderIdealsPrimeTo O N) := ⟨I₁, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q₁⟩
  let J₂ : ↥(orderIdealsPrimeTo O N) := ⟨I₂, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q₂⟩
  have hmemP1 : I₂ * I₁⁻¹ ∈ orderPrincipalOneSubgroup O N := by
    change ((J₂ * J₁⁻¹ : ↥(orderIdealsPrimeTo O N)) : O.invertibleProperFractionalIdeals) ∈
      orderPrincipalOneSubgroup O N
    rw [← orderRayClassMk_eq_one_iff (O := O) (N := N), map_mul, map_inv, heq, mul_inv_cancel]
  obtain ⟨α, β, hα0, hβ0, hα1, hβ1, hmul⟩ :=
    (mem_orderPrincipalOneSubgroup_iff_exists_div (O := O) (N := N)).mp hmemP1
  have hαK : (α : K) ≠ 0 := fun h ↦ hα0 (Subtype.ext h)
  have hβK : (β : K) ≠ 0 := fun h ↦ hβ0 (Subtype.ext h)
  have hI_eq : (I₂ : fracIdealO D hD) *
        FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (β : K) =
      (I₁ : fracIdealO D hD) *
        FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (α : K) := by
    calc
      (I₂ : fracIdealO D hD) * FractionalIdeal.spanSingleton _ (β : K)
          = (I₁ : fracIdealO D hD) * (((I₂ * I₁⁻¹ : O.invertibleProperFractionalIdeals) :
              fracIdealO D hD) * FractionalIdeal.spanSingleton _ (β : K)) := by
            rw [← mul_assoc (I₁ : fracIdealO D hD), mul_comm I₂ I₁⁻¹, Units.val_mul,
              ← mul_assoc (I₁ : fracIdealO D hD), ← Units.val_mul, mul_inv_cancel, Units.val_one,
              one_mul]
      _ = (I₁ : fracIdealO D hD) * FractionalIdeal.spanSingleton _ (α : K) := by rw [hmul]
  let l : K := (β : K) / (α : K)
  have hl0 : l ≠ 0 := div_ne_zero hβK hαK
  have hmul_mem₁ : ∀ z ∈ (I₂ : fracIdealO D hD), l * z ∈ (I₁ : fracIdealO D hD) := by
    intro z hz
    have hprod : (β : K) * z ∈ FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra)
          (α : K) * (I₁ : fracIdealO D hD) := by
      rw [mul_comm (FractionalIdeal.spanSingleton _ (α : K)), ← hI_eq, mul_comm (β : K) z]
      exact FractionalIdeal.mul_mem_mul hz (FractionalIdeal.mem_spanSingleton_self _ _)
    obtain ⟨w, hw, hwa⟩ := FractionalIdeal.mem_singleton_mul.mp hprod
    exact (show l * z = w by dsimp [l]; rw [div_mul_eq_mul_div, div_eq_iff hαK, hwa, mul_comm]) ▸ hw
  have hmul_mem₂ : ∀ z ∈ (I₁ : fracIdealO D hD), l⁻¹ * z ∈ (I₂ : fracIdealO D hD) := by
    intro z hz
    have hprod : (α : K) * z ∈ FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra)
          (β : K) * (I₂ : fracIdealO D hD) := by
      rw [mul_comm (FractionalIdeal.spanSingleton _ (β : K)), hI_eq, mul_comm (α : K) z]
      exact FractionalIdeal.mul_mem_mul hz (FractionalIdeal.mem_spanSingleton_self _ _)
    obtain ⟨w, hw, hwb⟩ := FractionalIdeal.mem_singleton_mul.mp hprod
    exact (show l⁻¹ * z = w by
      dsimp [l]; rw [inv_div, div_mul_eq_mul_div, div_eq_iff hβK, hwb, mul_comm]) ▸ hw
  obtain ⟨p, q, hpq⟩ := (mem_formUnitIdeal_iff hD Q₁ _).mp
    (hmul_mem₁ _ ((mem_formUnitIdeal_iff hD Q₂ (formRootInK hD Q₂)).mpr ⟨1, 0, by simp⟩))
  obtain ⟨r, s, hrs⟩ := (mem_formUnitIdeal_iff hD Q₁ _).mp
    (hmul_mem₁ _ ((mem_formUnitIdeal_iff hD Q₂ (1 : K)).mpr ⟨0, 1, by simp⟩))
  obtain ⟨p', q', hpq'⟩ := (mem_formUnitIdeal_iff hD Q₂ _).mp
    (hmul_mem₂ _ ((mem_formUnitIdeal_iff hD Q₁ (formRootInK hD Q₁)).mpr ⟨1, 0, by simp⟩))
  obtain ⟨r', s', hrs'⟩ := (mem_formUnitIdeal_iff hD Q₂ _).mp
    (hmul_mem₂ _ ((mem_formUnitIdeal_iff hD Q₁ (1 : K)).mpr ⟨0, 1, by simp⟩))
  have heq_ω : (p' * p + q' * r - 1) • formRootInK hD Q₁ +
      (p' * q + q' * s) • (1 : K) = 0 := by
    have h0 : formRootInK hD Q₁ = l * (l⁻¹ * formRootInK hD Q₁) := by
      rw [← mul_assoc, mul_inv_cancel₀ hl0, one_mul]
    rw [← hpq', mul_add, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm l (p' : K),
      mul_left_comm l (q' : K), ← hpq, ← hrs] at h0
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one, mul_one]
      at h0 ⊢
    linear_combination -h0
  have heq_1 : (r' * p + s' * r) • formRootInK hD Q₁ +
      (r' * q + s' * s - 1) • (1 : K) = 0 := by
    have h0 : (1 : K) = l * (l⁻¹ * 1) := by rw [← mul_assoc, mul_inv_cancel₀ hl0, one_mul]
    rw [← hrs', mul_add, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm l (r' : K),
      mul_left_comm l (s' : K), ← hpq, ← hrs] at h0
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_one, mul_one]
      at h0 ⊢
    linear_combination -h0
  obtain ⟨h11, h12⟩ := formRootInK_linear_indep hD Q₁ heq_ω
  obtain ⟨h21, h22⟩ := formRootInK_linear_indep hD Q₁ heq_1
  have hdet_mul : (p' * s' - q' * r') * (p * s - q * r) = 1 := by
    have h1 : p' * p + q' * r = 1 := by linarith
    have h4 : r' * q + s' * s = 1 := by linarith
    calc
      (p' * s' - q' * r') * (p * s - q * r)
          = (p' * p + q' * r) * (r' * q + s' * s) -
              (p' * q + q' * s) * (r' * p + s' * r) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [h1, h4, h12, h21]
      _ = 1 := by ring
  have hdet_pos : 0 < p * s - q * r := by
    let ω₁ : ℂ := (formRootInK hD Q₁ : ℂ)
    let ω₂ : ℂ := (formRootInK hD Q₂ : ℂ)
    let μC : ℂ := (r : ℂ) * ω₁ + (s : ℂ)
    have hμC_eq : μC = (l : ℂ) := by
      have h := congrArg (fun z : K ↦ (z : ℂ)) hrs
      simpa [μC, ω₁] using h
    have hμC0 : μC ≠ 0 := by rw [hμC_eq]; exact Subtype.coe_ne_coe.mpr hl0
    have hnormSq : 0 < Complex.normSq μC := Complex.normSq_pos.mpr hμC0
    have hmulC : μC * ω₂ = (p : ℂ) * ω₁ + (q : ℂ) := by
      rw [hμC_eq]
      have h := congrArg (fun z : ↥(imagQuadField D) ↦ (z : ℂ)) hpq
      simp only [IntermediateField.coe_add, IntermediateField.coe_mul, zsmul_eq_mul, mul_one,
        SubringClass.coe_intCast] at h
      exact h.symm
    have hdivC : ω₂ = ((p : ℂ) * ω₁ + (q : ℂ)) / μC :=
      (eq_div_iff hμC0).mpr (by rw [mul_comm]; exact hmulC)
    have him2 : ω₂.im = ((p * s - q * r : ℤ) : ℝ) * ω₁.im / Complex.normSq μC := by
      rw [hdivC, Complex.div_im, ← sub_div]
      have hnum : ((p : ℂ) * ω₁ + (q : ℂ)).im * μC.re -
          ((p : ℂ) * ω₁ + (q : ℂ)).re * μC.im = ((p * s - q * r : ℤ) : ℝ) * ω₁.im := by
        simp only [μC, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero]
        push_cast; ring
      rw [hnum]
    have hω₁_pos : 0 < ω₁.im := by
      simpa [ω₁, coe_formRootInK] using (formRoot hD.lt_zero Q₁).im_pos
    have hω₂_pos : 0 < ω₂.im := by
      simpa [ω₂, coe_formRootInK] using (formRoot hD.lt_zero Q₂).im_pos
    have hposR : (0 : ℝ) < ((p * s - q * r : ℤ) : ℝ) := by
      nlinarith [div_mul_cancel₀ (((p * s - q * r : ℤ) : ℝ) * ω₁.im) hnormSq.ne']
    exact_mod_cast hposR
  have hdet : p * s - q * r = 1 := Int.eq_one_of_mul_eq_one_left (by omega) hdet_mul
  let γ₀ : SL(2, ℤ) := ⟨!![p, q; r, s], by rw [Matrix.det_fin_two_of]; exact hdet⟩
  have hQ_smul : Q₂.1 = formRightAct Q₁.1 γ₀⁻¹ := by
    have hD0 := hD.lt_zero
    let _ : NeZero (-D).natAbs := ⟨by omega⟩
    let f₁ : BinaryQuadraticForm.posDef (-D).natAbs :=
      ⟨Q₁.1, BinaryQuadraticForm.mem_posDef.mpr
        ⟨by have := (mem_definiteForms_iff.mp Q₁.2).2.1; omega,
          (mem_definiteForms_iff.mp Q₁.2).2.2.1⟩⟩
    let f₂ : BinaryQuadraticForm.posDef (-D).natAbs :=
      ⟨Q₂.1, BinaryQuadraticForm.mem_posDef.mpr
        ⟨by have := (mem_definiteForms_iff.mp Q₂.2).2.1; omega,
          (mem_definiteForms_iff.mp Q₂.2).2.2.1⟩⟩
    have hf_coe : ∀ (Q' : ↥(definiteForms D N))
        (hpos : Q'.1 ∈ BinaryQuadraticForm.posDef (-D).natAbs),
        (BinaryQuadraticForm.root (D := (-D).natAbs) ⟨Q'.1, hpos⟩ : ℂ) =
          (formRoot hD0 Q' : ℂ) := by
      intro Q' hpos
      have hsqrt : sqrtDiscr D = (Real.sqrt (-D : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [BinaryQuadraticForm.coe_root, coe_formRoot, hsqrt]
      have hnZ : ((-D).natAbs : ℤ) = -D := Int.natAbs_of_nonneg (by omega)
      have hnR : (((-D).natAbs : ℕ) : ℝ) = -(D : ℝ) := by
        rw [← Int.cast_natCast, hnZ, Int.cast_neg]
      rw [hnR]
    have hroot_eq : BinaryQuadraticForm.root (γ₀ • f₁) = BinaryQuadraticForm.root f₂ := by
      apply UpperHalfPlane.ext
      rw [BinaryQuadraticForm.root_smul, UpperHalfPlane.coe_specialLinearGroup_apply,
        hf_coe Q₁ _, hf_coe Q₂ _, ← coe_formRootInK hD Q₁, ← coe_formRootInK hD Q₂]
      simp only [eq_intCast, Complex.ofReal_intCast]
      have hμK_eq : (r : K) * formRootInK hD Q₁ + (s : K) = l := by
        simpa [zsmul_eq_mul] using hrs
      have hμK : ((r : K) * formRootInK hD Q₁ + (s : K)) ≠ 0 := hμK_eq.symm ▸ hl0
      have hdivK : ((p : K) * formRootInK hD Q₁ + (q : K)) /
          ((r : K) * formRootInK hD Q₁ + (s : K)) = formRootInK hD Q₂ := by
        have hpqK : (p : K) * formRootInK hD Q₁ + (q : K) = l * formRootInK hD Q₂ := by
          simpa [zsmul_eq_mul] using hpq
        rw [div_eq_iff hμK, hpqK, hμK_eq, mul_comm]
      have h00 : (γ₀ 0 0 : ℂ) = p := rfl
      have h01 : (γ₀ 0 1 : ℂ) = q := rfl
      have h10 : (γ₀ 1 0 : ℂ) = r := rfl
      have h11 : (γ₀ 1 1 : ℂ) = s := rfl
      rw [h00, h01, h10, h11]
      have hdivC := congrArg (fun z : ↥(imagQuadField D) ↦ (z : ℂ)) hdivK
      rw [IntermediateField.coe_div, IntermediateField.coe_add, IntermediateField.coe_add,
        IntermediateField.coe_mul, IntermediateField.coe_mul] at hdivC
      exact hdivC
    have hval := congrArg Subtype.val (BinaryQuadraticForm.root_injective hroot_eq)
    change γ₀ • Q₁.1 = Q₂.1 at hval
    rw [formRightAct_def, inv_inv]
    exact hval.symm
  let a : ℤ := Q₁.1.a
  let b : ℤ := Q₁.1.b
  have hQ₁_disc := (mem_definiteForms_iff.mp Q₁.2).2.1
  let α₀ := (quadOrderHomFrom D hD).toOrderHom α
  let β₀ := (quadOrderHomFrom D hD).toOrderHom β
  have hα₀1 : α₀ - 1 ∈ Ideal.span {(N : (quadModelOrder D hD).toSubalgebra)} := by
    simpa [Ideal.map_span] using Ideal.mem_map_of_mem (quadOrderHomFrom D hD).toOrderHom hα1
  have hβ₀1 : β₀ - 1 ∈ Ideal.span {(N : (quadModelOrder D hD).toSubalgebra)} := by
    simpa [Ideal.map_span] using Ideal.mem_map_of_mem (quadOrderHomFrom D hD).toOrderHom hβ1
  obtain ⟨α₁, hα₁⟩ := Ideal.mem_span_singleton.mp hα₀1
  obtain ⟨β₁, hβ₁⟩ := Ideal.mem_span_singleton.mp hβ₀1
  have hrelK : (a : K) * (β : K) =
      (α : K) * (r • ((a : K) * formRootInK hD Q₁) + (s * a : ℤ) • (1 : K)) := by
    have hl : (β : K) = (α : K) * l := by dsimp [l]; rw [mul_div_cancel₀ _ hαK]
    have hrs' : l = (r : K) * formRootInK hD Q₁ + (s : K) := by
      simpa [zsmul_eq_mul] using hrs.symm
    rw [hl, hrs']
    simp only [zsmul_eq_mul, Int.cast_mul, mul_one]
    ring
  have hrel_alg := congrArg (quadAlgEquiv D hD).symm hrelK
  have hgen_symm : (quadAlgEquiv D hD).symm ((a : K) * formRootInK hD Q₁) =
      Q₁.1.idealGenerator D := by
    rw [← quadAlgEquiv_idealGenerator hD Q₁, AlgEquiv.symm_apply_apply]
  have hα₀_coe : (α₀ : quadModelField D) = (quadAlgEquiv D hD).symm (α : K) :=
    (quadOrderHomFrom D hD).toOrderHom_apply α
  have hβ₀_coe : (β₀ : quadModelField D) = (quadAlgEquiv D hD).symm (β : K) :=
    (quadOrderHomFrom D hD).toOrderHom_apply β
  rw [map_mul, map_mul, map_add, map_zsmul, map_zsmul, map_intCast, map_one, hgen_symm,
    ← hα₀_coe, ← hβ₀_coe] at hrel_alg
  let w : (quadModelOrder D hD).toSubalgebra :=
    (a : _) * β₁ - α₁ * ⟨r • Q₁.1.idealGenerator D + (s * a : ℤ) • 1, by
      rw [TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra]
      exact (TauCeti.QuadraticOrder.toSubalgebra D _).add_mem
        (zsmul_mem (TauCeti.BinaryQuadraticForm.idealGenerator_mem_order Q₁.1 D hQ₁_disc) r)
        (zsmul_mem ((TauCeti.QuadraticOrder.toSubalgebra D _).one_mem) (s * a))⟩
  have hw_eq : (r • Q₁.1.idealGenerator D + (s * a - a : ℤ) • (1 : quadModelField D)) =
      (N : ℤ) • (w : quadModelField D) := by
    have hα_sub : (α₀ : quadModelField D) =
        1 + (N : quadModelField D) * (α₁ : quadModelField D) := by
      have h := congrArg Subtype.val hα₁; push_cast at h; linear_combination h
    have hβ_sub : (β₀ : quadModelField D) =
        1 + (N : quadModelField D) * (β₁ : quadModelField D) := by
      have h := congrArg Subtype.val hβ₁; push_cast at h; linear_combination h
    change _ = (N : ℤ) • ((a : quadModelField D) * (β₁ : _) -
      (α₁ : _) * (r • Q₁.1.idealGenerator D + (s * a : ℤ) • 1))
    rw [hα_sub, hβ_sub] at hrel_alg
    simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, mul_one] at hrel_alg ⊢
    linear_combination -hrel_alg
  have hw_mem : (w : quadModelField D) ∈
      TauCeti.QuadraticOrder.toSubalgebra D (isNegDiscr_iff.mp hD).2 := by
    rw [← TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra]; exact w.2
  obtain ⟨u₀, v₀, hwuv⟩ := (TauCeti.QuadraticOrder.mem_toSubalgebra_iff D _ _).mp hw_mem
  rw [TauCeti.BinaryQuadraticForm.generator_eq_idealGenerator_add Q₁.1 D hQ₁_disc] at hwuv
  rw [hwuv] at hw_eq
  simp only [zsmul_eq_mul] at hw_eq
  have him_r := congrArg QuadraticAlgebra.im hw_eq
  simp only [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast,
    QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_one, QuadraticAlgebra.re_one,
    TauCeti.BinaryQuadraticForm.idealGenerator_im, zero_mul, add_zero, mul_zero] at him_r
  have hr_eq : r = N * v₀ := by
    apply Int.cast_injective (α := ℚ); push_cast; linear_combination 2 * him_r
  have hre_s := congrArg QuadraticAlgebra.re hw_eq
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, TauCeti.BinaryQuadraticForm.idealGenerator_re,
    TauCeti.BinaryQuadraticForm.idealGenerator_im, zero_mul, mul_one, mul_zero, add_zero] at hre_s
  have hs_eq : s * a - a = (N : ℤ) * (u₀ + v₀ * ((D + b) / 2)) := by
    apply Int.cast_injective (α := ℚ); push_cast at hre_s ⊢
    have hrQ : (r : ℚ) = (N : ℚ) * (v₀ : ℚ) := by exact_mod_cast hr_eq
    linear_combination hre_s + (b : ℚ) / 2 * hrQ
  have hr_dvd : (N : ℤ) ∣ r := ⟨v₀, hr_eq⟩
  have hs_dvd : (N : ℤ) ∣ s - 1 := by
    have hcop := (Int.isCoprime_iff_gcd_eq_one.mpr (mem_definiteForms_iff.mp Q₁.2).2.2.2).symm
    exact hcop.dvd_of_dvd_mul_left ⟨u₀ + v₀ * ((D + b) / 2), by linear_combination hs_eq⟩
  have hs_mod : (s : ZMod N) = 1 := by
    have h0 : ((s - 1 : ℤ) : ZMod N) = 0 := by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hs_dvd
    simpa [sub_eq_zero] using h0
  have hr_mod : (r : ZMod N) = 0 := by rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hr_dvd
  have hp_mod : (p : ZMod N) = 1 := by
    have hdetZ := congrArg (Int.cast : ℤ → ZMod N) hdet
    simpa [hs_mod, hr_mod] using hdetZ
  have h00 : γ₀⁻¹ 0 0 = s := by rw [Matrix.SpecialLinearGroup.inv_apply_zero_zero]; rfl
  have h11 : γ₀⁻¹ 1 1 = p := by rw [Matrix.SpecialLinearGroup.inv_apply_one_one]; rfl
  have h10 : γ₀⁻¹ 1 0 = -r := by rw [Matrix.SpecialLinearGroup.inv_apply_one_zero]; rfl
  refine ⟨γ₀⁻¹, ?_, hQ_smul⟩
  rw [CongruenceSubgroup.Gamma1_mem]
  refine ⟨?_, ?_, ?_⟩
  · rw [h00]; exact hs_mod
  · rw [h11]; exact hp_mod
  · rw [h10, Int.cast_neg, hr_mod, neg_zero]

end Injectivity

/-! ### Surjectivity of `[Q] ↦ [ℤ ω_Q + ℤ]` -/

section Surjectivity

private theorem coprime_shifted_pair {D : ℤ} (hD : IsNegDiscr D) [Fact (¬ IsSquare D)]
    {N : ℕ} [NeZero N] {Q₀ : BinaryQuadraticForm ℤ} {rZ m₀ n₀ : ℤ}
    {z₀ w₀ : quadModelField D}
    (hw₀_mem : w₀ ∈ (quadModelOrder D hD).toSubalgebra)
    (hrZ_gen_mem : (rZ : quadModelField D) * Q₀.idealGenerator D ∈
      (quadModelOrder D hD).toSubalgebra)
    (hz₀_eq : m₀ • ((rZ * Q₀.a : ℤ) : quadModelField D) +
        n₀ • ((rZ : quadModelField D) * Q₀.idealGenerator D) = z₀)
    (hzw_eq : z₀ + (N : quadModelField D) * w₀ = 1) :
    let m : ℤ := if m₀ = 0 then (N : ℤ) else m₀
    let l : ℕ := ∏ p ∈ m.natAbs.primeFactors.filter (fun p ↦ ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ n₀), p
    Int.gcd m (n₀ + (N : ℤ) * (l : ℤ)) = 1 := by
  intro m l
  let n : ℤ := n₀ + (N : ℤ) * (l : ℤ)
  have hm0 : m ≠ 0 := by
    dsimp [m]; split_ifs with h <;> [exact Nat.cast_ne_zero.mpr (NeZero.ne N); exact h]
  by_contra hne1
  have hgcd_ne0 : Int.gcd m n ≠ 0 := fun h0 ↦ hm0 (Int.gcd_eq_zero_iff.mp h0).1
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
  have hpm : p ∣ m.natAbs := Nat.dvd_trans hpd (Nat.gcd_dvd_left m.natAbs n.natAbs)
  have hpn : p ∣ n.natAbs := Nat.dvd_trans hpd (Nat.gcd_dvd_right m.natAbs n.natAbs)
  have hpmZ : (p : ℤ) ∣ m := Int.natCast_dvd.mpr hpm
  have hpnZ : (p : ℤ) ∣ n := Int.natCast_dvd.mpr hpn
  by_cases hpN : p ∣ N
  · have hpN_Z : (p : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.mpr hpN
    have hpn₀ : (p : ℤ) ∣ n₀ := by
      have hsub : n₀ = n - (N : ℤ) * (l : ℤ) := by dsimp [n]; ring
      rw [hsub]
      exact dvd_sub hpnZ (dvd_mul_of_dvd_left hpN_Z _)
    have hpm₀ : (p : ℤ) ∣ m₀ := by
      dsimp [m] at hpmZ; split_ifs at hpmZ with h <;> [simp [h]; exact hpmZ]
    obtain ⟨m₀', hm₀'⟩ := hpm₀
    obtain ⟨n₀', hn₀'⟩ := hpn₀
    obtain ⟨N', hN'⟩ := hpN_Z
    let w₁ : (quadModelOrder D hD).toSubalgebra :=
      ⟨m₀' • ((rZ * Q₀.a : ℤ) : quadModelField D) +
          n₀' • ((rZ : quadModelField D) * Q₀.idealGenerator D) + (N' : quadModelField D) * w₀,
        (quadModelOrder D hD).toSubalgebra.add_mem
          ((quadModelOrder D hD).toSubalgebra.add_mem
            (zsmul_mem ((quadModelOrder D hD).toSubalgebra.intCast_mem _) m₀')
            (zsmul_mem hrZ_gen_mem n₀'))
          ((quadModelOrder D hD).toSubalgebra.mul_mem
            ((quadModelOrder D hD).toSubalgebra.intCast_mem _) hw₀_mem)⟩
    have h1p : (1 : quadModelField D) = (p : ℤ) • (w₁ : quadModelField D) := by
      have hNQ : (N : quadModelField D) = (p : quadModelField D) * (N' : quadModelField D) := by
        exact_mod_cast hN'
      rw [← hzw_eq, ← hz₀_eq, hm₀', hn₀', hNQ]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, w₁]
      ring
    have hw₁_mem : (w₁ : quadModelField D) ∈
        TauCeti.QuadraticOrder.toSubalgebra D (isNegDiscr_iff.mp hD).2 := by
      rw [← TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra]; exact w₁.2
    obtain ⟨a₁, b₁, hw₁_ab⟩ := (TauCeti.QuadraticOrder.mem_toSubalgebra_iff D _ _).mp hw₁_mem
    rw [hw₁_ab] at h1p
    simp only [zsmul_eq_mul, mul_one] at h1p
    have him := congrArg QuadraticAlgebra.im h1p
    simp only [QuadraticAlgebra.im_one, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_add,
      QuadraticAlgebra.im_intCast, QuadraticAlgebra.re_intCast, zero_mul, add_zero,
      TauCeti.QuadraticOrder.generator_im] at him
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hb₁0 : b₁ = 0 := by
      have hb₁Q : (b₁ : ℚ) = 0 := by
        have : (p : ℚ) * (b₁ : ℚ) * (1 / 2 : ℚ) = 0 := by linear_combination -him
        exact (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by norm_num))).resolve_left hp0
      exact_mod_cast hb₁Q
    have hre := congrArg QuadraticAlgebra.re h1p
    simp only [hb₁0, Int.cast_zero, zero_mul, add_zero, QuadraticAlgebra.re_one,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
      mul_zero] at hre
    have ha₁_eq : (p : ℤ) * a₁ = 1 := by exact_mod_cast hre.symm
    have hp2 := hp.two_le
    rcases Int.eq_one_or_neg_one_of_mul_eq_one ha₁_eq with h | h <;> omega
  · have hp_mem_pf : p ∈ m.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpm, Int.natAbs_ne_zero.mpr hm0⟩
    by_cases hpn₀ : (p : ℤ) ∣ n₀
    · have hpNl : (p : ℤ) ∣ (N : ℤ) * (l : ℤ) := by
        have hsub : (N : ℤ) * (l : ℤ) = n - n₀ := by dsimp [n]; ring
        rw [hsub]; exact dvd_sub hpnZ hpn₀
      have hpl_nat : p ∣ l :=
        (hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp hpNl)).resolve_left hpN
      obtain ⟨q, hqf, hpq⟩ := (Nat.prime_iff.mp hp).exists_mem_finset_dvd hpl_nat
      have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqf).1
      have hq_not := (Finset.mem_filter.mp hqf).2.2
      exact hq_not ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq ▸ hpn₀)
    · have hp_filt : p ∈ m.natAbs.primeFactors.filter (fun q ↦ ¬ q ∣ N ∧ ¬ (q : ℤ) ∣ n₀) :=
        Finset.mem_filter.mpr ⟨hp_mem_pf, hpN, hpn₀⟩
      have hpNl : (p : ℤ) ∣ (N : ℤ) * (l : ℤ) :=
        dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _ hp_filt)) _
      have hpn₀' : (p : ℤ) ∣ n₀ := by
        have hsub : n₀ = n - (N : ℤ) * (l : ℤ) := by dsimp [n]; ring
        rw [hsub]; exact dvd_sub hpnZ hpNl
      exact hpn₀ hpn₀'

private theorem norm_one_add_mul_order (D : ℤ) (hD_mod : D % 4 = 0 ∨ D % 4 = 1) (N : ℕ)
    (u₂ v₂ : ℤ) :
    let k : ℤ := 2 * u₂ + (N : ℤ) * u₂ ^ 2 + D * v₂ + D * (N : ℤ) * u₂ * v₂ +
      ((D ^ 2 - D) / 4) * (N : ℤ) * v₂ ^ 2
    QuadraticAlgebra.norm (1 + (N : quadModelField D) *
        (u₂ • (1 : quadModelField D) + v₂ • TauCeti.QuadraticOrder.generator D)) =
      ((1 + (N : ℤ) * k : ℤ) : ℚ) := by
  intro k
  have hD4_div : (4 : ℤ) ∣ D ^ 2 - D := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, pow_two, Int.mul_emod]
    rcases hD_mod with h0 | h1
    · simp [h0]
    · simp [h1]
  have hD4_eq : (4 : ℚ) * (((D ^ 2 - D) / 4 : ℤ) : ℚ) = (D : ℚ) ^ 2 - (D : ℚ) := by
    exact_mod_cast Int.mul_ediv_cancel' hD4_div
  have hα_expr : 1 + (N : quadModelField D) *
      (u₂ • (1 : quadModelField D) + v₂ • TauCeti.QuadraticOrder.generator D) =
      (1 + (N : ℤ) * u₂ : ℤ) • (1 : quadModelField D) +
        ((N : ℤ) * v₂ : ℤ) • TauCeti.QuadraticOrder.generator D := by
    simp only [zsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one]; ring
  rw [hα_expr, QuadraticAlgebra.norm_def]
  simp only [zsmul_eq_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
    QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_intCast,
    QuadraticAlgebra.im_intCast, TauCeti.QuadraticOrder.generator_re,
    TauCeti.QuadraticOrder.generator_im, mul_one, mul_zero, add_zero, zero_mul]
  dsimp only [k]
  push_cast
  linear_combination -(((N : ℚ) ^ 2 * (v₂ : ℚ) ^ 2) / 4) * hD4_eq

private theorem orderRayClassMk_formUnitIdeal_eq_of_span_mul {D : ℤ} (hD : IsNegDiscr D)
    [Fact (¬ IsSquare D)] {N : ℕ} (C_K : ↥(orderIdealsPrimeTo (quadOrder D hD) N))
    (Q : ↥(definiteForms D N)) {α : quadModelField D} (hα0 : α ≠ 0)
    (hα_Oalg : α ∈ (quadModelOrder D hD).toSubalgebra)
    {w₂ : (quadModelOrder D hD).toSubalgebra}
    (hα_sub_1 : α - 1 = (N : quadModelField D) * (w₂ : quadModelField D))
    (hQ_C : FractionalIdeal.spanSingleton (nonZeroDivisors (quadModelOrder D hD).toSubalgebra) α *
        Q.1.fractionalIdeal D (mem_definiteForms_iff.mp Q.2).2.1 =
      FractionalIdeal.spanSingleton (nonZeroDivisors (quadModelOrder D hD).toSubalgebra)
        (Q.1.a : quadModelField D) *
        (quadOrderHomFrom D hD).mapFractionalIdeal
          (C_K : (quadOrder D hD).invertibleProperFractionalIdeals)) :
    orderRayClassMk (quadOrder D hD) N
        ⟨formUnitIdeal D hD Q, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q⟩ =
      orderRayClassMk (quadOrder D hD) N C_K := by
  let O := quadOrder D hD
  let K := ↥(imagQuadField D)
  let C_Ki : O.invertibleProperFractionalIdeals := C_K
  have hmap_C : (quadOrderHomTo D hD).mapFractionalIdeal
      ((quadOrderHomFrom D hD).mapFractionalIdeal (C_Ki : fracIdealO D hD)) =
      (C_Ki : fracIdealO D hD) := by
    rw [← RingHom.comp_apply, ← NumberFieldOrder.Hom.mapFractionalIdeal_comp,
      quadOrderHomTo_comp_from, NumberFieldOrder.Hom.mapFractionalIdeal_id, RingHom.id_apply]
  have hmap_eq := congrArg (quadOrderHomTo D hD).mapFractionalIdeal hQ_C
  rw [map_mul, map_mul, NumberFieldOrder.Hom.mapFractionalIdeal_spanSingleton,
    NumberFieldOrder.Hom.mapFractionalIdeal_spanSingleton, hmap_C] at hmap_eq
  have hmap_Qa : (quadOrderHomTo D hD) (Q.1.a : quadModelField D) = (Q.1.a : K) := by simp
  rw [hmap_Qa] at hmap_eq
  have hQa0 : (Q.1.a : K) ≠ 0 := Int.cast_ne_zero.mpr (mem_definiteForms_iff.mp Q.2).2.2.1.ne'
  have hα_hom : (quadOrderHomTo D hD).fieldHom α = quadAlgEquiv D hD α := rfl
  have hunit_mul : ((formUnitIdeal D hD Q : O.invertibleProperFractionalIdeals) : fracIdealO D hD) *
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (quadAlgEquiv D hD α) =
      (C_Ki : fracIdealO D hD) := by
    rw [coe_formUnitIdeal D hD Q, mul_assoc,
      mul_comm _ (FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra)
        (quadAlgEquiv D hD α)),
      ← hα_hom, hmap_eq, ← mul_assoc,
      ← map_mul (FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra)),
      inv_mul_cancel₀ hQa0, map_one, one_mul]
  let βO : O.toSubalgebra := ⟨quadAlgEquiv D hD α, (quadOrderHomTo D hD).map_mem hα_Oalg⟩
  have hβO0 : βO ≠ 0 := fun h0 ↦
    hα0 ((quadAlgEquiv D hD).map_eq_zero_iff.mp (congrArg Subtype.val h0))
  have hβO1 : βO - 1 ∈ Ideal.span {(N : O.toSubalgebra)} := by
    let w₂K : O.toSubalgebra :=
      ⟨quadAlgEquiv D hD (w₂ : quadModelField D), (quadOrderHomTo D hD).map_mem w₂.2⟩
    refine Ideal.mem_span_singleton.mpr ⟨w₂K, Subtype.ext ?_⟩
    have h := congrArg (quadAlgEquiv D hD) hα_sub_1
    rw [map_sub, map_one, map_mul, map_natCast] at h
    push_cast
    exact h
  have hβ_eq : (βO : K) = quadAlgEquiv D hD α := rfl
  have hmul_P1 : (((formUnitIdeal D hD Q * C_Ki⁻¹ :
        O.invertibleProperFractionalIdeals) : fracIdealO D hD)) *
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra) (βO : K) =
      FractionalIdeal.spanSingleton (nonZeroDivisors O.toSubalgebra)
        ((1 : O.toSubalgebra) : K) := by
    rw [mul_comm (formUnitIdeal D hD Q), Units.val_mul, mul_assoc, hβ_eq, hunit_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, OneMemClass.coe_one, map_one]
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, orderRayClassMk_eq_one_iff]
  exact (mem_orderPrincipalOneSubgroup_iff_exists_div (O := O) (N := N)).mpr
    ⟨1, βO, one_ne_zero, hβO0, by rw [sub_self]; exact Ideal.zero_mem _, hβO1, hmul_P1⟩

private theorem exists_form_unitIdeal_eq_of_ideal {D : ℤ} (hD : IsNegDiscr D)
    [Fact (¬ IsSquare D)] {N : ℕ} [NeZero N]
    (C_K : ↥(orderIdealsPrimeTo (quadOrder D hD) N))
    (hCK_le_one : ((C_K : (quadOrder D hD).invertibleProperFractionalIdeals) :
      fracIdealO D hD) ≤ 1)
    {j_O w_O : (quadOrder D hD).toSubalgebra}
    (hj_mem : (j_O : ↥(imagQuadField D)) ∈
      ((C_K : (quadOrder D hD).invertibleProperFractionalIdeals) : fracIdealO D hD))
    (hjw : (j_O : ↥(imagQuadField D)) +
      (N : ↥(imagQuadField D)) * (w_O : ↥(imagQuadField D)) = 1) :
    ∃ Q : ↥(definiteForms D N),
      orderRayClassMk (quadOrder D hD) N
          ⟨formUnitIdeal D hD Q, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q⟩ =
        orderRayClassMk (quadOrder D hD) N C_K := by
  let C : FractionalIdeal (nonZeroDivisors (quadModelOrder D hD).toSubalgebra) (quadModelField D) :=
    (quadOrderHomFrom D hD).mapFractionalIdeal
      (C_K : (quadOrder D hD).invertibleProperFractionalIdeals)
  have hC_unit : IsUnit C := by
    rw [show C = ((quadOrderHomFrom D hD).mapInvertible
        (C_K : (quadOrder D hD).invertibleProperFractionalIdeals) :
        (quadModelOrder D hD).invertibleProperFractionalIdeals) from
      (NumberFieldOrder.Hom.coe_mapInvertible _ _).symm]
    exact Units.isUnit _
  have hC_prop := (quadModelOrder D hD).isProperFractionalIdeal_of_isUnit hC_unit
  have hC_le_one : C ≤ 1 := by
    intro z hz
    rw [mem_mapFractionalIdeal_quadOrderHomFrom_iff] at hz
    obtain ⟨w, hw⟩ := (FractionalIdeal.mem_one_iff _).mp (hCK_le_one hz)
    refine (FractionalIdeal.mem_one_iff _).mpr ⟨⟨_, (quadOrderHomFrom D hD).map_mem w.2⟩, ?_⟩
    exact (quadAlgEquiv D hD).symm_apply_eq.mpr hw
  let z₀ : quadModelField D := (quadAlgEquiv D hD).symm (j_O : ↥(imagQuadField D))
  let w₀ : quadModelField D := (quadAlgEquiv D hD).symm (w_O : ↥(imagQuadField D))
  have hz₀_mem : z₀ ∈ C := by
    rw [mem_mapFractionalIdeal_quadOrderHomFrom_iff, AlgEquiv.apply_symm_apply]; exact hj_mem
  have hw₀_mem : w₀ ∈ (quadModelOrder D hD).toSubalgebra := (quadOrderHomFrom D hD).map_mem w_O.2
  have hzw_eq : z₀ + (N : quadModelField D) * w₀ = 1 := by
    simpa [z₀, w₀] using congrArg (quadAlgEquiv D hD).symm hjw
  obtain ⟨Q₀, hQ₀D, hQ₀prim, hQ₀a, r₀, hr₀pos, hCeq⟩ :=
    TauCeti.BinaryQuadraticForm.exists_pos_primitive_form_fractionalIdeal_eq D
      (isNegDiscr_iff.mp hD).2 C hC_prop
  have hr₀_gen_mem : (r₀ : quadModelField D) * Q₀.idealGenerator D ∈
      (quadModelOrder D hD).toSubalgebra := by
    have hgen_in_C : (r₀ : quadModelField D) * Q₀.idealGenerator D ∈ C := by
      rw [hCeq]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _)
        (TauCeti.BinaryQuadraticForm.idealGenerator_mem_fractionalIdeal Q₀ D hQ₀D)
    obtain ⟨w, hw⟩ := (FractionalIdeal.mem_one_iff _).mp (hC_le_one hgen_in_C)
    exact hw ▸ w.2
  rw [TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra] at hr₀_gen_mem
  obtain ⟨a₀, rZ, hrZ_eq⟩ := (TauCeti.QuadraticOrder.mem_toSubalgebra_iff D _ _).mp hr₀_gen_mem
  have hr₀_eq_rZ : r₀ = (rZ : ℚ) := by
    rw [← Rat.smul_def] at hrZ_eq
    have him := congrArg QuadraticAlgebra.im hrZ_eq
    simp only [QuadraticAlgebra.im_smul, TauCeti.BinaryQuadraticForm.idealGenerator_im,
      QuadraticAlgebra.im_add, zsmul_eq_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_intCast,
      QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_one, mul_zero, add_zero, zero_mul,
      TauCeti.QuadraticOrder.generator_im, smul_eq_mul] at him
    linarith
  have hrZ_pos : 0 < rZ := by exact_mod_cast hr₀_eq_rZ ▸ hr₀pos
  have hrZ_gen_mem : (rZ : quadModelField D) * Q₀.idealGenerator D ∈
      (quadModelOrder D hD).toSubalgebra := by
    rw [TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra]; simpa [hr₀_eq_rZ] using hr₀_gen_mem
  obtain ⟨m₀, n₀, hz₀_eq⟩ : ∃ m' n' : ℤ, m' • ((rZ * Q₀.a : ℤ) : quadModelField D) +
      n' • ((rZ : quadModelField D) * Q₀.idealGenerator D) = z₀ := by
    obtain ⟨w, hw, hweq⟩ := FractionalIdeal.mem_singleton_mul.mp (hCeq ▸ hz₀_mem)
    obtain ⟨m', n', rfl⟩ := (TauCeti.BinaryQuadraticForm.mem_fractionalIdeal_iff Q₀ D hQ₀D w).mp hw
    refine ⟨m', n', ?_⟩
    rw [hweq, hr₀_eq_rZ, Rat.cast_intCast]; simp only [zsmul_eq_mul, Int.cast_mul]; ring
  let m : ℤ := if m₀ = 0 then (N : ℤ) else m₀
  have hm0 : m ≠ 0 := by
    dsimp [m]; split_ifs with h <;> [exact Nat.cast_ne_zero.mpr (NeZero.ne N); exact h]
  let l : ℕ := ∏ p ∈ m.natAbs.primeFactors.filter (fun p ↦ ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ n₀), p
  let n : ℤ := n₀ + (N : ℤ) * (l : ℤ)
  have hmn_cop : Int.gcd m n = 1 :=
    coprime_shifted_pair hD hw₀_mem hrZ_gen_mem hz₀_eq hzw_eq
  let α : quadModelField D :=
    m • ((rZ * Q₀.a : ℤ) : quadModelField D) + n • ((rZ : quadModelField D) * Q₀.idealGenerator D)
  have hα_Oalg : α ∈ (quadModelOrder D hD).toSubalgebra :=
    (quadModelOrder D hD).toSubalgebra.add_mem
      (zsmul_mem ((quadModelOrder D hD).toSubalgebra.intCast_mem _) m)
      (zsmul_mem hrZ_gen_mem n)
  obtain ⟨m₁, hm₁⟩ : (N : ℤ) ∣ m - m₀ := by dsimp [m]; split_ifs with h <;> simp [h]
  let w₁ : (quadModelOrder D hD).toSubalgebra :=
    ⟨m₁ • ((rZ * Q₀.a : ℤ) : quadModelField D) +
        (l : ℤ) • ((rZ : quadModelField D) * Q₀.idealGenerator D),
      (quadModelOrder D hD).toSubalgebra.add_mem
        (zsmul_mem ((quadModelOrder D hD).toSubalgebra.intCast_mem _) m₁)
        (zsmul_mem hrZ_gen_mem (l : ℤ))⟩
  let w₂ : (quadModelOrder D hD).toSubalgebra := w₁ - ⟨w₀, hw₀_mem⟩
  have hα_sub_1 : α - 1 = (N : quadModelField D) * (w₂ : quadModelField D) := by
    have hα_sub_z₀ : α - z₀ = (N : quadModelField D) * (w₁ : quadModelField D) := by
      dsimp [α, w₁]; rw [← hz₀_eq]
      have hm_eqQ : ((m - m₀ : ℤ) : quadModelField D) =
          (N : quadModelField D) * (m₁ : quadModelField D) := by exact_mod_cast hm₁
      have hn_eqQ : ((n - n₀ : ℤ) : quadModelField D) =
          (N : quadModelField D) * (l : quadModelField D) := by
        exact_mod_cast (by dsimp [n]; ring : n - n₀ = (N : ℤ) * (l : ℤ))
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; push_cast at hm_eqQ hn_eqQ ⊢
      linear_combination ((rZ : quadModelField D) * (Q₀.a : quadModelField D)) * hm_eqQ +
        ((rZ : quadModelField D) * Q₀.idealGenerator D) * hn_eqQ
    change α - 1 = (N : quadModelField D) * ((w₁ : quadModelField D) - w₀)
    linear_combination hα_sub_z₀ + hzw_eq
  have hw₂_mem : (w₂ : quadModelField D) ∈
      TauCeti.QuadraticOrder.toSubalgebra D (isNegDiscr_iff.mp hD).2 := by
    rw [← TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra]; exact w₂.2
  obtain ⟨u₂, v₂, hw₂_uv⟩ := (TauCeti.QuadraticOrder.mem_toSubalgebra_iff D _ _).mp hw₂_mem
  let k : ℤ := 2 * u₂ + (N : ℤ) * u₂ ^ 2 + D * v₂ + D * (N : ℤ) * u₂ * v₂ +
    ((D ^ 2 - D) / 4) * (N : ℤ) * v₂ ^ 2
  have hnorm_mod : QuadraticAlgebra.norm α = ((1 + (N : ℤ) * k : ℤ) : ℚ) := by
    have hα_eq : α = 1 + (N : quadModelField D) *
        (u₂ • (1 : quadModelField D) + v₂ • TauCeti.QuadraticOrder.generator D) := by
      rw [← hw₂_uv]; linear_combination hα_sub_1
    rw [hα_eq]
    exact norm_one_add_mul_order D (isNegDiscr_iff.mp hD).2 N u₂ v₂
  have hnorm_form : QuadraticAlgebra.norm α =
      (rZ : ℚ) ^ 2 * ((Q₀.a : ℚ) * (Q₀.eval m (-n) : ℚ)) := by
    have hα_prod : α = (rZ : quadModelField D) *
        (m • (Q₀.a : quadModelField D) + n • Q₀.idealGenerator D) := by
      dsimp [α]; simp only [zsmul_eq_mul, Int.cast_mul]; ring
    rw [hα_prod, map_mul, QuadraticAlgebra.norm_intCast,
      TauCeti.BinaryQuadraticForm.norm_idealGenerators Q₀ D hQ₀D m n]
  have hnormZ : rZ ^ 2 * Q₀.a * Q₀.eval m (-n) = 1 + (N : ℤ) * k := by
    apply Int.cast_injective (α := ℚ)
    have h := hnorm_form.symm.trans hnorm_mod
    push_cast at h ⊢
    linear_combination h
  have heval_pos : 0 < Q₀.eval m (-n) := by
    have h4 : 4 * Q₀.a * Q₀.eval m (-n) =
        (2 * Q₀.a * m + Q₀.b * (-n)) ^ 2 - D * (-n) ^ 2 := by
      rw [TauCeti.BinaryQuadraticForm.eval_def, ← hQ₀D,
        TauCeti.BinaryQuadraticForm.discrim_def, discrim]; ring
    by_cases hn0 : n = 0
    · rw [show Q₀.eval m (-n) = Q₀.a * m ^ 2 by simp [hn0, TauCeti.BinaryQuadraticForm.eval_def]]
      exact mul_pos hQ₀a (sq_pos_of_ne_zero hm0)
    · have hprod_pos : 0 < 4 * Q₀.a * Q₀.eval m (-n) := by
        rw [h4]
        nlinarith [sq_nonneg (2 * Q₀.a * m + Q₀.b * (-n)),
          mul_pos (neg_pos.mpr hD.lt_zero) (sq_pos_of_ne_zero (neg_ne_zero.mpr hn0))]
      nlinarith
  have heval_cop : Int.gcd (Q₀.eval m (-n)) N = 1 :=
    Int.isCoprime_iff_gcd_eq_one.mp ⟨rZ ^ 2 * Q₀.a, -k, by linear_combination hnormZ⟩
  have hα0 : α ≠ 0 := by
    intro h0
    have hn0 : QuadraticAlgebra.norm α = 0 := by rw [h0, QuadraticAlgebra.norm_zero]
    rw [hnorm_form] at hn0
    have hpos : (0 : ℚ) < (rZ : ℚ) ^ 2 * ((Q₀.a : ℚ) * (Q₀.eval m (-n) : ℚ)) := by
      exact_mod_cast mul_pos (sq_pos_of_pos hrZ_pos) (mul_pos hQ₀a heval_pos)
    linarith
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hmn_cop
  let γ₀ : SL(2, ℤ) := ⟨!![m, v; -n, u], by rw [Matrix.det_fin_two_of]; linear_combination huv⟩
  let Qform : BinaryQuadraticForm ℤ := formRightAct Q₀ γ₀
  have hQform_eq : Qform = γ₀⁻¹ • Q₀ := formRightAct_def Q₀ γ₀
  have hQform_a : Qform.a = Q₀.eval m (-n) := by
    simpa [Qform, γ₀, BinaryQuadraticForm.eval_def] using formRightAct_eval Q₀ γ₀ 1 0
  have hQform_mem : Qform ∈ definiteForms D N := by
    rw [mem_definiteForms_iff]
    refine ⟨?_, ?_, hQform_a ▸ heval_pos, hQform_a ▸ heval_cop⟩
    · rw [hQform_eq]; exact (TauCeti.BinaryQuadraticForm.isPrimitive_smul_iff Q₀ γ₀⁻¹).mpr hQ₀prim
    · rw [hQform_eq]; exact (TauCeti.BinaryQuadraticForm.discrim_smul γ₀⁻¹ Q₀).trans hQ₀D
  let Q : ↥(definiteForms D N) := ⟨Qform, hQform_mem⟩
  have hmul_first : Q₀.idealChangeFactor D γ₀⁻¹ *
      (m • (Q₀.a : quadModelField D) + n • Q₀.idealGenerator D) = (Q.1.a : quadModelField D) := by
    have h := TauCeti.BinaryQuadraticForm.idealChangeFactor_mul_first Q₀ D hQ₀D hQ₀a.ne' γ₀⁻¹
    have h11 : (γ₀⁻¹ : SL(2, ℤ)) 1 1 = m := by rw [Matrix.SpecialLinearGroup.inv_apply_one_one]; rfl
    have h10 : (γ₀⁻¹ : SL(2, ℤ)) 1 0 = n := by
      rw [Matrix.SpecialLinearGroup.inv_apply_one_zero]; simp [γ₀]
    rw [h11, h10] at h
    have ha_eq : ((γ₀⁻¹ • Q₀).a : quadModelField D) = (Q.1.a : quadModelField D) := by
      change ((γ₀⁻¹ • Q₀).a : quadModelField D) = (Qform.a : quadModelField D); rw [hQform_eq]
    rw [← ha_eq, ← h]; simp only [zsmul_eq_mul]
  have hchg_α : Q₀.idealChangeFactor D γ₀⁻¹ * α =
      (Q.1.a : quadModelField D) * (rZ : quadModelField D) := by
    have hα_prod : α = (rZ : quadModelField D) *
        (m • (Q₀.a : quadModelField D) + n • Q₀.idealGenerator D) := by
      dsimp [α]; simp only [zsmul_eq_mul, Int.cast_mul]; ring
    rw [hα_prod, mul_left_comm, hmul_first, mul_comm]
  have hfrac_smul : Q.1.fractionalIdeal D (mem_definiteForms_iff.mp Q.2).2.1 =
      FractionalIdeal.spanSingleton _ (Q₀.idealChangeFactor D γ₀⁻¹) *
        Q₀.fractionalIdeal D hQ₀D := by
    have h := TauCeti.BinaryQuadraticForm.fractionalIdeal_smul Q₀ D hQ₀D γ₀⁻¹
    have hcongr : ∀ {f g : BinaryQuadraticForm ℤ} (hf : f.discrim = D) (hg : g.discrim = D),
        f = g → f.fractionalIdeal D hf = g.fractionalIdeal D hg := by
      rintro f g hf hg rfl; rfl
    exact (hcongr _ _ hQform_eq).trans h
  have hQ_C : FractionalIdeal.spanSingleton _ α *
        Q.1.fractionalIdeal D (mem_definiteForms_iff.mp Q.2).2.1 =
      FractionalIdeal.spanSingleton _ (Q.1.a : quadModelField D) * C := by
    rw [hfrac_smul, hCeq, ← mul_assoc, ← map_mul (FractionalIdeal.spanSingleton _),
      mul_comm α, hchg_α, map_mul (FractionalIdeal.spanSingleton _), mul_assoc,
      show (r₀ : quadModelField D) = (rZ : quadModelField D) by rw [hr₀_eq_rZ, Rat.cast_intCast]]
  exact ⟨Q, orderRayClassMk_formUnitIdeal_eq_of_span_mul hD C_K Q hα0 hα_Oalg hα_sub_1 hQ_C⟩

private theorem formClassToOrderRay_surjective {D : ℤ} (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : OrderRayClassGroup (quadOrder D hD) N) :
    ∃ Q : ↥(definiteForms D N),
      orderRayClassMk (quadOrder D hD) N
          ⟨formUnitIdeal D hD Q, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q⟩ = x := by
  let _ : Fact (¬ IsSquare D) := fact_not_isSquare hD
  let O := quadOrder D hD
  let K := ↥(imagQuadField D)
  obtain ⟨y, rfl⟩ := rayToOrderRayClass_surjective O N x
  obtain ⟨J, rfl⟩ := idealClass_surjective (orderRayModulus O N) y
  rw [rayToOrderRayClass_idealClass]
  let C_K : ↥(orderIdealsPrimeTo O N) := contractToOrderPrimeTo O N J
  let J' := integralIdealsPrimeToInclusion (conductorModulus_dvd_orderRayModulus O N) J
  let I_J := O.integralIdealsAwayConductorEquiv.symm J'
  let A_K : Ideal O.toSubalgebra := (I_J : Ideal O.toRingOfIntegers).map O.toRingOfIntegersEquiv
  have hCK_val : ((C_K : O.invertibleProperFractionalIdeals) : fracIdealO D hD) = A_K := by
    dsimp only [C_K]
    rw [contractToOrderPrimeTo_val, O.coe_integralIdealsAwayConductorToInvertible_apply]
  have hCK_le_one : ((C_K : O.invertibleProperFractionalIdeals) : fracIdealO D hD) ≤ 1 := by
    rw [hCK_val]; exact FractionalIdeal.coeIdeal_le_one
  have hJcop : (J : Ideal (𝓞 K)) ⊔ (O.conductor * Ideal.span {(N : 𝓞 K)}) = ⊤ := by
    rw [← orderRayModulus_finitePart O N]
    exact ((Modulus.isCoprimeTo_iff_sup_eq_top (𝔪 := orderRayModulus O N)).mp
      (Modulus.mem_integralIdealsPrimeTo.mp J.2)).2
  obtain ⟨j₀, hj₀J, y₀, hy₀, hjy₀⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hJcop)
  have hy₀_mem : ∃ w : O.toRingOfIntegers, y₀ = (w : 𝓞 K) * (N : 𝓞 K) := by
    refine Submodule.mul_induction_on hy₀ (fun c hc r hr ↦ ?_) (fun a b ha hb ↦ ?_)
    · obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨⟨c * s, O.mem_toRingOfIntegers.mpr ((O.mem_conductor_iff c).mp hc s)⟩, by ring⟩
    · obtain ⟨w₁, hw₁⟩ := ha; obtain ⟨w₂, hw₂⟩ := hb
      exact ⟨w₁ + w₂, by rw [hw₁, hw₂]; push_cast; ring⟩
  obtain ⟨wK_ring, hwK_ring⟩ := hy₀_mem
  have hj₀O : j₀ ∈ O.toRingOfIntegers := by
    rw [eq_sub_of_add_eq hjy₀]
    exact O.toRingOfIntegers.sub_mem O.toRingOfIntegers.one_mem
      (hwK_ring ▸ O.toRingOfIntegers.mul_mem wK_ring.2 (O.toRingOfIntegers.natCast_mem N))
  let j_O : O.toSubalgebra := O.toRingOfIntegersEquiv ⟨j₀, hj₀O⟩
  let w_O : O.toSubalgebra := O.toRingOfIntegersEquiv wK_ring
  have hj_mem_CK : (j_O : K) ∈ ((C_K : O.invertibleProperFractionalIdeals) : fracIdealO D hD) := by
    rw [hCK_val, FractionalIdeal.mem_coeIdeal]
    refine ⟨j_O, Ideal.mem_map_of_mem O.toRingOfIntegersEquiv ?_, rfl⟩
    rw [O.coe_integralIdealsAwayConductorEquiv_symm_apply, Ideal.mem_comap,
      coe_integralIdealsPrimeToInclusion]
    exact hj₀J
  have hjw_K : (j_O : K) + (N : K) * (w_O : K) = 1 := by
    have h1 : (j₀ : 𝓞 K) + (wK_ring : 𝓞 K) * (N : 𝓞 K) = 1 := hwK_ring ▸ hjy₀
    have h1K := congrArg (algebraMap (𝓞 K) K) h1
    simp only [map_add, map_mul, map_natCast, map_one,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h1K
    simpa [j_O, w_O, O.coe_toRingOfIntegersEquiv, mul_comm] using h1K
  exact exists_form_unitIdeal_eq_of_ideal hD C_K hCK_le_one hj_mem_CK hjw_K

end Surjectivity

/-! ### Proposition 2.1(i): Bijection, Induced Group Structure, and Galois Isomorphism -/

section Proposition21i

private def formClassToOrderRayFun (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) :
    FormClassQuot D N (Gamma1 N) → OrderRayClassGroup (quadOrder D hD) N :=
  formClassLift (Gamma1 N)
    (fun Q ↦ orderRayClassMk (quadOrder D hD) N
      ⟨formUnitIdeal D hD Q, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q⟩)
    (orderRayClassMk_formUnitIdeal_invariant hD)

private theorem formClassToOrderRayFun_injective (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) :
    Function.Injective (formClassToOrderRayFun D hD N) := by
  intro x₁ x₂ h
  obtain ⟨Q₁, rfl⟩ := formClassMk_surjective (Gamma1 N) x₁
  obtain ⟨Q₂, rfl⟩ := formClassMk_surjective (Gamma1 N) x₂
  rw [formClassMk_eq_iff]
  exact formClassToOrderRay_injective hD N (by simpa [formClassToOrderRayFun] using h)

private theorem formClassToOrderRayFun_surjective (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    Function.Surjective (formClassToOrderRayFun D hD N) := by
  intro x
  obtain ⟨Q, hQ⟩ := formClassToOrderRay_surjective hD N x
  exact ⟨formClassMk (Gamma1 N) Q, by simpa [formClassToOrderRayFun] using hQ⟩

/-- The canonical bijection `Q(D, N) / ~_{Γ₁(N)} ≃ I(O, N) / P₁(O, N)` sending
`[Q] ↦ [ℤ ω_Q + ℤ]` (`\label{groupstructure}`, Proposition 2.1(i)). -/
def formClassToOrderRayEquiv (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    FormClassQuot D N (Gamma1 N) ≃ OrderRayClassGroup (quadOrder D hD) N :=
  Equiv.ofBijective (formClassToOrderRayFun D hD N)
    ⟨formClassToOrderRayFun_injective D hD N, formClassToOrderRayFun_surjective D hD N⟩

/-- Evaluation of `formClassToOrderRayEquiv` on a class `[Q]`. -/
@[simp]
theorem formClassToOrderRayEquiv_mk (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (Q : ↥(definiteForms D N)) :
    formClassToOrderRayEquiv D hD N (formClassMk (Gamma1 N) Q) =
      orderRayClassMk (quadOrder D hD) N
        ⟨formUnitIdeal D hD Q, formUnitIdeal_mem_orderIdealsPrimeTo D hD Q⟩ := by
  change formClassToOrderRayFun D hD N (formClassMk (Gamma1 N) Q) = _
  rw [formClassToOrderRayFun, formClassLift_mk]

/-- Level compatibility of `[Q] ↦ [ℤ ω_Q + ℤ]` on representatives `Q ∈ Q(D, M)` for `N ∣ M`. -/
theorem formClassToOrderRayEquiv_level (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M) (Q : ↥(definiteForms D M)) :
    orderRayClassLevelMap (quadOrder D hD) hNM
        (formClassToOrderRayEquiv D hD M (formClassMk (Gamma1 M) Q)) =
      formClassToOrderRayEquiv D hD N
        (formClassMk (Gamma1 N) ⟨Q.1, definiteForms_anti_of_dvd hNM Q.2⟩) := by
  rw [formClassToOrderRayEquiv_mk, orderRayClassLevelMap_mk, formClassToOrderRayEquiv_mk]
  congr 1

/-- Level compatibility of `formClassToOrderRayEquiv` across `N ∣ M`. -/
theorem formClassToOrderRayEquiv_levelMap (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M) (x : FormClassQuot D M (Gamma1 M)) :
    orderRayClassLevelMap (quadOrder D hD) hNM (formClassToOrderRayEquiv D hD M x) =
      formClassToOrderRayEquiv D hD N (formClassLevelMap hNM (gamma1_anti_of_dvd hNM) x) := by
  obtain ⟨Q, rfl⟩ := formClassMk_surjective (Gamma1 M) x
  rw [formClassLevelMap_mk]
  exact formClassToOrderRayEquiv_level D hD hNM Q

/-- The commutative group structure on `Q(D, N) / ~_{Γ₁(N)}` induced by transport along
`formClassToOrderRayEquiv` (Proposition 2.1(i)). -/
@[instance_reducible]
def formClassCommGroup (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    CommGroup (FormClassQuot D N (Gamma1 N)) :=
  (formClassToOrderRayEquiv D hD N).commGroup

/-- The group isomorphism `Q(D, N) / ~_{Γ₁(N)} ≃* I(O, N) / P₁(O, N)` induced by
`formClassToOrderRayEquiv` (Proposition 2.1(i)). -/
def formClassMulEquivOrderRay (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    let _ := formClassCommGroup D hD N
    FormClassQuot D N (Gamma1 N) ≃* OrderRayClassGroup (quadOrder D hD) N :=
  let _ := formClassCommGroup D hD N
  { formClassToOrderRayEquiv D hD N with
    map_mul' := fun x y ↦ by
      change formClassToOrderRayEquiv D hD N
          ((formClassToOrderRayEquiv D hD N).symm
            (formClassToOrderRayEquiv D hD N x * formClassToOrderRayEquiv D hD N y)) =
        formClassToOrderRayEquiv D hD N x * formClassToOrderRayEquiv D hD N y
      exact (formClassToOrderRayEquiv D hD N).apply_symm_apply _ }

@[simp]
theorem formClassMulEquivOrderRay_apply (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : FormClassQuot D N (Gamma1 N)) :
    (let _ := formClassCommGroup D hD N; formClassMulEquivOrderRay D hD N x) =
      formClassToOrderRayEquiv D hD N x :=
  (rfl)

@[simp]
theorem formClassMulEquivOrderRay_symm_apply (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (y : OrderRayClassGroup (quadOrder D hD) N) :
    (let _ := formClassCommGroup D hD N; (formClassMulEquivOrderRay D hD N).symm y) =
      (formClassToOrderRayEquiv D hD N).symm y :=
  (rfl)

/-- The level-transition map `formClassLevelMap hNM (gamma1_anti_of_dvd hNM)` as a group
homomorphism for `N ∣ M`. -/
def formClassLevelHom (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) :
    let _ := formClassCommGroup D hD M
    let _ := formClassCommGroup D hD N
    FormClassQuot D M (Gamma1 M) →* FormClassQuot D N (Gamma1 N) :=
  let _ := formClassCommGroup D hD M
  let _ := formClassCommGroup D hD N
  { toFun := formClassLevelMap hNM (gamma1_anti_of_dvd hNM)
    map_one' := by
      apply (formClassToOrderRayEquiv D hD N).injective
      rw [← formClassToOrderRayEquiv_levelMap, ← formClassMulEquivOrderRay_apply,
        ← formClassMulEquivOrderRay_apply, map_one, map_one, map_one]
    map_mul' := fun x y ↦ by
      apply (formClassToOrderRayEquiv D hD N).injective
      rw [← formClassToOrderRayEquiv_levelMap, ← formClassMulEquivOrderRay_apply,
        ← formClassMulEquivOrderRay_apply, map_mul, map_mul, map_mul]
      simp only [formClassMulEquivOrderRay_apply, formClassToOrderRayEquiv_levelMap] }

@[simp]
theorem formClassLevelHom_apply (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ} [NeZero N] [NeZero M]
    (hNM : N ∣ M) (x : FormClassQuot D M (Gamma1 M)) :
    (let _ := formClassCommGroup D hD M; let _ := formClassCommGroup D hD N
      formClassLevelHom D hD hNM x) = formClassLevelMap hNM (gamma1_anti_of_dvd hNM) x :=
  (rfl)

/-- The canonical bijection `Q(D, N) / ~_{Γ₁(N)} ≃ Gal(K_{O, N} / K)` via Artin reciprocity
(`\label{IPG}` and Proposition 2.1(i)). -/
def formClassEquivGalOverQuad (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    FormClassQuot D N (Gamma1 N) ≃ Gal(orderRayClassFieldOver D hD N / ↥(imagQuadField D)) :=
  (formClassToOrderRayEquiv D hD N).trans (orderRayArtinEquiv D hD N).toEquiv

theorem formClassEquivGalOverQuad_apply (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : FormClassQuot D N (Gamma1 N)) :
    formClassEquivGalOverQuad D hD N x =
      orderRayArtinEquiv D hD N (formClassToOrderRayEquiv D hD N x) :=
  (rfl)

/-- The group isomorphism `Q(D, N) / ~_{Γ₁(N)} ≃* Gal(K_{O, N} / K)` (Proposition 2.1(i)). -/
def formClassMulEquivGalOverQuad (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N] :
    let _ := formClassCommGroup D hD N
    FormClassQuot D N (Gamma1 N) ≃* Gal(orderRayClassFieldOver D hD N / ↥(imagQuadField D)) :=
  let _ := formClassCommGroup D hD N
  (formClassMulEquivOrderRay D hD N).trans (orderRayArtinEquiv D hD N)

@[simp]
theorem formClassMulEquivGalOverQuad_apply (D : ℤ) (hD : IsNegDiscr D) (N : ℕ) [NeZero N]
    (x : FormClassQuot D N (Gamma1 N)) :
    (let _ := formClassCommGroup D hD N; formClassMulEquivGalOverQuad D hD N x) =
      formClassEquivGalOverQuad D hD N x :=
  (rfl)

/-- Level compatibility of `formClassEquivGalOverQuad` with Galois restriction for `N ∣ M`. -/
theorem restrictNormalHom_formClassEquivGalOverQuad (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M) (x : FormClassQuot D M (Gamma1 M)) :
    (IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM)).restrictNormalHom
        (formClassEquivGalOverQuad D hD M x) =
      formClassEquivGalOverQuad D hD N (formClassLevelMap hNM (gamma1_anti_of_dvd hNM) x) := by
  rw [formClassEquivGalOverQuad_apply, restrictNormalHom_orderRayArtinEquiv,
    formClassToOrderRayEquiv_levelMap, ← formClassEquivGalOverQuad_apply]

/-- Representative form of level compatibility for `formClassEquivGalOverQuad` across `N ∣ M`. -/
theorem restrictNormalHom_formClassEquivGalOverQuad_mk (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M) (Q : ↥(definiteForms D M)) :
    (IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM)).restrictNormalHom
        (formClassEquivGalOverQuad D hD M (formClassMk (Gamma1 M) Q)) =
      formClassEquivGalOverQuad D hD N
        (formClassMk (Gamma1 N) ⟨Q.1, definiteForms_anti_of_dvd hNM Q.2⟩) := by
  rw [restrictNormalHom_formClassEquivGalOverQuad D hD hNM, formClassLevelMap_mk]

/-- Level compatibility of the group isomorphism `formClassMulEquivGalOverQuad` for `N ∣ M`. -/
theorem restrictNormalHom_formClassMulEquivGalOverQuad (D : ℤ) (hD : IsNegDiscr D) {N M : ℕ}
    [NeZero N] [NeZero M] (hNM : N ∣ M) (x : FormClassQuot D M (Gamma1 M)) :
    let _ := formClassCommGroup D hD M
    let _ := formClassCommGroup D hD N
    (IntermediateField.inclusion (orderRayClassFieldOver_mono_level D hD hNM)).restrictNormalHom
        (formClassMulEquivGalOverQuad D hD M x) =
      formClassMulEquivGalOverQuad D hD N (formClassLevelHom D hD hNM x) :=
  restrictNormalHom_formClassEquivGalOverQuad D hD hNM x

end Proposition21i

end Papers.arxiv_2505_09163
