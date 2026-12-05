module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vu A. Le, Hoa Q. Duong, Tuan A. Nguyen,
   "Complete and cocomplete Lie algebras with injective and projective properties",
   arXiv:2511.12531, https://arxiv.org/abs/2511.12531v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Abelianization
public import PaperLib.Algebra.Lie.OuterAction
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2511_12531.CocompleteCohomology
public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.Cohomology.LowDegree

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Killing
import Mathlib.LinearAlgebra.Contraction
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Orthogonal.Killing

/-!
# Products, Nilpotent Non-Cocompleteness, and Table 2 Examples (`arXiv:2511.12531`, Section 4.1)

This module completes the formalization of Section 4.1 of `arXiv:2511.12531`:

1. **Degree-2 Künneth formula and direct products** (`firstCohomologyEquivDualAbelianization`,
   `secondCohomologyProdEquiv`, `isCocomplete_prod_iff`): Remark 4.6 characterizing when a direct
   product `C₁ × C₂` of finite-dimensional Lie algebras is cocomplete.
2. **Dixmier's theorem in degree 2** (`not_isCocomplete_of_isNilpotent`,
   `two_le_bettiNumber_two_of_isNilpotent`): Remark 4.8 proved unconditionally over any field `K`.
3. **Algorithm 2, Example 4.9, and Table 2** (`closedTwoForms`, `exactTwoForms`,
   `isCocomplete_iff_closed_eq_exact`, `Ex4_9`, `closedTwoForms_ex4_9`, `exactTwoForms_ex4_9`,
   `isCocomplete_ex4_9`, `isCocomplete_affineLine`, `isCocomplete_slFinTwo`, `isCocomplete_so3`,
   `isCocomplete_slFinTwo_prod_field`, `isCocomplete_so3_prod_real`).

## Source correspondence

* `ArXiv_Version.tex`: Remarks 4.6 (`Kunneth`), 4.8 (`Dix55`), Algorithm 2 (`alg2`), Example 4.9
  (`Ex-cocomplete`), and non-almost-abelian Table 2 entries (`tab-cocompleteLA`).
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra LieModule.Cohomology Module TauCeti.LieModule.Cohomology
open scoped TensorProduct

section KunnethAndProducts

universe uK uC uC₁ uC₂

private lemma twoCochain_ext {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] {a b : twoCochain R L M} (h : ∀ x y : L, a x y = b x y) :
    a = b :=
  Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h x y

private lemma twoCocycle_ext {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {a b : twoCocycle R L M} (h : ∀ x y : L, a.1 x y = b.1 x y) :
    a = b :=
  Subtype.ext <| twoCochain_ext h

private lemma finiteDimensional_abelianization
    (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C] :
    FiniteDimensional K (LieAlgebra.Abelianization K C) :=
  Module.Finite.of_surjective (LieAlgebra.Abelianization.mk K C).toLinearMap
    (LieAlgebra.Abelianization.mk_surjective K C)

private def abelianizationLiftLinear
    {K : Type uK} {C N : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup N] [Module K N] (f : C →ₗ[K] N) (hf : ∀ x y : C, f ⁅x, y⁆ = 0) :
    LieAlgebra.Abelianization K C →ₗ[K] N :=
  let fLie : C →ₗ⁅K⁆ AbelianLie N :=
    { toLinearMap := (AbelianLie.linearEquiv K N).toLinearMap.comp f
      map_lie' := fun {x y} ↦ by
        change AbelianLie.linearEquiv K N (f ⁅x, y⁆) =
          ⁅AbelianLie.linearEquiv K N (f x), AbelianLie.linearEquiv K N (f y)⁆
        rw [hf x y, map_zero, AbelianLie.lie_eq_zero] }
  (AbelianLie.linearEquiv K N).symm.toLinearMap.comp
    (LieAlgebra.Abelianization.toLinearMapEquiv K C (AbelianLie N) fLie)

private lemma abelianizationLiftLinear_mk
    {K : Type uK} {C N : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup N] [Module K N] (f : C →ₗ[K] N) (hf : ∀ x y : C, f ⁅x, y⁆ = 0) (x : C) :
    abelianizationLiftLinear f hf (LieAlgebra.Abelianization.mk K C x) = f x := by
  change (AbelianLie.linearEquiv K N).symm
    ((LieAlgebra.Abelianization.toLinearMapEquiv K C (AbelianLie N) _)
      (LieAlgebra.Abelianization.mk K C x)) = f x
  rw [LieAlgebra.Abelianization.toLinearMapEquiv_apply_mk]
  exact (AbelianLie.linearEquiv K N).symm_apply_apply (f x)

/-- **Remark 4.6 (degree 1)**: `H¹(C, K)` is `K`-linearly isomorphic to the dual of the
abelianization `(C / [C, C])^*`. -/
noncomputable def firstCohomologyEquivDualAbelianization
    (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] :
    firstCohomology K C (TrivialLieModule K C K) ≃ₗ[K]
      Module.Dual K (LieAlgebra.Abelianization K C) := by
  have hcob : oneCoboundary K C (TrivialLieModule K C K) = ⊥ := by
    rw [eq_bot_iff]; intro x hx; obtain ⟨m, hm⟩ := (mem_oneCoboundary_iff K C _).mp hx
    rw [← hm]; ext y; simp [d₀₁Cocycle_coe, d₀₁_apply, trivial_lie_zero]
  let eQuot : firstCohomology K C (TrivialLieModule K C K) ≃ₗ[K]
      oneCocycle K C (TrivialLieModule K C K) :=
    Submodule.quotEquivOfEqBot _ hcob
  let toDual (f : oneCocycle K C (TrivialLieModule K C K)) :
      Module.Dual K (LieAlgebra.Abelianization K C) :=
    abelianizationLiftLinear ((TrivialLieModule.equiv K C K).toLinearMap.comp f.1)
      (fun x y ↦ by simp [oneCocycle_apply_lie, trivial_lie_zero])
  let eDual : oneCocycle K C (TrivialLieModule K C K) ≃ₗ[K]
      Module.Dual K (LieAlgebra.Abelianization K C) :=
    { toFun := toDual
      invFun := fun g ↦
        ⟨(TrivialLieModule.equiv K C K).symm.toLinearMap ∘ₗ g ∘ₗ
          (LieAlgebra.Abelianization.mk K C).toLinearMap,
          (mem_oneCocycle_iff K C _).mpr fun x y ↦ by simp [trivial_lie_zero]⟩
      map_add' := fun f₁ f₂ ↦ LieAlgebra.Abelianization.linearMap_ext fun x ↦ by
        simp [toDual, abelianizationLiftLinear_mk]
      map_smul' := fun r f ↦ LieAlgebra.Abelianization.linearMap_ext fun x ↦ by
        simp [toDual, abelianizationLiftLinear_mk]
      left_inv := fun f ↦ Subtype.ext <| LinearMap.ext fun x ↦ by
        dsimp only [toDual, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
        change (TrivialLieModule.equiv K C K).symm (abelianizationLiftLinear
          ((TrivialLieModule.equiv K C K).toLinearMap.comp f.1) _
          (LieAlgebra.Abelianization.mk K C x)) = f.1 x
        rw [abelianizationLiftLinear_mk]
        exact (TrivialLieModule.equiv K C K).symm_apply_apply _
      right_inv := fun g ↦ LieAlgebra.Abelianization.linearMap_ext fun x ↦ by
        dsimp only [toDual, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
        rw [abelianizationLiftLinear_mk]
        exact (TrivialLieModule.equiv K C K).apply_symm_apply _ }
  exact eQuot.trans eDual

private noncomputable def crossOfCocycleAux
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (c : twoCocycle K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K)) (x₁ : C₁) :
    LieAlgebra.Abelianization K C₂ →ₗ[K] K :=
  abelianizationLiftLinear
    (((TrivialLieModule.equiv K (C₁ × C₂) K).toLinearMap.comp
      (c.1 (LieHom.inl K C₁ C₂ x₁))).comp (LieHom.inr K C₁ C₂).toLinearMap)
    (fun a b ↦ by
      have hj := (mem_twoCocycle_iff_of_trivial K (C₁ × C₂) _ c.1).mp c.2
        (x₁, (0 : C₂)) ((0 : C₁), a) ((0 : C₁), b)
      have hp (v : C₂) : ⁅(x₁, (0 : C₂)), ((0 : C₁), v)⁆ = (0 : C₁ × C₂) :=
        Prod.ext (lie_zero _) (zero_lie _)
      have h3 : ⁅((0 : C₁), a), ((0 : C₁), b)⁆ = ((0 : C₁), ⁅a, b⁆) :=
        Prod.ext (lie_zero _) rfl
      rw [hp, hp, h3, map_zero, map_zero, LinearMap.zero_apply, zero_add] at hj
      change TrivialLieModule.equiv K (C₁ × C₂) K (c.1 (x₁, 0) (0, ⁅a, b⁆)) = 0
      rw [hj, map_zero])

private lemma crossOfCocycleAux_mk
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (c : twoCocycle K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K)) (x₁ : C₁) (x₂ : C₂) :
    crossOfCocycleAux c x₁ (LieAlgebra.Abelianization.mk K C₂ x₂) =
      TrivialLieModule.equiv K (C₁ × C₂) K (c.1 (x₁, 0) (0, x₂)) :=
  abelianizationLiftLinear_mk _ _ x₂

private noncomputable def crossOfCocycle
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (c : twoCocycle K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K)) :
    LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂) :=
  abelianizationLiftLinear
    { toFun := crossOfCocycleAux c
      map_add' := fun a b ↦ LieAlgebra.Abelianization.linearMap_ext fun y ↦ by
        simp only [crossOfCocycleAux_mk, LinearMap.add_apply]
        rw [show (a + b, (0 : C₂)) = (a, 0) + (b, 0) from Prod.ext rfl (add_zero 0).symm,
          map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r a ↦ LieAlgebra.Abelianization.linearMap_ext fun y ↦ by
        simp only [crossOfCocycleAux_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (r • a, (0 : C₂)) = r • (a, 0) from Prod.ext rfl (smul_zero r).symm,
          map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul] }
    (fun a b ↦ LieAlgebra.Abelianization.linearMap_ext fun y ↦ by
      change crossOfCocycleAux c ⁅a, b⁆ (LieAlgebra.Abelianization.mk K C₂ y) = 0
      rw [crossOfCocycleAux_mk]
      have hj := (mem_twoCocycle_iff_of_trivial K (C₁ × C₂) _ c.1).mp c.2
        ((0 : C₁), y) (a, (0 : C₂)) (b, (0 : C₂))
      have hp (v : C₁) : ⁅((0 : C₁), y), (v, (0 : C₂))⁆ = (0 : C₁ × C₂) :=
        Prod.ext (zero_lie _) (lie_zero _)
      have h3 : ⁅(a, (0 : C₂)), (b, (0 : C₂))⁆ = (⁅a, b⁆, (0 : C₂)) :=
        Prod.ext rfl (lie_zero _)
      rw [hp, hp, h3, map_zero, map_zero, LinearMap.zero_apply, zero_add] at hj
      have hskew := twoCochain_skew c.1 ((0 : C₁), y) (⁅a, b⁆, (0 : C₂))
      rw [hj, neg_zero] at hskew
      rw [← hskew, map_zero])

private lemma crossOfCocycle_apply
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (c : twoCocycle K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K)) (x₁ : C₁) (x₂ : C₂) :
    crossOfCocycle c (LieAlgebra.Abelianization.mk K C₁ x₁)
      (LieAlgebra.Abelianization.mk K C₂ x₂) =
      TrivialLieModule.equiv K (C₁ × C₂) K (c.1 (x₁, 0) (0, x₂)) := by
  rw [crossOfCocycle, abelianizationLiftLinear_mk]
  exact crossOfCocycleAux_mk c x₁ x₂

private def mkCrossCocycleAux
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (β : LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂)) :
    twoCocycle K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K) :=
  let b0 : C₁ × C₂ →ₗ[K] C₁ × C₂ →ₗ[K] TrivialLieModule K (C₁ × C₂) K :=
    { toFun := fun p ↦
        { toFun := fun q ↦ (TrivialLieModule.equiv K (C₁ × C₂) K).symm
            (β (LieAlgebra.Abelianization.mk K C₁ p.1) (LieAlgebra.Abelianization.mk K C₂ q.2) -
              β (LieAlgebra.Abelianization.mk K C₁ q.1)
                (LieAlgebra.Abelianization.mk K C₂ p.2))
          map_add' := fun a b ↦ (TrivialLieModule.equiv K (C₁ × C₂) K).injective <| by
            simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
              LinearEquiv.apply_symm_apply]; ring
          map_smul' := fun r a ↦ (TrivialLieModule.equiv K (C₁ × C₂) K).injective <| by
            simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
              smul_eq_mul, RingHom.id_apply, LinearEquiv.apply_symm_apply]; ring }
      map_add' := fun a b ↦ LinearMap.ext fun q ↦
        (TrivialLieModule.equiv K (C₁ × C₂) K).injective <| by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
            Prod.snd_add, map_add, LinearEquiv.apply_symm_apply]; ring
      map_smul' := fun r a ↦ LinearMap.ext fun q ↦
        (TrivialLieModule.equiv K (C₁ × C₂) K).injective <| by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
            Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply,
            LinearEquiv.apply_symm_apply]; ring }
  ⟨⟨b0, mem_twoCochain_iff.mpr fun p ↦ by
      simp only [b0, LinearMap.coe_mk, AddHom.coe_mk, sub_self, map_zero]⟩,
    (mem_twoCocycle_iff_of_trivial K (C₁ × C₂) _ _).mpr fun x y z ↦ by
      have hb0 (u v : C₁ × C₂) : TrivialLieModule.equiv K (C₁ × C₂) K (b0 u v) =
          β (LieAlgebra.Abelianization.mk K C₁ u.1) (LieAlgebra.Abelianization.mk K C₂ v.2) -
            β (LieAlgebra.Abelianization.mk K C₁ v.1) (LieAlgebra.Abelianization.mk K C₂ u.2) :=
        (TrivialLieModule.equiv K (C₁ × C₂) K).apply_symm_apply _
      have h1 (u v : C₁ × C₂) : LieAlgebra.Abelianization.mk K C₁ ⁅u, v⁆.1 = 0 :=
        LieAlgebra.Abelianization.mk_lie u.1 v.1
      have h2 (u v : C₁ × C₂) : LieAlgebra.Abelianization.mk K C₂ ⁅u, v⁆.2 = 0 :=
        LieAlgebra.Abelianization.mk_lie u.2 v.2
      apply (TrivialLieModule.equiv K (C₁ × C₂) K).injective
      change TrivialLieModule.equiv K (C₁ × C₂) K (b0 x ⁅y, z⁆) =
        TrivialLieModule.equiv K (C₁ × C₂) K (b0 ⁅x, y⁆ z + b0 y ⁅x, z⁆)
      rw [map_add, hb0, hb0, hb0, h1, h2, h1, h2, h1, h2]
      simp only [map_zero, LinearMap.zero_apply, sub_zero]
      ring⟩

private lemma mkCrossCocycleAux_apply
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (β : LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂))
    (x y : C₁ × C₂) :
    TrivialLieModule.equiv K (C₁ × C₂) K ((mkCrossCocycleAux β).1 x y) =
      β (LieAlgebra.Abelianization.mk K C₁ x.1) (LieAlgebra.Abelianization.mk K C₂ y.2) -
        β (LieAlgebra.Abelianization.mk K C₁ y.1) (LieAlgebra.Abelianization.mk K C₂ x.2) :=
  (TrivialLieModule.equiv K (C₁ × C₂) K).apply_symm_apply _

private def mkCrossCocycle
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂] :
    (LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂)) →ₗ[K]
      twoCocycle K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K) where
  toFun := mkCrossCocycleAux
  map_add' α β := twoCocycle_ext fun x y ↦
    (TrivialLieModule.equiv K (C₁ × C₂) K).injective <| by
      rw [show (mkCrossCocycleAux α + mkCrossCocycleAux β).1 x y =
          (mkCrossCocycleAux α).1 x y + (mkCrossCocycleAux β).1 x y from rfl,
        map_add, mkCrossCocycleAux_apply, mkCrossCocycleAux_apply, mkCrossCocycleAux_apply]
      simp only [LinearMap.add_apply]; ring
  map_smul' r α := twoCocycle_ext fun x y ↦
    (TrivialLieModule.equiv K (C₁ × C₂) K).injective <| by
      dsimp only [RingHom.id_apply]
      rw [show (r • mkCrossCocycleAux α).1 x y = r • (mkCrossCocycleAux α).1 x y from rfl,
        map_smul, smul_eq_mul, mkCrossCocycleAux_apply, mkCrossCocycleAux_apply]
      simp only [LinearMap.smul_apply, smul_eq_mul]; ring

private lemma mkCrossCocycle_apply
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (β : LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂))
    (x y : C₁ × C₂) :
    TrivialLieModule.equiv K (C₁ × C₂) K ((mkCrossCocycle β).1 x y) =
      β (LieAlgebra.Abelianization.mk K C₁ x.1) (LieAlgebra.Abelianization.mk K C₂ y.2) -
        β (LieAlgebra.Abelianization.mk K C₁ y.1) (LieAlgebra.Abelianization.mk K C₂ x.2) :=
  mkCrossCocycleAux_apply β x y

private noncomputable def trivialModMap (K : Type uK) (A B : Type*) [Field K] :
    TrivialLieModule K A K →ₗ[K] TrivialLieModule K B K :=
  (TrivialLieModule.equiv K B K).symm.toLinearMap ∘ₗ (TrivialLieModule.equiv K A K).toLinearMap

@[simp] private lemma trivialModMap_apply
    (K : Type uK) (A B : Type*) [Field K] (x : TrivialLieModule K A K) :
    TrivialLieModule.equiv K B K (trivialModMap K A B x) = TrivialLieModule.equiv K A K x :=
  (TrivialLieModule.equiv K B K).apply_symm_apply _

private noncomputable def prodFwdCocycle
    (K : Type uK) (C₁ : Type uC₁) (C₂ : Type uC₂) [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂] :
    twoCocycle K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K) →ₗ[K]
      secondCohomology K C₁ (TrivialLieModule K C₁ K) ×
        (LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂)) ×
        secondCohomology K C₂ (TrivialLieModule K C₂ K) where
  toFun c :=
    (secondCohomologyMk K C₁ _
        (twoCocycleMap (trivialModMap K (C₁ × C₂) C₁) (LieHom.inl K C₁ C₂) c),
     crossOfCocycle c,
     secondCohomologyMk K C₂ _
        (twoCocycleMap (trivialModMap K (C₁ × C₂) C₂) (LieHom.inr K C₁ C₂) c))
  map_add' a b := by
    simp only [Prod.mk_add_mk]
    refine Prod.ext (by dsimp only; rw [map_add, map_add]) (Prod.ext ?_
      (by dsimp only; rw [map_add, map_add]))
    exact LieAlgebra.Abelianization.linearMap_ext fun x₁ ↦
      LieAlgebra.Abelianization.linearMap_ext fun x₂ ↦ by
        simp only [LinearMap.add_apply, crossOfCocycle_apply]
        rw [show (a + b).1 (x₁, (0 : C₂)) ((0 : C₁), x₂) =
          a.1 (x₁, 0) (0, x₂) + b.1 (x₁, 0) (0, x₂) from rfl, map_add]
  map_smul' r a := by
    simp only [RingHom.id_apply, Prod.smul_mk]
    refine Prod.ext (by dsimp only; rw [map_smul, map_smul]) (Prod.ext ?_
      (by dsimp only; rw [map_smul, map_smul]))
    exact LieAlgebra.Abelianization.linearMap_ext fun x₁ ↦
      LieAlgebra.Abelianization.linearMap_ext fun x₂ ↦ by
        simp only [LinearMap.smul_apply, crossOfCocycle_apply]
        rw [show (r • a).1 (x₁, (0 : C₂)) ((0 : C₁), x₂) =
          r • a.1 (x₁, 0) (0, x₂) from rfl, map_smul]

private noncomputable def prodFwd
    (K : Type uK) (C₁ : Type uC₁) (C₂ : Type uC₂) [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂] :
    secondCohomology K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K) →ₗ[K]
      secondCohomology K C₁ (TrivialLieModule K C₁ K) ×
        (LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂)) ×
        secondCohomology K C₂ (TrivialLieModule K C₂ K) :=
  secondCohomologyLift K (C₁ × C₂) _ (prodFwdCocycle K C₁ C₂) fun f ↦ by
    refine Prod.ext (secondCohomologyMk_eq_zero_iff.mpr
      ⟨trivialModMap K (C₁ × C₂) C₁ ∘ₗ f ∘ₗ (LieHom.inl K C₁ C₂).toLinearMap,
        (twoCocycleMap_d₁₂Cocycle _ (LieHom.inl K C₁ C₂) f).symm⟩) (Prod.ext ?_
      (secondCohomologyMk_eq_zero_iff.mpr
        ⟨trivialModMap K (C₁ × C₂) C₂ ∘ₗ f ∘ₗ (LieHom.inr K C₁ C₂).toLinearMap,
          (twoCocycleMap_d₁₂Cocycle _ (LieHom.inr K C₁ C₂) f).symm⟩))
    refine LieAlgebra.Abelianization.linearMap_ext fun x₁ ↦
      LieAlgebra.Abelianization.linearMap_ext fun x₂ ↦ ?_
    have hbr : ⁅(x₁, (0 : C₂)), ((0 : C₁), x₂)⁆ = (0 : C₁ × C₂) :=
      Prod.ext (lie_zero _) (zero_lie _)
    simp [prodFwdCocycle, crossOfCocycle_apply, coe_d₁₂Cocycle, d₁₂_apply_apply,
      hbr, trivial_lie_zero]

private noncomputable def prodInv
    (K : Type uK) (C₁ : Type uC₁) (C₂ : Type uC₂) [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂] :
    secondCohomology K C₁ (TrivialLieModule K C₁ K) ×
        (LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂)) ×
        secondCohomology K C₂ (TrivialLieModule K C₂ K) →ₗ[K]
      secondCohomology K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K) :=
  (secondCohomologyMap (trivialModMap K C₁ (C₁ × C₂)) (LieHom.fst K C₁ C₂)).comp
      (LinearMap.fst _ _ _) +
    (((secondCohomologyMk K (C₁ × C₂) _).comp (mkCrossCocycle (K := K))).comp
        (LinearMap.fst _ _ _) +
      (secondCohomologyMap (trivialModMap K C₂ (C₁ × C₂)) (LieHom.snd K C₁ C₂)).comp
        (LinearMap.snd _ _ _)).comp (LinearMap.snd _ _ _)

private lemma prodInv_mk
    (K : Type uK) (C₁ : Type uC₁) (C₂ : Type uC₂) [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (w₁ : twoCocycle K C₁ (TrivialLieModule K C₁ K))
    (β : LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂))
    (w₂ : twoCocycle K C₂ (TrivialLieModule K C₂ K)) :
    prodInv K C₁ C₂ (secondCohomologyMk K C₁ _ w₁, β, secondCohomologyMk K C₂ _ w₂) =
      secondCohomologyMk K (C₁ × C₂) _
        (twoCocycleMap (trivialModMap K C₁ (C₁ × C₂)) (LieHom.fst K C₁ C₂) w₁ +
          (mkCrossCocycle β +
            twoCocycleMap (trivialModMap K C₂ (C₁ × C₂)) (LieHom.snd K C₁ C₂) w₂)) := by
  simp only [prodInv, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, secondCohomologyMap_mk, map_add]

private lemma prodFwd_comp_prodInv
    (K : Type uK) (C₁ : Type uC₁) (C₂ : Type uC₂) [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂] :
    (prodFwd K C₁ C₂).comp (prodInv K C₁ C₂) = LinearMap.id := by
  apply LinearMap.ext; rintro ⟨c₁, β, c₂⟩
  obtain ⟨w₁, rfl⟩ := secondCohomologyMk_surjective K C₁ _ c₁
  obtain ⟨w₂, rfl⟩ := secondCohomologyMk_surjective K C₂ _ c₂
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, prodInv_mk, prodFwd,
      secondCohomologyLift_mk, prodFwdCocycle, LinearMap.coe_mk, AddHom.coe_mk]
    refine congrArg (secondCohomologyMk K C₁ _) (twoCocycle_ext fun x y ↦ ?_)
    apply (TrivialLieModule.equiv K C₁ K).injective
    simp [coe_twoCocycleMap, twoCochainMap_apply_apply, mkCrossCocycle_apply]
  · refine LieAlgebra.Abelianization.linearMap_ext fun x₁ ↦
      LieAlgebra.Abelianization.linearMap_ext fun x₂ ↦ ?_
    simp [prodInv_mk, prodFwd, secondCohomologyLift_mk, prodFwdCocycle, crossOfCocycle_apply,
      mkCrossCocycle_apply, coe_twoCocycleMap, twoCochainMap_apply_apply]
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, prodInv_mk, prodFwd,
      secondCohomologyLift_mk, prodFwdCocycle, LinearMap.coe_mk, AddHom.coe_mk]
    refine congrArg (secondCohomologyMk K C₂ _) (twoCocycle_ext fun x y ↦ ?_)
    apply (TrivialLieModule.equiv K C₂ K).injective
    simp [coe_twoCocycleMap, twoCochainMap_apply_apply, mkCrossCocycle_apply]

private lemma prodInv_comp_prodFwd
    (K : Type uK) (C₁ : Type uC₁) (C₂ : Type uC₂) [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂] :
    (prodInv K C₁ C₂).comp (prodFwd K C₁ C₂) = LinearMap.id := by
  apply secondCohomology_hom_ext; intro c
  simp only [LinearMap.comp_apply, LinearMap.id_apply, prodFwd, secondCohomologyLift_mk,
    prodFwdCocycle, LinearMap.coe_mk, AddHom.coe_mk, prodInv_mk]
  rw [eq_comm, secondCohomologyMk_eq_iff]
  refine ⟨0, twoCocycle_ext fun x y ↦ ?_⟩
  have hdecomp (a b : C₁ × C₂) :
      c.1 a b = c.1 (a.1, 0) (b.1, 0) + c.1 (0, a.2) (0, b.2) +
        (c.1 (a.1, 0) (0, b.2) - c.1 (b.1, 0) (0, a.2)) := by
    have ha : a = (a.1, (0 : C₂)) + (0, a.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    have hb : b = (b.1, (0 : C₂)) + (0, b.2) := Prod.ext (add_zero _).symm (zero_add _).symm
    conv_lhs => rw [ha, hb]
    simp only [map_add, LinearMap.add_apply, ← twoCochain_skew c.1 ((0 : C₁), a.2) (b.1, 0)]
    abel
  rw [show (d₁₂Cocycle K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K) 0).1 x y = 0 from
    by rw [map_zero]; rfl]
  have hxy := congrArg (TrivialLieModule.equiv K (C₁ × C₂) K) (hdecomp x y)
  apply (TrivialLieModule.equiv K (C₁ × C₂) K).injective
  simp only [Submodule.coe_sub, sub_apply_apply, Submodule.coe_add, add_apply_apply,
    coe_twoCocycleMap, twoCochainMap_apply_apply, LieHom.fst_apply, LieHom.snd_apply,
    LieHom.inl_apply, LieHom.inr_apply, map_zero, map_sub, map_add, trivialModMap_apply,
    mkCrossCocycle_apply, crossOfCocycle_apply] at hxy ⊢
  rw [hxy]; ring

/-- **Remark 4.6 (degree-2 Künneth formula)**: for finite-dimensional Lie algebras `C₁, C₂`,
`H²(C₁ × C₂, K) ≃ₗ[K] H²(C₁, K) × (H¹(C₁, K) ⊗[K] H¹(C₂, K)) × H²(C₂, K)`. -/
noncomputable def secondCohomologyProdEquiv
    (K : Type uK) (C₁ : Type uC₁) (C₂ : Type uC₂) [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    [FiniteDimensional K C₁] [FiniteDimensional K C₂] :
    secondCohomology K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K) ≃ₗ[K]
      secondCohomology K C₁ (TrivialLieModule K C₁ K) ×
        (firstCohomology K C₁ (TrivialLieModule K C₁ K) ⊗[K]
          firstCohomology K C₂ (TrivialLieModule K C₂ K)) ×
        secondCohomology K C₂ (TrivialLieModule K C₂ K) := by
  have _ := finiteDimensional_abelianization K C₁
  have _ := finiteDimensional_abelianization K C₂
  let eCore : secondCohomology K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K) ≃ₗ[K]
      secondCohomology K C₁ (TrivialLieModule K C₁ K) ×
        (LieAlgebra.Abelianization K C₁ →ₗ[K] Module.Dual K (LieAlgebra.Abelianization K C₂)) ×
        secondCohomology K C₂ (TrivialLieModule K C₂ K) :=
    LinearEquiv.ofLinearMap (prodFwd K C₁ C₂) (prodInv K C₁ C₂)
      (prodFwd_comp_prodInv K C₁ C₂) (prodInv_comp_prodFwd K C₁ C₂)
  let eTensor := (dualTensorHomEquiv K (LieAlgebra.Abelianization K C₁)
      (Module.Dual K (LieAlgebra.Abelianization K C₂))).symm.trans
    (TensorProduct.congr (firstCohomologyEquivDualAbelianization K C₁).symm
      (firstCohomologyEquivDualAbelianization K C₂).symm)
  exact eCore.trans (LinearEquiv.prodCongr (LinearEquiv.refl K _)
    (LinearEquiv.prodCongr eTensor (LinearEquiv.refl K _)))

private lemma subsingleton_firstCohomology_iff_derived
    (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] :
    Subsingleton (firstCohomology K C (TrivialLieModule K C K)) ↔ derivedSeries K C 1 = ⊤ := by
  rw [← LieAlgebra.Abelianization.subsingleton_iff K C]
  constructor
  · intro _
    have hd : Subsingleton (Module.Dual K (LieAlgebra.Abelianization K C)) :=
      (firstCohomologyEquivDualAbelianization K C).symm.injective.subsingleton
    exact subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ by
      by_contra hx
      let b := Module.Free.chooseBasis K (LieAlgebra.Abelianization K C)
      have hfin : ∃ i, b.coord i x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hx (b.repr.injective (Finsupp.ext fun i ↦ by simpa using hall i))
      obtain ⟨i, hi⟩ := hfin
      exact hi (DFunLike.congr_fun (hd.elim (b.coord i) 0) x)
  · intro _; exact (firstCohomologyEquivDualAbelianization K C).injective.subsingleton

/-- **Remark 4.6**: a direct product `C₁ × C₂` of finite-dimensional Lie algebras is cocomplete
iff `C₁` and `C₂` are cocomplete and at least one factor is perfect (`[Cᵢ, Cᵢ] = Cᵢ`). -/
theorem isCocomplete_prod_iff
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    [FiniteDimensional K C₁] [FiniteDimensional K C₂] :
    IsCocomplete K (C₁ × C₂) ↔
      IsCocomplete K C₁ ∧ IsCocomplete K C₂ ∧
        (derivedSeries K C₁ 1 = ⊤ ∨ derivedSeries K C₂ 1 = ⊤) := by
  simp only [isCocomplete_iff_subsingleton_secondCohomology]
  have e := secondCohomologyProdEquiv K C₁ C₂
  have hSub : Subsingleton (secondCohomology K (C₁ × C₂) (TrivialLieModule K (C₁ × C₂) K)) ↔
      Subsingleton (secondCohomology K C₁ (TrivialLieModule K C₁ K)) ∧
        Subsingleton (firstCohomology K C₁ (TrivialLieModule K C₁ K) ⊗[K]
          firstCohomology K C₂ (TrivialLieModule K C₂ K)) ∧
        Subsingleton (secondCohomology K C₂ (TrivialLieModule K C₂ K)) := by
    constructor
    · intro _
      have hp : Subsingleton _ := e.symm.injective.subsingleton
      exact ⟨⟨fun a b ↦ congrArg Prod.fst (hp.elim (a, 0, 0) (b, 0, 0))⟩,
        ⟨fun a b ↦ congrArg (fun x ↦ x.2.1) (hp.elim (0, a, 0) (0, b, 0))⟩,
        ⟨fun a b ↦ congrArg (fun x ↦ x.2.2) (hp.elim (0, 0, a) (0, 0, b))⟩⟩
    · rintro ⟨_, _, _⟩; exact e.injective.subsingleton
  have _ := finiteDimensional_abelianization K C₁
  have _ := finiteDimensional_abelianization K C₂
  have _ := Module.Finite.equiv (firstCohomologyEquivDualAbelianization K C₁).symm
  have _ := Module.Finite.equiv (firstCohomologyEquivDualAbelianization K C₂).symm
  have hTen : Subsingleton (firstCohomology K C₁ (TrivialLieModule K C₁ K) ⊗[K]
        firstCohomology K C₂ (TrivialLieModule K C₂ K)) ↔
      derivedSeries K C₁ 1 = ⊤ ∨ derivedSeries K C₂ 1 = ⊤ := by
    rw [← Module.finrank_zero_iff (R := K), Module.finrank_tensorProduct, Nat.mul_eq_zero,
      Module.finrank_zero_iff (R := K), Module.finrank_zero_iff (R := K),
      subsingleton_firstCohomology_iff_derived K C₁,
      subsingleton_firstCohomology_iff_derived K C₂]
  rw [hSub, hTen]
  tauto

end KunnethAndProducts

section NilpotentDixmier

private lemma finrank_abelianization_pos_of_isNilpotent
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    [LieRing.IsNilpotent C] (hdim : 1 ≤ Module.finrank K C) :
    1 ≤ Module.finrank K (LieAlgebra.Abelianization K C) := by
  have _ : Nontrivial C := (Module.finrank_pos_iff (R := K)).mp (by omega)
  have hlt : derivedSeries K C 1 < ⊤ := LieAlgebra.derivedSeries_lt_top_of_solvable K C
  have hnt : Nontrivial (LieAlgebra.Abelianization K C) :=
    not_subsingleton_iff_nontrivial.mp
      ((LieAlgebra.Abelianization.subsingleton_iff K C).not.mpr hlt.ne)
  have _ := finiteDimensional_abelianization K C
  exact (Module.finrank_pos_iff (R := K)).mpr hnt

private structure NilpotentCodimOne (K C : Type*) [Field K] [LieRing C] [LieAlgebra K C] where
  M : LieIdeal K C
  φ : C →ₗ[K] K
  e₀ : C
  hφe₀ : φ e₀ = 1
  ker_eq : LinearMap.ker φ = M.toSubmodule
  derived_le : derivedSeries K C 1 ≤ M
  projM : C →ₗ[K] M
  projM_coe : ∀ x : C, (projM x : C) = x - φ x • e₀
  D : M →ₗ[K] M
  D_coe : ∀ m : M, (D m : C) = ⁅e₀, m.1⁆
  D_lie : ∀ m₁ m₂ : M, D ⁅m₁, m₂⁆ = ⁅D m₁, m₂⁆ + ⁅m₁, D m₂⁆
  N_nilp : ℕ
  D_iter_zero : ∀ m : M, (D^[N_nilp]) m = 0
  M_nilp : LieRing.IsNilpotent M
  M_finrank : Module.finrank K M + 1 = Module.finrank K C

private lemma codimOne_φ_lie {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) (u v : C) : c.φ ⁅u, v⁆ = 0 := by
  rw [← LinearMap.mem_ker, c.ker_eq]
  have h1 : ⁅u, v⁆ ∈ derivedSeries K C 1 := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  exact c.derived_le h1

private lemma codimOne_projM_lie {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) (u v : C) :
    c.projM ⁅u, v⁆ = ⁅c.projM u, c.projM v⁆ +
      c.φ u • c.D (c.projM v) - c.φ v • c.D (c.projM u) := by
  apply Subtype.ext
  rw [c.projM_coe, codimOne_φ_lie c u v, zero_smul, sub_zero]
  have hu : u = (c.projM u : C) + c.φ u • c.e₀ := by rw [c.projM_coe]; abel
  have hv : v = (c.projM v : C) + c.φ v • c.e₀ := by rw [c.projM_coe]; abel
  conv_lhs => rw [hu, hv]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero, add_zero]
  rw [← lie_skew (c.projM u : C) c.e₀, smul_neg]
  have hbr : ((⁅c.projM u, c.projM v⁆ + c.φ u • c.D (c.projM v) -
      c.φ v • c.D (c.projM u) : c.M) : C) =
      ⁅(c.projM u : C), (c.projM v : C)⁆ +
        c.φ u • ⁅c.e₀, (c.projM v : C)⁆ - c.φ v • ⁅c.e₀, (c.projM u : C)⁆ := by
    change ⁅(c.projM u : C), (c.projM v : C)⁆ +
      c.φ u • (c.D (c.projM v) : C) - c.φ v • (c.D (c.projM u) : C) = _
    rw [c.D_coe, c.D_coe]
  rw [hbr]; abel

private noncomputable def mkNilpotentCodimOne
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    [LieRing.IsNilpotent C] (hdim : 1 ≤ Module.finrank K C) :
    NilpotentCodimOne K C := by
  have _ := finiteDimensional_abelianization K C
  have hpos := finrank_abelianization_pos_of_isNilpotent (K := K) (C := C) hdim
  let b := Module.finBasis K (LieAlgebra.Abelianization K C)
  let φ : C →ₗ[K] K := (b.coord ⟨0, hpos⟩).comp (LieAlgebra.Abelianization.mk K C).toLinearMap
  let e₀ := Classical.choose (LieAlgebra.Abelianization.mk_surjective K C (b ⟨0, hpos⟩))
  have he₀ : LieAlgebra.Abelianization.mk K C e₀ = b ⟨0, hpos⟩ :=
    Classical.choose_spec (LieAlgebra.Abelianization.mk_surjective K C (b ⟨0, hpos⟩))
  have hφe₀ : φ e₀ = 1 := by simp [φ, he₀, Basis.coord_apply]
  have hsurj : Function.Surjective φ := fun r ↦ ⟨r • e₀, by simp [map_smul, hφe₀]⟩
  have hderM (x y : C) : φ ⁅x, y⁆ = 0 := by
    change (b.coord ⟨0, hpos⟩) (LieAlgebra.Abelianization.mk K C ⁅x, y⁆) = 0
    rw [LieAlgebra.Abelianization.mk_lie, map_zero]
  let M : LieIdeal K C :=
    { toSubmodule := LinearMap.ker φ
      lie_mem := fun {x m} _ ↦ by change φ ⁅x, m⁆ = 0; exact hderM x m }
  have hM_der : derivedSeries K C 1 ≤ M := by
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lie_le_iff]
    intro x _ y _; exact show φ ⁅x, y⁆ = 0 from hderM x y
  let projM : C →ₗ[K] M :=
    { toFun := fun x ↦ ⟨x - φ x • e₀, by
        change φ (x - φ x • e₀) = 0; rw [map_sub, map_smul, hφe₀, smul_eq_mul, mul_one, sub_self]⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change (x + y) - φ (x + y) • e₀ = (x - φ x • e₀) + (y - φ y • e₀)
        rw [map_add, add_smul]; abel)
      map_smul' := fun r x ↦ Subtype.ext (by
        change (r • x) - φ (r • x) • e₀ = r • (x - φ x • e₀)
        rw [map_smul, smul_eq_mul, smul_sub, mul_smul]) }
  let D : M →ₗ[K] M :=
    { toFun := fun m ↦ ⟨⁅e₀, m.1⁆, M.lie_mem m.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (lie_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (lie_smul _ _ _) }
  let N := Classical.choose (LieModule.IsNilpotent.nilpotent K C C)
  have hN : LieModule.lowerCentralSeries K C C N = ⊥ :=
    Classical.choose_spec (LieModule.IsNilpotent.nilpotent K C C)
  have hD_mem (k : ℕ) (m : M) : (D^[k] m).1 ∈ LieModule.lowerCentralSeries K C C k := by
    induction k with
    | zero => exact trivial
    | succ k ih =>
      rw [Function.iterate_succ_apply', LieModule.lowerCentralSeries_succ]
      exact LieSubmodule.lie_mem_lie trivial ih
  let inclM : M →ₗ⁅K⁆ C := { toLinearMap := M.toSubmodule.subtype, map_lie' := rfl }
  have hM_nilp : LieRing.IsNilpotent M :=
    Function.Injective.lieAlgebra_isNilpotent (f := inclM) Subtype.val_injective
  have hM_fr : Module.finrank K M + 1 = Module.finrank K C := by
    have hq : (C ⧸ M.toSubmodule) ≃ₗ[K] K :=
      φ.quotKerEquivRange.trans ((LinearEquiv.ofEq _ _ (LinearMap.range_eq_top.mpr hsurj)).trans
        Submodule.topEquiv)
    have hsum := Submodule.finrank_quotient_add_finrank M.toSubmodule
    rw [hq.finrank_eq, Module.finrank_self, add_comm] at hsum; exact hsum
  exact
    { M := M, φ := φ, e₀ := e₀, hφe₀ := hφe₀, ker_eq := rfl, derived_le := hM_der,
      projM := projM, projM_coe := fun _ ↦ rfl, D := D, D_coe := fun _ ↦ rfl,
      D_lie := fun m₁ m₂ ↦ Subtype.ext (leibniz_lie e₀ m₁.1 m₂.1), N_nilp := N,
      D_iter_zero := fun m ↦ Subtype.ext (by
        have hm := hD_mem N m; rwa [hN, LieSubmodule.mem_bot] at hm),
      M_nilp := hM_nilp, M_finrank := hM_fr }

private lemma exists_not_mem_range_of_iterate_eq_zero
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (f : V →ₗ[K] V) (N : ℕ) (hN : ∀ v : V, (f^[N]) v = 0) :
    ∃ v : V, v ∉ LinearMap.range f := by
  by_contra hall; push Not at hall
  have hsurj : Function.Surjective f := fun w ↦ hall w
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨v, hv⟩ := hsurj.iterate N w
  exact hw (hv.symm.trans (hN v))

private lemma exists_nonzero_ker_of_iterate_eq_zero
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (f : V →ₗ[K] V) (N : ℕ) (hN : ∀ v : V, (f^[N]) v = 0) :
    ∃ v : V, v ≠ 0 ∧ f v = 0 := by
  classical
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  have hex : ∃ k : ℕ, (f^[k]) y = 0 := ⟨N, hN y⟩
  let k₀ := Nat.find hex
  have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero fun hk ↦ by
    have hspec := Nat.find_spec hex
    change (f^[k₀]) y = 0 at hspec
    rw [hk] at hspec; exact hy hspec
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos.ne'
  refine ⟨(f^[k]) y, Nat.find_min hex (show k < Nat.find hex by
    change k < k₀; rw [hk]; exact Nat.lt_succ_self k), ?_⟩
  rw [← Function.iterate_succ_apply' f k y, ← hk]
  exact Nat.find_spec hex

private def codimOneAlphaCocycle
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) (α : c.M →ₗ[K] K) (hα : ∀ m₁ m₂ : c.M, α ⁅m₁, m₂⁆ = 0) :
    twoCocycle K C (TrivialLieModule K C K) :=
  let b0 : C →ₗ[K] C →ₗ[K] TrivialLieModule K C K :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (TrivialLieModule.equiv K C K).symm
            (c.φ x * α (c.projM y) - c.φ y * α (c.projM x))
          map_add' := fun _ _ ↦ (TrivialLieModule.equiv K C K).injective <| by
            simp only [map_add, LinearEquiv.apply_symm_apply]; ring
          map_smul' := fun _ _ ↦ (TrivialLieModule.equiv K C K).injective <| by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply, LinearEquiv.apply_symm_apply]
            ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ (TrivialLieModule.equiv K C K).injective <| by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          LinearEquiv.apply_symm_apply]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ (TrivialLieModule.equiv K C K).injective <| by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply, LinearEquiv.apply_symm_apply]; ring }
  ⟨⟨b0, mem_twoCochain_iff.mpr fun x ↦ by
      simp only [b0, LinearMap.coe_mk, AddHom.coe_mk, sub_self, map_zero]⟩,
    (mem_twoCocycle_iff_of_trivial K C _ _).mpr fun x y z ↦ by
      have hbr (u v : C) : α (c.projM ⁅u, v⁆) =
          c.φ u * α (c.D (c.projM v)) - c.φ v * α (c.D (c.projM u)) := by
        rw [codimOne_projM_lie, map_sub, map_add, map_smul, map_smul, hα, zero_add,
          smul_eq_mul, smul_eq_mul]
      have hb0 (u v : C) : TrivialLieModule.equiv K C K (b0 u v) =
          c.φ u * α (c.projM v) - c.φ v * α (c.projM u) :=
        (TrivialLieModule.equiv K C K).apply_symm_apply _
      apply (TrivialLieModule.equiv K C K).injective
      change TrivialLieModule.equiv K C K (b0 x ⁅y, z⁆) =
        TrivialLieModule.equiv K C K (b0 ⁅x, y⁆ z + b0 y ⁅x, z⁆)
      rw [map_add, hb0, hb0, hb0, codimOne_φ_lie, codimOne_φ_lie, codimOne_φ_lie,
        hbr, hbr, hbr]
      ring⟩

private lemma codimOneAlphaCocycle_apply
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) (α : c.M →ₗ[K] K) (hα : ∀ m₁ m₂ : c.M, α ⁅m₁, m₂⁆ = 0)
    (x y : C) :
    TrivialLieModule.equiv K C K ((codimOneAlphaCocycle c α hα).1 x y) =
      c.φ x * α (c.projM y) - c.φ y * α (c.projM x) :=
  (TrivialLieModule.equiv K C K).apply_symm_apply _

private lemma exists_nontrivial_ker_res_of_isNilpotent
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (c : NilpotentCodimOne K C) (hM : 1 ≤ Module.finrank K c.M) :
    ∃ ω : twoCocycle K C (TrivialLieModule K C K),
      secondCohomologyMk K C _ ω ≠ 0 ∧
      (∀ m₁ m₂ : c.M, (ω.1 : twoCochain K C _) m₁.1 m₂.1 = 0) := by
  have _ : LieRing.IsNilpotent c.M := c.M_nilp
  have _ := finiteDimensional_abelianization K c.M
  let Z1M : Submodule K (c.M →ₗ[K] K) :=
    { carrier := {α | ∀ m₁ m₂ : c.M, α ⁅m₁, m₂⁆ = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb m₁ m₂ ↦ by rw [LinearMap.add_apply, ha m₁ m₂, hb m₁ m₂, add_zero]
      smul_mem' := fun r a ha m₁ m₂ ↦ by rw [LinearMap.smul_apply, ha m₁ m₂, smul_zero] }
  have hMab := finrank_abelianization_pos_of_isNilpotent (K := K) (C := c.M) hM
  let bM := Module.finBasis K (LieAlgebra.Abelianization K c.M)
  let α₀ : Z1M :=
    ⟨(bM.coord ⟨0, hMab⟩).comp (LieAlgebra.Abelianization.mk K c.M).toLinearMap,
      fun m₁ m₂ ↦ by
        change (bM.coord ⟨0, hMab⟩) (LieAlgebra.Abelianization.mk K c.M ⁅m₁, m₂⁆) = 0
        rw [LieAlgebra.Abelianization.mk_lie, map_zero]⟩
  have hα₀_ne : α₀ ≠ 0 := fun h ↦ by
    obtain ⟨m₀, hm₀⟩ := LieAlgebra.Abelianization.mk_surjective K c.M (bM ⟨0, hMab⟩)
    have h0 := congrArg (fun x : Z1M ↦ x.1 m₀) h
    simp [α₀, hm₀, Basis.coord_apply] at h0
  have _ : Nontrivial Z1M := ⟨⟨α₀, 0, hα₀_ne⟩⟩
  let Ddual : Z1M →ₗ[K] Z1M :=
    { toFun := fun α ↦ ⟨α.1.comp c.D, fun m₁ m₂ ↦ by
        change α.1 (c.D ⁅m₁, m₂⁆) = 0; rw [c.D_lie, map_add, α.2, α.2, add_zero]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hDdual_iter (k : ℕ) (α : Z1M) (m : c.M) : ((Ddual^[k]) α).1 m = α.1 ((c.D^[k]) m) := by
    induction k generalizing α m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((Ddual^[k]) α).1 (c.D m) = _
      rw [ih, ← Function.iterate_succ_apply c.D k m]
  obtain ⟨α, hα_nmem⟩ := exists_not_mem_range_of_iterate_eq_zero Ddual c.N_nilp fun α ↦
    Subtype.ext <| LinearMap.ext fun m ↦ by rw [hDdual_iter, c.D_iter_zero, map_zero]; rfl
  refine ⟨codimOneAlphaCocycle c α.1 α.2, fun h0 ↦ hα_nmem ?_, fun m₁ m₂ ↦ by
    have hm1 : c.φ m₁.1 = 0 := by rw [← LinearMap.mem_ker, c.ker_eq]; exact m₁.2
    have hm2 : c.φ m₂.1 = 0 := by rw [← LinearMap.mem_ker, c.ker_eq]; exact m₂.2
    apply (TrivialLieModule.equiv K C K).injective
    rw [codimOneAlphaCocycle_apply, hm1, hm2, zero_mul, zero_mul, sub_zero, map_zero]⟩
  obtain ⟨g, hg⟩ := secondCohomologyMk_eq_zero_iff.mp h0
  let gM : Z1M :=
    ⟨-((TrivialLieModule.equiv K C K).toLinearMap.comp g).comp c.M.toSubmodule.subtype,
      fun m₁ m₂ ↦ by
        have h12 := congrArg (fun z : twoCocycle K C _ ↦
          TrivialLieModule.equiv K C K (z.1 m₁.1 m₂.1)) hg
        have hm1 : c.φ m₁.1 = 0 := by rw [← LinearMap.mem_ker, c.ker_eq]; exact m₁.2
        have hm2 : c.φ m₂.1 = 0 := by rw [← LinearMap.mem_ker, c.ker_eq]; exact m₂.2
        rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, codimOneAlphaCocycle_apply,
          hm1, hm2, zero_mul, zero_mul, sub_zero, map_neg] at h12
        have hbr : ((⁅m₁, m₂⁆ : c.M) : C) = ⁅m₁.1, m₂.1⁆ := rfl
        rw [LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
          Submodule.coe_subtype, hbr, LinearMap.coe_comp, Function.comp_apply,
          LinearEquiv.coe_coe, h12]⟩
  refine ⟨gM, Subtype.ext <| LinearMap.ext fun m ↦ ?_⟩
  have h12 := congrArg (fun z : twoCocycle K C _ ↦ TrivialLieModule.equiv K C K (z.1 c.e₀ m.1)) hg
  have hm : c.φ m.1 = 0 := by rw [← LinearMap.mem_ker, c.ker_eq]; exact m.2
  have hpm : c.projM m.1 = m := Subtype.ext (by simp [c.projM_coe, hm])
  rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, codimOneAlphaCocycle_apply,
    c.hφe₀, hm, hpm, one_mul, zero_mul, sub_zero, map_neg] at h12
  change -(TrivialLieModule.equiv K C K (g (c.D m : C))) = _
  rw [c.D_coe, h12]

/-- **Remark 4.8 (Dixmier's theorem in degree 2, non-cocompleteness)**: every finite-dimensional
nilpotent Lie algebra of dimension at least `2` over an arbitrary field `K` is not cocomplete. -/
theorem not_isCocomplete_of_isNilpotent
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    [LieRing.IsNilpotent C] (hdim : 2 ≤ Module.finrank K C) : ¬ IsCocomplete K C := by
  intro hC
  let c := mkNilpotentCodimOne (K := K) (C := C) (by omega)
  have hMr := c.M_finrank
  obtain ⟨ω, hω_ne, _⟩ := exists_nontrivial_ker_res_of_isNilpotent c (by omega)
  exact hω_ne (((isCocomplete_iff_subsingleton_secondCohomology K C).mp hC).elim _ 0)

private def codimOneDelta {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) :
    twoCocycle K c.M (TrivialLieModule K c.M K) →ₗ[K]
      twoCocycle K c.M (TrivialLieModule K c.M K) where
  toFun ω₀ :=
    let b0 : c.M →ₗ[K] c.M →ₗ[K] TrivialLieModule K c.M K :=
      { toFun := fun m₁ ↦
          { toFun := fun m₂ ↦ ω₀.1 (c.D m₁) m₂ + ω₀.1 m₁ (c.D m₂)
            map_add' := fun _ _ ↦ by simp only [map_add]; abel
            map_smul' := fun _ _ ↦ by simp only [map_smul, smul_add, RingHom.id_apply] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_add,
            RingHom.id_apply] }
    ⟨⟨b0, mem_twoCochain_iff.mpr fun m ↦ by
        change ω₀.1 (c.D m) m + ω₀.1 m (c.D m) = 0
        rw [← twoCochain_skew ω₀.1 m (c.D m), neg_add_cancel]⟩,
      (mem_twoCocycle_iff_of_trivial K c.M _ _).mpr fun m₁ m₂ m₃ ↦ by
        have hj := (mem_twoCocycle_iff_of_trivial K c.M _ ω₀.1).mp ω₀.2 m₁ m₂ m₃
        change ω₀.1 (c.D m₁) ⁅m₂, m₃⁆ + ω₀.1 m₁ (c.D ⁅m₂, m₃⁆) =
          (ω₀.1 (c.D ⁅m₁, m₂⁆) m₃ + ω₀.1 ⁅m₁, m₂⁆ (c.D m₃)) +
          (ω₀.1 (c.D m₂) ⁅m₁, m₃⁆ + ω₀.1 m₂ (c.D ⁅m₁, m₃⁆))
        have hj1 := (mem_twoCocycle_iff_of_trivial K c.M _ ω₀.1).mp ω₀.2 (c.D m₁) m₂ m₃
        have hj2 := (mem_twoCocycle_iff_of_trivial K c.M _ ω₀.1).mp ω₀.2 m₁ (c.D m₂) m₃
        have hj3 := (mem_twoCocycle_iff_of_trivial K c.M _ ω₀.1).mp ω₀.2 m₁ m₂ (c.D m₃)
        simp only [c.D_lie, map_add, LinearMap.add_apply, hj1, hj2, hj3]; abel⟩
  map_add' a b := twoCocycle_ext fun m₁ m₂ ↦ by
    change (a + b).1 (c.D m₁) m₂ + (a + b).1 m₁ (c.D m₂) =
      (a.1 (c.D m₁) m₂ + a.1 m₁ (c.D m₂)) + (b.1 (c.D m₁) m₂ + b.1 m₁ (c.D m₂))
    simp only [Submodule.coe_add, add_apply_apply]; abel
  map_smul' r a := twoCocycle_ext fun m₁ m₂ ↦ by
    change (r • a).1 (c.D m₁) m₂ + (r • a).1 m₁ (c.D m₂) =
      r • (a.1 (c.D m₁) m₂ + a.1 m₁ (c.D m₂))
    simp only [Submodule.coe_smul, smul_apply_apply, smul_add]

private lemma codimOneDelta_apply {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) (ω₀ : twoCocycle K c.M (TrivialLieModule K c.M K))
    (m₁ m₂ : c.M) : (codimOneDelta c ω₀).1 m₁ m₂ = ω₀.1 (c.D m₁) m₂ + ω₀.1 m₁ (c.D m₂) := rfl

private lemma codimOneDelta_iter {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) (k : ℕ)
    (ω₀ : twoCocycle K c.M (TrivialLieModule K c.M K)) (m₁ m₂ : c.M) :
    (((codimOneDelta c)^[k]) ω₀).1 m₁ m₂ = ∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j) • ω₀.1 ((c.D^[j]) m₁) ((c.D^[k - j]) m₂) := by
  induction k generalizing m₁ m₂ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', codimOneDelta_apply, ih (c.D m₁) m₂, ih m₁ (c.D m₂)]
    let T (a b : ℕ) := ω₀.1 ((c.D^[a]) m₁) ((c.D^[b]) m₂)
    have h1 : (∑ j ∈ Finset.range (k + 1), (Nat.choose k j) • T (j + 1) (k - j)) =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j) •
          ω₀.1 ((c.D^[j]) (c.D m₁)) ((c.D^[k - j]) m₂) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← Function.iterate_succ_apply c.D j m₁]
    have h2 : (∑ j ∈ Finset.range (k + 1), (Nat.choose k j) • T j (k + 1 - j)) =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j) •
          ω₀.1 ((c.D^[j]) m₁) ((c.D^[k - j]) (c.D m₂)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [← Function.iterate_succ_apply c.D (k - j) m₂, Nat.sub_add_comm hjk]
    rw [← h1, ← h2,
      Finset.sum_range_succ' (fun j ↦ (Nat.choose (k + 1) j) • T j (k + 1 - j))]
    simp only [Nat.choose_zero_right, Nat.sub_zero]
    have hsucc : (∑ j ∈ Finset.range (k + 1),
          (Nat.choose (k + 1) (j + 1)) • T (j + 1) (k + 1 - (j + 1))) =
        (∑ j ∈ Finset.range (k + 1), (Nat.choose k j) • T (j + 1) (k - j)) +
          (∑ j ∈ Finset.range (k + 1), (Nat.choose k (j + 1)) • T (j + 1) (k - j)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Nat.succ_sub_succ, Nat.choose_succ_succ, add_nsmul]
    have hshift : (∑ j ∈ Finset.range (k + 1), (Nat.choose k j) • T j (k + 1 - j)) =
        1 • T 0 (k + 1) +
          ∑ j ∈ Finset.range (k + 1), (Nat.choose k (j + 1)) • T (j + 1) (k - j) := by
      rw [Finset.sum_range_succ' (fun j ↦ (Nat.choose k j) • T j (k + 1 - j)) k]
      simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.succ_sub_succ]
      rw [add_comm,
        Finset.sum_range_succ (fun j ↦ (Nat.choose k (j + 1)) • T (j + 1) (k - j)) k,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), zero_nsmul, add_zero, add_comm]
    rw [hsucc, hshift]; abel

private lemma codimOneDelta_two_mul_nilp {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) (ω₀ : twoCocycle K c.M (TrivialLieModule K c.M K)) :
    ((codimOneDelta c)^[2 * c.N_nilp]) ω₀ = 0 := by
  refine twoCocycle_ext fun m₁ m₂ ↦ ?_
  rw [codimOneDelta_iter]
  refine (Finset.sum_eq_zero fun j _ ↦ ?_).trans rfl
  by_cases hjN : c.N_nilp ≤ j
  · obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le hjN
    rw [Function.iterate_add_apply, c.D_iter_zero, map_zero, LinearMap.zero_apply, nsmul_zero]
  · obtain ⟨_, hd⟩ := Nat.exists_eq_add_of_le (by omega : c.N_nilp ≤ 2 * c.N_nilp - j)
    rw [hd, Function.iterate_add_apply, c.D_iter_zero, map_zero, nsmul_zero]

private def codimOneExtendCocycle {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) (ω₀ : twoCocycle K c.M (TrivialLieModule K c.M K))
    (α : c.M →ₗ[K] TrivialLieModule K c.M K)
    (hα : d₁₂Cocycle K c.M _ α = codimOneDelta c ω₀) :
    twoCocycle K C (TrivialLieModule K C K) :=
  let b0 : C →ₗ[K] C →ₗ[K] TrivialLieModule K C K :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (TrivialLieModule.equiv K C K).symm
            (TrivialLieModule.equiv K c.M K (ω₀.1 (c.projM x) (c.projM y)) -
              c.φ x * TrivialLieModule.equiv K c.M K (α (c.projM y)) +
              c.φ y * TrivialLieModule.equiv K c.M K (α (c.projM x)))
          map_add' := fun _ _ ↦ (TrivialLieModule.equiv K C K).injective <| by
            simp only [map_add, LinearEquiv.apply_symm_apply]; ring
          map_smul' := fun _ _ ↦ (TrivialLieModule.equiv K C K).injective <| by
            simp only [map_smul, smul_eq_mul, RingHom.id_apply, LinearEquiv.apply_symm_apply]
            ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ (TrivialLieModule.equiv K C K).injective <| by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
          LinearEquiv.apply_symm_apply]; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ (TrivialLieModule.equiv K C K).injective <| by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_eq_mul,
          RingHom.id_apply, LinearEquiv.apply_symm_apply]; ring }
  ⟨⟨b0, mem_twoCochain_iff.mpr fun x ↦ by
      change (TrivialLieModule.equiv K C K).symm _ = 0
      rw [twoCochain_alt, map_zero, zero_sub, neg_add_cancel, map_zero]⟩,
    (mem_twoCocycle_iff_of_trivial K C _ _).mpr fun x y z ↦ by
      have hδ_rel (m₁ m₂ : c.M) :
          TrivialLieModule.equiv K c.M K (ω₀.1 (c.D m₁) m₂) +
            TrivialLieModule.equiv K c.M K (ω₀.1 m₁ (c.D m₂)) =
          -TrivialLieModule.equiv K c.M K (α ⁅m₁, m₂⁆) := by
        have h := congrArg (fun q : twoCocycle K c.M _ ↦
          TrivialLieModule.equiv K c.M K (q.1 m₁ m₂)) hα
        rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, codimOneDelta_apply,
          map_add, map_neg] at h
        exact h.symm
      have hj := congrArg (TrivialLieModule.equiv K c.M K)
        ((mem_twoCocycle_iff_of_trivial K c.M _ ω₀.1).mp ω₀.2
          (c.projM x) (c.projM y) (c.projM z))
      rw [map_add] at hj
      have hb0 (u v : C) : TrivialLieModule.equiv K C K (b0 u v) =
          TrivialLieModule.equiv K c.M K (ω₀.1 (c.projM u) (c.projM v)) -
            c.φ u * TrivialLieModule.equiv K c.M K (α (c.projM v)) +
            c.φ v * TrivialLieModule.equiv K c.M K (α (c.projM u)) :=
        (TrivialLieModule.equiv K C K).apply_symm_apply _
      have hs : TrivialLieModule.equiv K c.M K (ω₀.1 (c.projM y) (c.D (c.projM x))) =
          -TrivialLieModule.equiv K c.M K (ω₀.1 (c.D (c.projM x)) (c.projM y)) := by
        rw [← map_neg, twoCochain_skew]
      apply (TrivialLieModule.equiv K C K).injective
      change TrivialLieModule.equiv K C K (b0 x ⁅y, z⁆) =
        TrivialLieModule.equiv K C K (b0 ⁅x, y⁆ z + b0 y ⁅x, z⁆)
      rw [map_add, hb0, hb0, hb0, codimOne_φ_lie, codimOne_φ_lie, codimOne_φ_lie,
        codimOne_projM_lie, codimOne_projM_lie, codimOne_projM_lie]
      simp only [zero_mul, sub_zero, add_zero, map_sub, map_add, map_smul, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have h12 := hδ_rel (c.projM x) (c.projM y)
      have h13 := hδ_rel (c.projM x) (c.projM z)
      have h23 := hδ_rel (c.projM y) (c.projM z)
      linear_combination hj - c.φ x * h23 + c.φ y * h13 - c.φ z * h12 + c.φ z * hs⟩

private lemma codimOneExtendCocycle_apply {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) (ω₀ : twoCocycle K c.M (TrivialLieModule K c.M K))
    (α : c.M →ₗ[K] TrivialLieModule K c.M K)
    (hα : d₁₂Cocycle K c.M _ α = codimOneDelta c ω₀) (x y : C) :
    TrivialLieModule.equiv K C K ((codimOneExtendCocycle c ω₀ α hα).1 x y) =
      TrivialLieModule.equiv K c.M K (ω₀.1 (c.projM x) (c.projM y)) -
        c.φ x * TrivialLieModule.equiv K c.M K (α (c.projM y)) +
        c.φ y * TrivialLieModule.equiv K c.M K (α (c.projM x)) :=
  (TrivialLieModule.equiv K C K).apply_symm_apply _

private noncomputable def codimOneDeltaH
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] (c : NilpotentCodimOne K C) :
    secondCohomology K c.M (TrivialLieModule K c.M K) →ₗ[K]
      secondCohomology K c.M (TrivialLieModule K c.M K) :=
  secondCohomologyLift K c.M _ ((secondCohomologyMk K c.M _).comp (codimOneDelta c)) fun f₀ ↦ by
    rw [LinearMap.comp_apply, secondCohomologyMk_eq_zero_iff]
    refine ⟨f₀.comp c.D, twoCocycle_ext fun m₁ m₂ ↦ ?_⟩
    simp only [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, codimOneDelta_apply,
      LinearMap.comp_apply, c.D_lie, map_add, neg_add]

private lemma codimOneDeltaH_mk
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] (c : NilpotentCodimOne K C)
    (ω₀ : twoCocycle K c.M (TrivialLieModule K c.M K)) :
    codimOneDeltaH c (secondCohomologyMk K c.M _ ω₀) =
      secondCohomologyMk K c.M _ (codimOneDelta c ω₀) := by
  rw [codimOneDeltaH, secondCohomologyLift_mk]; rfl

private lemma codimOneDeltaH_iter
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] (c : NilpotentCodimOne K C)
    (k : ℕ) (ω₀ : twoCocycle K c.M (TrivialLieModule K c.M K)) :
    ((codimOneDeltaH c)^[k]) (secondCohomologyMk K c.M _ ω₀) =
      secondCohomologyMk K c.M _ (((codimOneDelta c)^[k]) ω₀) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, codimOneDeltaH_mk c]
    exact congrArg (secondCohomologyMk K c.M _) (Function.iterate_succ_apply' _ _ _).symm

private def codimOneIncl {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    (c : NilpotentCodimOne K C) : c.M →ₗ⁅K⁆ C :=
  { toLinearMap := c.M.toSubmodule.subtype, map_lie' := rfl }

private noncomputable def codimOneRes
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] (c : NilpotentCodimOne K C) :
    secondCohomology K C (TrivialLieModule K C K) →ₗ[K]
      secondCohomology K c.M (TrivialLieModule K c.M K) :=
  secondCohomologyMap (trivialModMap K C c.M) (codimOneIncl c)

private lemma codimOneExtendCocycle_res
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] (c : NilpotentCodimOne K C)
    (ω₀ : twoCocycle K c.M (TrivialLieModule K c.M K))
    (α : c.M →ₗ[K] TrivialLieModule K c.M K)
    (hα : d₁₂Cocycle K c.M _ α = codimOneDelta c ω₀) :
    codimOneRes c (secondCohomologyMk K C _ (codimOneExtendCocycle c ω₀ α hα)) =
      secondCohomologyMk K c.M _ ω₀ := by
  rw [codimOneRes, secondCohomologyMap_mk]
  refine congrArg (secondCohomologyMk K c.M _) (twoCocycle_ext fun m₁ m₂ ↦ ?_)
  have hm1 : c.φ m₁.1 = 0 := by rw [← LinearMap.mem_ker, c.ker_eq]; exact m₁.2
  have hm2 : c.φ m₂.1 = 0 := by rw [← LinearMap.mem_ker, c.ker_eq]; exact m₂.2
  have hp1 : c.projM m₁.1 = m₁ := Subtype.ext (by simp [c.projM_coe, hm1])
  have hp2 : c.projM m₂.1 = m₂ := Subtype.ext (by simp [c.projM_coe, hm2])
  apply (TrivialLieModule.equiv K c.M K).injective
  rw [coe_twoCocycleMap, twoCochainMap_apply_apply, trivialModMap_apply]
  change TrivialLieModule.equiv K C K ((codimOneExtendCocycle c ω₀ α hα).1 m₁.1 m₂.1) = _
  rw [codimOneExtendCocycle_apply, hm1, hm2, hp1, hp2, zero_mul, sub_zero, zero_mul, add_zero]

private lemma two_le_finrank_of_ker_and_range_nontrivial
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) {v₀ : V} (hv₀ : v₀ ∈ LinearMap.ker f) (hv₀_ne : v₀ ≠ 0)
    {w₀ : W} (hw₀ : w₀ ∈ LinearMap.range f) (hw₀_ne : w₀ ≠ 0) :
    2 ≤ Module.finrank K V := by
  have h1 : 1 ≤ Module.finrank K (LinearMap.ker f) :=
    (Module.finrank_pos_iff (R := K)).mpr
      ⟨⟨⟨v₀, hv₀⟩, 0, fun h ↦ hv₀_ne (congrArg Subtype.val h)⟩⟩
  have h2 : 1 ≤ Module.finrank K (LinearMap.range f) :=
    (Module.finrank_pos_iff (R := K)).mpr
      ⟨⟨⟨w₀, hw₀⟩, 0, fun h ↦ hw₀_ne (congrArg Subtype.val h)⟩⟩
  exact Nat.le_trans (Nat.add_le_add h2 h1) (LinearMap.finrank_range_add_finrank_ker f).le

private lemma two_le_bettiNumber_two_of_codimOne
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (c : NilpotentCodimOne K C) (hM : 2 ≤ Module.finrank K c.M) :
    2 ≤ Module.finrank K (secondCohomology K C (TrivialLieModule K C K)) := by
  have _ : LieRing.IsNilpotent c.M := c.M_nilp
  have _ := Module.Finite.equiv (TrivialLieModule.equiv K C K).symm
  have _ : FiniteDimensional K (secondCohomology K C (TrivialLieModule K C K)) := inferInstance
  have _ := Module.Finite.equiv (TrivialLieModule.equiv K c.M K).symm
  have _ : FiniteDimensional K (secondCohomology K c.M (TrivialLieModule K c.M K)) :=
    inferInstance
  have hnotM : ¬ IsCocomplete K c.M :=
    not_isCocomplete_of_isNilpotent (K := K) (C := c.M) hM
  rw [isCocomplete_iff_subsingleton_secondCohomology, not_subsingleton_iff_nontrivial] at hnotM
  obtain ⟨ωker, hωker_ne, hωker_van⟩ := exists_nontrivial_ker_res_of_isNilpotent c (by omega)
  have hker_mem : secondCohomologyMk K C _ ωker ∈ LinearMap.ker (codimOneRes c) := by
    rw [LinearMap.mem_ker, codimOneRes, secondCohomologyMap_mk, secondCohomologyMk_eq_zero_iff]
    refine ⟨0, twoCocycle_ext fun m₁ m₂ ↦ ?_⟩
    rw [map_zero, coe_twoCocycleMap, twoCochainMap_apply_apply]
    have him (m : c.M) : codimOneIncl c m = m.1 := rfl
    rw [him, him, hωker_van m₁ m₂, map_zero]; rfl
  obtain ⟨x₀, hx₀_ne, hx₀_ker⟩ :=
    @exists_nonzero_ker_of_iterate_eq_zero K _ _ _ _ hnotM (codimOneDeltaH c) (2 * c.N_nilp)
      fun x ↦ by
        obtain ⟨ω₀, rfl⟩ := secondCohomologyMk_surjective K c.M _ x
        rw [codimOneDeltaH_iter c, codimOneDelta_two_mul_nilp, map_zero]
  obtain ⟨ω₀, rfl⟩ := secondCohomologyMk_surjective K c.M _ x₀
  rw [codimOneDeltaH_mk c, secondCohomologyMk_eq_zero_iff] at hx₀_ker
  obtain ⟨α, hα⟩ := hx₀_ker
  exact two_le_finrank_of_ker_and_range_nontrivial (codimOneRes c) hker_mem hωker_ne
    ⟨_, codimOneExtendCocycle_res c ω₀ α hα⟩ hx₀_ne

/-- **Remark 4.8 (Dixmier's theorem in degree 2, lower bound)**: every finite-dimensional
nilpotent Lie algebra of dimension at least `3` over an arbitrary field `K` satisfies
`b₂(C) ≥ 2`. -/
theorem two_le_bettiNumber_two_of_isNilpotent
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    [LieRing.IsNilpotent C] (hdim : 3 ≤ Module.finrank K C) : 2 ≤ bettiNumber K C 2 := by
  let c := mkNilpotentCodimOne (K := K) (C := C) (by omega)
  have hMr := c.M_finrank
  rw [bettiNumber_def,
    (cohomologyTwoEquivSecondCohomology K C (TrivialLieModule K C K)).finrank_eq]
  exact two_le_bettiNumber_two_of_codimOne c (by omega)

end NilpotentDixmier

section AlgorithmAndExamples

universe uK uC

/-- Space of closed 2-forms `Z²(C, K) = ker d₂`. -/
def closedTwoForms
    (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] :
    Submodule K (C [⋀^Fin 2]→ₗ[K] TrivialLieModule K C K) :=
  LinearMap.ker (d K C (TrivialLieModule K C K) 2)

/-- Space of exact 2-forms `B²(C, K) = im d₁`. -/
def exactTwoForms
    (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] :
    Submodule K (C [⋀^Fin 2]→ₗ[K] TrivialLieModule K C K) :=
  LinearMap.range (d K C (TrivialLieModule K C K) 1)

/-- **Algorithm 2**: a Lie algebra `C` over `K` is cocomplete if and only if every closed 2-form
is exact (`Z²(C, K) = B²(C, K)`). -/
theorem isCocomplete_iff_closed_eq_exact
    {K : Type uK} {C : Type uC} [Field K] [LieRing C] [LieAlgebra K C] :
    IsCocomplete K C ↔ closedTwoForms K C = exactTwoForms K C := by
  rw [isCocomplete_iff_subsingleton_secondCohomology, subsingleton_secondCohomology_iff]
  constructor
  · intro h
    refine le_antisymm ?_ (by rintro _ ⟨η, rfl⟩; exact d_d 1 η)
    intro ω hω
    let c : twoCocycle K C (TrivialLieModule K C K) :=
      ⟨twoCochainEquiv K C (TrivialLieModule K C K) ω,
        (mem_twoCocycle_iff K C (TrivialLieModule K C K) _).mpr <|
          LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
            change d₂₃ K C _ (twoCochainEquiv K C _ ω) _ _ _ = 0
            rw [d₂₃_twoCochainEquiv, LinearMap.mem_ker.mp hω]; rfl⟩
    obtain ⟨f, hf⟩ := h c
    refine ⟨(oneCochainEquiv K C (TrivialLieModule K C K)).symm f, ?_⟩
    apply (twoCochainEquiv K C (TrivialLieModule K C K)).injective
    rw [twoCochainEquiv_d_one, LinearEquiv.apply_symm_apply, ← coe_d₁₂Cocycle, hf]
  · intro h c
    let ω := (twoCochainEquiv K C (TrivialLieModule K C K)).symm c.1
    have hω : ω ∈ closedTwoForms K C := by
      rw [closedTwoForms, LinearMap.mem_ker]
      refine AlternatingMap.ext fun v ↦ ?_
      have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      rw [hv]
      change (d K C _ 2 ω) ![v 0, v 1, v 2] = 0
      rw [← d₂₃_twoCochainEquiv, (twoCochainEquiv K C _).apply_symm_apply,
        (mem_twoCocycle_iff K C (TrivialLieModule K C K) _).mp c.2]
      rfl
    rw [h] at hω; obtain ⟨η, hη⟩ := hω
    refine ⟨oneCochainEquiv K C _ η, Subtype.ext ?_⟩
    rw [coe_d₁₂Cocycle, ← twoCochainEquiv_d_one, hη, (twoCochainEquiv K C _).apply_symm_apply]

/-- The 4-dimensional solvable Lie algebra of **Example 4.9** (`ArXiv_Version.tex:808-827`)
with nonzero brackets `[e₁, e₄] = 2e₁`, `[e₂, e₄] = e₂`, `[e₃, e₄] = e₂ + e₃`. -/
@[ext]
structure Ex4_9 (K : Type*) where
  /-- Coordinate vector in `Fin 4 → K`. -/
  toFun : Fin 4 → K

section Ex4_9Instances

variable {K : Type*}

instance [Zero K] : Zero (Ex4_9 K) := ⟨⟨0⟩⟩
instance [Add K] : Add (Ex4_9 K) := ⟨fun a b ↦ ⟨a.toFun + b.toFun⟩⟩
instance [Neg K] : Neg (Ex4_9 K) := ⟨fun a ↦ ⟨-a.toFun⟩⟩
instance [Sub K] : Sub (Ex4_9 K) := ⟨fun a b ↦ ⟨a.toFun - b.toFun⟩⟩
instance [SMul ℕ K] : SMul ℕ (Ex4_9 K) := ⟨fun n a ↦ ⟨n • a.toFun⟩⟩
instance [SMul ℤ K] : SMul ℤ (Ex4_9 K) := ⟨fun z a ↦ ⟨z • a.toFun⟩⟩
instance [SMul K K] : SMul K (Ex4_9 K) := ⟨fun r a ↦ ⟨r • a.toFun⟩⟩

@[simp] private lemma ex4_9_zero [Zero K] (i : Fin 4) : (0 : Ex4_9 K).toFun i = 0 := rfl
@[simp] private lemma ex4_9_add [Add K] (a b : Ex4_9 K) (i : Fin 4) :
    (a + b).toFun i = a.toFun i + b.toFun i := rfl
@[simp] private lemma ex4_9_neg [Neg K] (a : Ex4_9 K) (i) : (-a).toFun i = -a.toFun i := rfl
@[simp] private lemma ex4_9_sub [Sub K] (a b : Ex4_9 K) (i : Fin 4) :
    (a - b).toFun i = a.toFun i - b.toFun i := rfl
@[simp] private lemma ex4_9_smul [SMul K K] (r : K) (a : Ex4_9 K) (i : Fin 4) :
    (r • a).toFun i = r • a.toFun i := rfl

instance [AddCommGroup K] : AddCommGroup (Ex4_9 K) where
  add_assoc _ _ _ := Ex4_9.ext (add_assoc _ _ _)
  zero_add _ := Ex4_9.ext (zero_add _)
  add_zero _ := Ex4_9.ext (add_zero _)
  nsmul n a := n • a
  nsmul_zero a := Ex4_9.ext (AddMonoid.nsmul_zero a.toFun)
  nsmul_succ n a := Ex4_9.ext (AddMonoid.nsmul_succ n a.toFun)
  zsmul z a := z • a
  zsmul_zero' a := Ex4_9.ext (SubNegMonoid.zsmul_zero' a.toFun)
  zsmul_succ' n a := Ex4_9.ext (SubNegMonoid.zsmul_succ' n a.toFun)
  zsmul_neg' n a := Ex4_9.ext (SubNegMonoid.zsmul_neg' n a.toFun)
  neg_add_cancel _ := Ex4_9.ext (neg_add_cancel _)
  add_comm _ _ := Ex4_9.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Ex4_9.ext (sub_eq_add_neg _ _)

instance [CommRing K] : Module K (Ex4_9 K) where
  one_smul _ := Ex4_9.ext (one_smul K _)
  mul_smul _ _ _ := Ex4_9.ext (mul_smul _ _ _)
  smul_zero _ := Ex4_9.ext (smul_zero _)
  smul_add _ _ _ := Ex4_9.ext (smul_add _ _ _)
  add_smul _ _ _ := Ex4_9.ext (add_smul _ _ _)
  zero_smul _ := Ex4_9.ext (zero_smul K _)

instance [CommRing K] : Bracket (Ex4_9 K) (Ex4_9 K) where
  bracket a b := ⟨![2 * (a.toFun 0 * b.toFun 3 - a.toFun 3 * b.toFun 0),
    (a.toFun 1 * b.toFun 3 - a.toFun 3 * b.toFun 1) +
      (a.toFun 2 * b.toFun 3 - a.toFun 3 * b.toFun 2),
    a.toFun 2 * b.toFun 3 - a.toFun 3 * b.toFun 2, 0]⟩

@[simp] private lemma ex4_9_lie [CommRing K] (a b : Ex4_9 K) :
    ⁅a, b⁆ = ⟨![2 * (a.toFun 0 * b.toFun 3 - a.toFun 3 * b.toFun 0),
      (a.toFun 1 * b.toFun 3 - a.toFun 3 * b.toFun 1) +
        (a.toFun 2 * b.toFun 3 - a.toFun 3 * b.toFun 2),
      a.toFun 2 * b.toFun 3 - a.toFun 3 * b.toFun 2, 0]⟩ := rfl

instance [CommRing K] : LieRing (Ex4_9 K) where
  add_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_add _ _ _ := by ext i; fin_cases i <;> simp <;> ring
  lie_self _ := by ext i; fin_cases i <;> simp <;> ring
  leibniz_lie _ _ _ := by ext i; fin_cases i <;> simp <;> ring

instance [CommRing K] : LieAlgebra K (Ex4_9 K) where
  lie_smul _ _ _ := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

end Ex4_9Instances

/-- Wedge product `α ∧ β` as an alternating 2-form `C [⋀^Fin 2]→ₗ[K] TrivialLieModule K C K`. -/
def wedgeForm
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] (α β : C →ₗ[K] K) :
    C [⋀^Fin 2]→ₗ[K] TrivialLieModule K C K :=
  { toFun := fun v ↦ (TrivialLieModule.equiv K C K).symm (α (v 0) * β (v 1) - β (v 0) * α (v 1))
    map_update_add' := fun m i x y ↦ (TrivialLieModule.equiv K C K).injective <| by
      fin_cases i <;>
        simp [Function.update_self, Function.update_of_ne] <;> ring
    map_update_smul' := fun m i c x ↦ (TrivialLieModule.equiv K C K).injective <| by
      fin_cases i <;>
        simp [Function.update_self, Function.update_of_ne, smul_eq_mul] <;> ring
    map_eq_zero_of_eq' := fun v i j hv hij ↦ (TrivialLieModule.equiv K C K).injective <| by
      have hfin : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
      rw [map_zero, LinearEquiv.apply_symm_apply]
      rcases hfin i with rfl | rfl <;> rcases hfin j with rfl | rfl
      · exact absurd rfl hij
      · rw [hv]; ring
      · rw [hv]; ring
      · exact absurd rfl hij }

private lemma wedgeForm_apply
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] (α β : C →ₗ[K] K) (x y : C) :
    TrivialLieModule.equiv K C K (wedgeForm α β ![x, y]) = α x * β y - β x * α y :=
  (TrivialLieModule.equiv K C K).apply_symm_apply _

/-- Standard basis vector `e_i` of `Ex4_9 K` (`i : Fin 4`). -/
def ex4_9Basis (K : Type*) [CommRing K] (i : Fin 4) : Ex4_9 K := ⟨Pi.single i 1⟩

/-- Coordinate dual functional `e_i^*` of `Ex4_9 K` (`i : Fin 4`). -/
def ex4_9Dual (K : Type*) [CommRing K] (i : Fin 4) : Ex4_9 K →ₗ[K] K where
  toFun a := a.toFun i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma ex4_9Dual_apply {K : Type*} [CommRing K] (i : Fin 4) (a : Ex4_9 K) :
    ex4_9Dual K i a = a.toFun i := rfl

private lemma ex4_9_eq_sum {K : Type*} [Field K] (a : Ex4_9 K) :
    a = ∑ i : Fin 4, a.toFun i • ex4_9Basis K i := by
  ext j; fin_cases j <;> simp [ex4_9Basis, Fin.sum_univ_four]

private lemma wedgeForm_ex4_9_eval {K : Type*} [Field K] (a b i j : Fin 4) :
    wedgeForm (ex4_9Dual K a) (ex4_9Dual K b) ![ex4_9Basis K i, ex4_9Basis K j] =
      (TrivialLieModule.equiv K (Ex4_9 K) K).symm
        ((if i = a then 1 else 0) * (if j = b then 1 else 0) -
          (if i = b then 1 else 0) * (if j = a then 1 else 0)) := by
  simp [wedgeForm, ex4_9Dual, ex4_9Basis, Pi.single_apply, eq_comm]

/-- **Example 4.9 (`B²`)**: when `2 ≠ 0` in `K`, the exact 2-forms of `Ex4_9 K` equal
`span {e₁* ∧ e₄*, e₂* ∧ e₄*, e₃* ∧ e₄*}`. -/
theorem exactTwoForms_ex4_9 {K : Type*} [Field K] [NeZero (2 : K)] :
    exactTwoForms K (Ex4_9 K) = Submodule.span K
      {wedgeForm (ex4_9Dual K 0) (ex4_9Dual K 3),
       wedgeForm (ex4_9Dual K 1) (ex4_9Dual K 3),
       wedgeForm (ex4_9Dual K 2) (ex4_9Dual K 3)} := by
  let ω₁₄ := wedgeForm (ex4_9Dual K 0) (ex4_9Dual K 3)
  let ω₂₄ := wedgeForm (ex4_9Dual K 1) (ex4_9Dual K 3)
  let ω₃₄ := wedgeForm (ex4_9Dual K 2) (ex4_9Dual K 3)
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have hd_eq (η : Ex4_9 K [⋀^Fin 1]→ₗ[K] TrivialLieModule K (Ex4_9 K) K) :
      d K (Ex4_9 K) _ 1 η =
        (-(2 : K) * TrivialLieModule.equiv K _ K (η ![ex4_9Basis K 0])) • ω₁₄ +
        (-TrivialLieModule.equiv K _ K (η ![ex4_9Basis K 1])) • ω₂₄ +
        (-TrivialLieModule.equiv K _ K (η ![ex4_9Basis K 1]) -
          TrivialLieModule.equiv K _ K (η ![ex4_9Basis K 2])) • ω₃₄ := by
    apply (twoCochainEquiv K (Ex4_9 K) (TrivialLieModule K (Ex4_9 K) K)).injective
    apply twoCochain_ext; intro x y
    rw [twoCochainEquiv_d_one, d₁₂_apply_apply_ofTrivial, oneCochainEquiv_apply]
    change -η ![⁅x, y⁆] = _
    have hbr : ⁅x, y⁆ = (2 * (x.toFun 0 * y.toFun 3 - x.toFun 3 * y.toFun 0)) • ex4_9Basis K 0 +
        ((x.toFun 1 * y.toFun 3 - x.toFun 3 * y.toFun 1) +
          (x.toFun 2 * y.toFun 3 - x.toFun 3 * y.toFun 2)) • ex4_9Basis K 1 +
        (x.toFun 2 * y.toFun 3 - x.toFun 3 * y.toFun 2) • ex4_9Basis K 2 := by
      ext i; fin_cases i <;> simp [ex4_9Basis]
    have hupd (z : Ex4_9 K) : Function.update ![0] (0 : Fin 1) z = ![z] :=
      funext fun i ↦ by fin_cases i; rfl
    have hη_lin (a b : Ex4_9 K) : η ![a + b] = η ![a] + η ![b] := by
      simpa [hupd] using η.map_update_add ![0] 0 a b
    have hη_smul (r : K) (a : Ex4_9 K) : η ![r • a] = r • η ![a] := by
      simpa [hupd] using η.map_update_smul ![0] 0 r a
    apply (TrivialLieModule.equiv K (Ex4_9 K) K).injective
    simp only [hbr, hη_lin, hη_smul, map_neg, map_add, map_smul, add_apply_apply,
      smul_apply_apply, twoCochainEquiv_apply, ω₁₄, ω₂₄, ω₃₄, wedgeForm_apply, ex4_9Dual_apply,
      smul_eq_mul]
    ring
  refine le_antisymm ?_ ?_
  · rintro _ ⟨η, rfl⟩; rw [hd_eq η]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by left; rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by right; left; rfl))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by right; right; rfl)))
  · let d (i : Fin 4) :=
      (TrivialLieModule.equiv K (Ex4_9 K) K).symm.toLinearMap.comp (ex4_9Dual K i)
    rw [Submodule.span_le]; rintro _ (rfl | rfl | rfl)
    · refine ⟨(oneCochainEquiv K (Ex4_9 K) _).symm ((-(2 : K)⁻¹) • d 0), ?_⟩
      rw [hd_eq]; simp [d, oneCochainEquiv_symm_apply, ex4_9Dual, ex4_9Basis, mul_inv_cancel₀ h2]
      rfl
    · refine ⟨(oneCochainEquiv K (Ex4_9 K) _).symm (-d 1 + d 2), ?_⟩
      rw [hd_eq]; simp [d, oneCochainEquiv_symm_apply, ex4_9Dual, ex4_9Basis]; rfl
    · refine ⟨(oneCochainEquiv K (Ex4_9 K) _).symm (-d 2), ?_⟩
      rw [hd_eq]; simp [d, oneCochainEquiv_symm_apply, ex4_9Dual, ex4_9Basis]; rfl

private lemma ex4_9_wedge_decomp {K : Type*} [Field K]
    (ω : Ex4_9 K [⋀^Fin 2]→ₗ[K] TrivialLieModule K (Ex4_9 K) K)
    (hc01 : twoCochainEquiv K (Ex4_9 K) _ ω (ex4_9Basis K 0) (ex4_9Basis K 1) = 0)
    (hc02 : twoCochainEquiv K (Ex4_9 K) _ ω (ex4_9Basis K 0) (ex4_9Basis K 2) = 0)
    (hc12 : twoCochainEquiv K (Ex4_9 K) _ ω (ex4_9Basis K 1) (ex4_9Basis K 2) = 0) :
    ω = TrivialLieModule.equiv K _ K (ω ![ex4_9Basis K 0, ex4_9Basis K 3]) •
        wedgeForm (ex4_9Dual K 0) (ex4_9Dual K 3) +
      TrivialLieModule.equiv K _ K (ω ![ex4_9Basis K 1, ex4_9Basis K 3]) •
        wedgeForm (ex4_9Dual K 1) (ex4_9Dual K 3) +
      TrivialLieModule.equiv K _ K (ω ![ex4_9Basis K 2, ex4_9Basis K 3]) •
        wedgeForm (ex4_9Dual K 2) (ex4_9Dual K 3) := by
  let W := twoCochainEquiv K (Ex4_9 K) (TrivialLieModule K (Ex4_9 K) K) ω
  let ω' := TrivialLieModule.equiv K _ K (ω ![ex4_9Basis K 0, ex4_9Basis K 3]) •
      wedgeForm (ex4_9Dual K 0) (ex4_9Dual K 3) +
    TrivialLieModule.equiv K _ K (ω ![ex4_9Basis K 1, ex4_9Basis K 3]) •
      wedgeForm (ex4_9Dual K 1) (ex4_9Dual K 3) +
    TrivialLieModule.equiv K _ K (ω ![ex4_9Basis K 2, ex4_9Basis K 3]) •
      wedgeForm (ex4_9Dual K 2) (ex4_9Dual K 3)
  let W' := twoCochainEquiv K (Ex4_9 K) (TrivialLieModule K (Ex4_9 K) K) ω'
  have hbasis (i j : Fin 4) : W (ex4_9Basis K i) (ex4_9Basis K j) =
      W' (ex4_9Basis K i) (ex4_9Basis K j) := by
    have hfin (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    apply (TrivialLieModule.equiv K (Ex4_9 K) K).injective
    rcases hfin i with rfl | rfl | rfl | rfl <;>
      rcases hfin j with rfl | rfl | rfl | rfl <;>
      simp only [W', ω', map_add, map_smul, add_apply_apply, smul_apply_apply,
        twoCochainEquiv_apply, wedgeForm_ex4_9_eval, LinearEquiv.apply_symm_apply,
        smul_eq_mul] <;>
      (first
        | rw [twoCochain_alt W, map_zero]
        | rw [hc01, map_zero] | rw [hc02, map_zero] | rw [hc12, map_zero]
        | rw [← twoCochain_skew W, hc01, neg_zero, map_zero]
        | rw [← twoCochain_skew W, hc02, neg_zero, map_zero]
        | rw [← twoCochain_skew W, hc12, neg_zero, map_zero]
        | rw [twoCochainEquiv_apply ω (ex4_9Basis K 0) (ex4_9Basis K 3)]
        | rw [twoCochainEquiv_apply ω (ex4_9Basis K 1) (ex4_9Basis K 3)]
        | rw [twoCochainEquiv_apply ω (ex4_9Basis K 2) (ex4_9Basis K 3)]
        | rw [← twoCochain_skew W, twoCochainEquiv_apply, map_neg]) <;>
      simp
  apply (twoCochainEquiv K (Ex4_9 K) (TrivialLieModule K (Ex4_9 K) K)).injective
  apply twoCochain_ext; intro x y
  change W x y = W' x y
  conv_lhs => rw [ex4_9_eq_sum x, ex4_9_eq_sum y]
  conv_rhs => rw [ex4_9_eq_sum x, ex4_9_eq_sum y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hbasis]

/-- **Example 4.9 (`Z²`)**: when `2 ≠ 0` and `3 ≠ 0` in `K`, the closed 2-forms of `Ex4_9 K`
equal `span {e₁* ∧ e₄*, e₂* ∧ e₄*, e₃* ∧ e₄*}`. -/
theorem closedTwoForms_ex4_9 {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)] :
    closedTwoForms K (Ex4_9 K) = Submodule.span K
      {wedgeForm (ex4_9Dual K 0) (ex4_9Dual K 3),
       wedgeForm (ex4_9Dual K 1) (ex4_9Dual K 3),
       wedgeForm (ex4_9Dual K 2) (ex4_9Dual K 3)} := by
  rw [← exactTwoForms_ex4_9]
  refine le_antisymm ?_ (fun ω hω ↦ by rcases hω with ⟨η, rfl⟩; exact d_d 1 η)
  intro ω hω
  rw [closedTwoForms, LinearMap.mem_ker] at hω
  let B := ex4_9Basis K
  let W := twoCochainEquiv K (Ex4_9 K) (TrivialLieModule K (Ex4_9 K) K) ω
  have hd_val (i j k : Fin 4) :
      -(W ⁅B i, B j⁆ (B k)) + W ⁅B i, B k⁆ (B j) - W ⁅B j, B k⁆ (B i) = 0 := by
    have hv := congrArg (fun f ↦ f ![B i, B j, B k]) hω
    rw [← d₂₃_twoCochainEquiv, d₂₃_apply] at hv
    simpa [W, trivial_lie_zero] using hv
  have hbr03 : ⁅B 0, B 3⁆ = (2 : K) • B 0 := by ext t; fin_cases t <;> simp [B, ex4_9Basis]
  have hbr13 : ⁅B 1, B 3⁆ = B 1 := by ext t; fin_cases t <;> simp [B, ex4_9Basis]
  have hbr23 : ⁅B 2, B 3⁆ = B 1 + B 2 := by ext t; fin_cases t <;> simp [B, ex4_9Basis]
  have hbr01 : ⁅B 0, B 1⁆ = 0 := by ext t; fin_cases t <;> simp [B, ex4_9Basis]
  have hbr02 : ⁅B 0, B 2⁆ = 0 := by ext t; fin_cases t <;> simp [B, ex4_9Basis]
  have hbr12 : ⁅B 1, B 2⁆ = 0 := by ext t; fin_cases t <;> simp [B, ex4_9Basis]
  have hc01 : W (B 0) (B 1) = 0 := by
    have h := hd_val 0 1 3
    rw [hbr01, hbr03, hbr13, map_zero, LinearMap.zero_apply, neg_zero, zero_add, map_smul,
      LinearMap.smul_apply, ← twoCochain_skew W (B 0) (B 1), sub_neg_eq_add] at h
    have h' := congrArg (TrivialLieModule.equiv K (Ex4_9 K) K) h
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at h'
    exact (TrivialLieModule.equiv K (Ex4_9 K) K).injective <| by
      rw [map_zero]; exact (mul_eq_zero.mp
        (by linear_combination h' : (3 : K) * _ = 0)).resolve_left (NeZero.ne 3)
  have hc02 : W (B 0) (B 2) = 0 := by
    have h := hd_val 0 2 3
    rw [hbr02, hbr03, hbr23, map_zero, LinearMap.zero_apply, neg_zero, zero_add, map_smul,
      LinearMap.smul_apply, map_add, LinearMap.add_apply, ← twoCochain_skew W (B 0) (B 1),
      hc01, neg_zero, zero_add, ← twoCochain_skew W (B 0) (B 2), sub_neg_eq_add] at h
    have h' := congrArg (TrivialLieModule.equiv K (Ex4_9 K) K) h
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at h'
    exact (TrivialLieModule.equiv K (Ex4_9 K) K).injective <| by
      rw [map_zero]; exact (mul_eq_zero.mp
        (by linear_combination h' : (3 : K) * _ = 0)).resolve_left (NeZero.ne 3)
  have hc12 : W (B 1) (B 2) = 0 := by
    have h := hd_val 1 2 3
    rw [hbr12, hbr13, hbr23, map_zero, LinearMap.zero_apply, neg_zero, zero_add,
      map_add, LinearMap.add_apply, twoCochain_alt W (B 1), zero_add,
      ← twoCochain_skew W (B 1) (B 2), sub_neg_eq_add] at h
    have h' := congrArg (TrivialLieModule.equiv K (Ex4_9 K) K) h
    simp only [map_add, map_zero] at h'
    exact (TrivialLieModule.equiv K (Ex4_9 K) K).injective <| by
      rw [map_zero]; exact (mul_eq_zero.mp
        (by linear_combination h' : (2 : K) * _ = 0)).resolve_left (NeZero.ne 2)
  rw [ex4_9_wedge_decomp ω hc01 hc02 hc12, exactTwoForms_ex4_9]
  exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by left; rfl)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by right; left; rfl))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by right; right; rfl)))

/-- **Example 4.9**: over any field `K` with `2 ≠ 0` and `3 ≠ 0`, `Ex4_9 K` is cocomplete. -/
theorem isCocomplete_ex4_9 {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)] :
    IsCocomplete K (Ex4_9 K) :=
  isCocomplete_iff_closed_eq_exact.mpr (closedTwoForms_ex4_9.trans exactTwoForms_ex4_9.symm)

private theorem isCocomplete_of_finrank_le_one
    {K C : Type*} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C]
    (h : Module.finrank K C ≤ 1) : IsCocomplete K C := by
  rw [isCocomplete_iff_subsingleton_secondCohomology, subsingleton_secondCohomology_iff]
  intro c
  refine ⟨0, twoCocycle_ext fun x y ↦ ?_⟩
  rw [map_zero]
  change 0 = c.1 x y
  rcases Nat.eq_zero_or_pos (Module.finrank K C) with h0 | hpos
  · have hsub : Subsingleton C := (Module.finrank_zero_iff (R := K)).mp h0
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
  · have h1 : Module.finrank K C = 1 := by omega
    let b := Module.finBasisOfFinrankEq K C h1
    have hx : x = b.repr x 0 • b 0 := by
      conv_lhs => rw [← b.sum_repr x]; simp [Fin.sum_univ_one]
    have hy : y = b.repr y 0 • b 0 := by
      conv_lhs => rw [← b.sum_repr y]; simp [Fin.sum_univ_one]
    conv_rhs => rw [hx, hy]
    rw [map_smul, map_smul, LinearMap.smul_apply, twoCochain_alt, smul_zero, smul_zero]

/-- **Table 2**: the 2-dimensional nonabelian Lie algebra `TauCeti.LieAlgebra.AffineLine K` is
cocomplete over any field `K`. -/
theorem isCocomplete_affineLine {K : Type*} [Field K] :
    IsCocomplete K (TauCeti.LieAlgebra.AffineLine K) := by
  rw [isCocomplete_iff_subsingleton_secondCohomology, subsingleton_secondCohomology_iff]
  intro c
  let d := TauCeti.LieAlgebra.AffineLine.dilation K
  let t := TauCeti.LieAlgebra.AffineLine.translation K
  let f : oneCochain K (TauCeti.LieAlgebra.AffineLine K)
      (TrivialLieModule K (TauCeti.LieAlgebra.AffineLine K) K) :=
    { toFun := fun u ↦ u.2 • c.1 t d
      map_add' := fun u v ↦ by simp only [Prod.snd_add, add_smul]
      map_smul' := fun r u ↦ by simp only [Prod.smul_snd, smul_eq_mul, mul_smul]; rfl }
  refine ⟨f, twoCocycle_ext fun u v ↦ ?_⟩
  have hde (w : TauCeti.LieAlgebra.AffineLine K) : w = w.1 • d + w.2 • t :=
    TauCeti.LieAlgebra.AffineLine.ext
      (by simp [d, t, TauCeti.LieAlgebra.AffineLine.fst_dilation,
        TauCeti.LieAlgebra.AffineLine.fst_translation])
      (by simp [d, t, TauCeti.LieAlgebra.AffineLine.snd_dilation,
        TauCeti.LieAlgebra.AffineLine.snd_translation])
  have hc : c.1 u v = (u.1 * v.2 - u.2 * v.1) • c.1 d t := by
    conv_lhs => rw [hde u, hde v]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      twoCochain_alt c.1, smul_zero, add_zero, zero_add, ← twoCochain_skew c.1 d t,
      smul_neg, smul_smul]
    rw [sub_eq_add_neg, add_smul, neg_smul, mul_comm v.1 u.2, mul_comm v.2 u.1]; abel
  rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, hc]
  simp [f, TauCeti.LieAlgebra.AffineLine.snd_lie, ← twoCochain_skew c.1 d t]

/-- **Table 2**: over any field `K` of characteristic zero, `sl₂(K)` is cocomplete. -/
theorem isCocomplete_slFinTwo {K : Type*} [Field K] [CharZero K] :
    IsCocomplete K (SpecialLinear.sl (Fin 2) K) := by
  have _ := TauCeti.instHasTrivialRadicalSl K (Fin 2)
  have _ := HasTrivialRadical.instIsKilling K (SpecialLinear.sl (Fin 2) K)
  have _ := IsKilling.instSemisimple K (SpecialLinear.sl (Fin 2) K)
  exact isCocomplete_of_isSemisimple

/-- **Table 2**: over any field `K` of characteristic zero (in particular `ℝ`), `so₃(K)` is
cocomplete. -/
theorem isCocomplete_so3 {K : Type*} [Field K] [CharZero K] :
    IsCocomplete K (Orthogonal.so (Fin 3) K) := by
  have _ := TauCeti.hasTrivialRadical_so (l := Fin 3) K (by simp)
  have _ := HasTrivialRadical.instIsKilling K (Orthogonal.so (Fin 3) K)
  have _ := IsKilling.instSemisimple K (Orthogonal.so (Fin 3) K)
  exact isCocomplete_of_isSemisimple

/-- **Table 2**: over any field `K` of characteristic zero, `sl₂(K) ⊕ K` is cocomplete. -/
theorem isCocomplete_slFinTwo_prod_field {K : Type*} [Field K] [CharZero K] :
    IsCocomplete K (SpecialLinear.sl (Fin 2) K × AbelianLie K) := by
  have _ := TauCeti.instHasTrivialRadicalSl K (Fin 2)
  have _ := HasTrivialRadical.instIsKilling K (SpecialLinear.sl (Fin 2) K)
  have _ : FiniteDimensional K (AbelianLie K) := Module.Finite.equiv (AbelianLie.linearEquiv K K)
  have h1 : IsCocomplete K (AbelianLie K) := isCocomplete_of_finrank_le_one
    (by rw [← (AbelianLie.linearEquiv K K).finrank_eq, Module.finrank_self])
  exact isCocomplete_prod_iff.mpr ⟨isCocomplete_slFinTwo, h1,
    Or.inl (TauCeti.derivedSeries_one_eq_top_of_isKilling K _)⟩

/-- **Table 2**: `so₃(ℝ) ⊕ ℝ` is cocomplete. -/
theorem isCocomplete_so3_prod_real :
    IsCocomplete ℝ (Orthogonal.so (Fin 3) ℝ × AbelianLie ℝ) := by
  have _ := TauCeti.hasTrivialRadical_so (l := Fin 3) ℝ (by simp)
  have _ := HasTrivialRadical.instIsKilling ℝ (Orthogonal.so (Fin 3) ℝ)
  have _ : FiniteDimensional ℝ (AbelianLie ℝ) := Module.Finite.equiv (AbelianLie.linearEquiv ℝ ℝ)
  have h1 : IsCocomplete ℝ (AbelianLie ℝ) := isCocomplete_of_finrank_le_one
    (by rw [← (AbelianLie.linearEquiv ℝ ℝ).finrank_eq, Module.finrank_self])
  exact isCocomplete_prod_iff.mpr ⟨isCocomplete_so3, h1,
    Or.inl (TauCeti.derivedSeries_one_eq_top_of_isKilling ℝ _)⟩

end AlgorithmAndExamples

end Papers.arxiv_2511_12531
