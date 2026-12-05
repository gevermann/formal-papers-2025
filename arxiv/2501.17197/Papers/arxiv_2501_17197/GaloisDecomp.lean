module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morton E. Harris, "A Classification of the
   Isomorphism Types of Indecomposable and Simple Modules that Refines the Green Theory in
   Finite Group Modular Representation Theory", arXiv:2501.17197 (v5),
   https://arxiv.org/abs/2501.17197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Papers.arxiv_2501_17197.Defs

import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Galois Decomposition, Krull–Schmidt Corollaries, Semisimplicity, and Green Compatibility

This module establishes the Galois-theoretic and modular representation-theoretic infrastructure
underlying Morton E. Harris's classification in `arXiv:2501.17197v5`:

- Scalar restriction of base change (`repRestrictScalarsBaseChangeIso`), Galois-twist invariance of
  base change (`repAutTwistBaseChangeIso`), and the Galois decomposition of base change of scalar
  restriction (`repBaseChangeRestrictScalarsIso`).
- Krull–Schmidt corollaries on `Rep.{u} K G` (`exists_iso_biproduct_const_of_retract`,
  `retract_of_retract_const_biproduct`, `exists_indecomposable_retract_of_not_isZero`).
- Preservation of simplicity and semisimplicity under scalar restriction and Galois extension
  (`simple_of_retract_repRestrictScalars_of_simple`,
  `isSemisimple_repBaseChange_of_simple_of_isGalois`, `simple_of_retract_repBaseChange_of_simple`,
  `simple_of_simple_repBaseChange`).
- Relative projectivity and Green source / Green correspondent compatibility under base change and
  scalar restriction (`isRelProjective_repBaseChange`, `isRelProjective_repRestrictScalars`,
  `greenCorrespondent_isGreenSource`, `exists_normalizerConj_retract_baseChange_source`,
  `retract_baseChange_greenCorrespondent`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct MonoidAlgebra Pointwise

namespace Papers.arxiv_2501_17197

universe u

noncomputable section

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-! ### Scalar restriction, base change, and Galois decomposition -/

section GaloisIsos

variable {K L G : Type u} [Field K] [Field L] [Group G] [Algebra K L]

/-- For a finite field extension `L / K` and `V : Rep.{u} K G`, restricting scalars of `L ⊗[K] V`
yields a biproduct of `[L : K]` copies of `V`. -/
def repRestrictScalarsBaseChangeIso [FiniteDimensional K L] (V : Rep.{u} K G) :
    (repRestrictScalars K).obj ((repBaseChange L).obj V) ≅
      biproduct (fun _ : Fin (Module.finrank K L) ↦ V) := by
  let d := Module.finrank K L
  let b : Module.Basis (Fin d) K L := Module.finBasis K L
  let ιMap (i : Fin d) : V ⟶ (repRestrictScalars K).obj ((repBaseChange L).obj V) :=
    Rep.ofHom (X := V) (Y := (repRestrictScalars K).obj ((repBaseChange L).obj V))
      { toFun := fun v ↦ (⟨b i ⊗ₜ[K] v⟩ : ResCarrier K L (L ⊗[K] V.V))
        map_add' := fun v₁ v₂ ↦ ResCarrier.ext (TensorProduct.tmul_add (b i) v₁ v₂)
        map_smul' := fun k v ↦ ResCarrier.ext (by
          change b i ⊗ₜ[K] (k • v) = algebraMap K L k • (b i ⊗ₜ[K] v)
          rw [← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul', smul_eq_mul])
        isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ ResCarrier.ext (by
          change b i ⊗ₜ[K] V.ρ g v = (Representation.baseChange L V.ρ g) (b i ⊗ₜ[K] v)
          rw [Representation.baseChange_apply, LinearMap.baseChange_tmul]) }
  let πLin (i : Fin d) : L ⊗[K] V.V →ₗ[K] V.V :=
    (TensorProduct.lid K V.V).toLinearMap.comp (TensorProduct.map (b.coord i) LinearMap.id)
  have hπ_tmul (i : Fin d) (a : L) (v : V.V) : πLin i (a ⊗ₜ[K] v) = b.coord i a • v := by
    simp [πLin]
  let πMap (i : Fin d) : (repRestrictScalars K).obj ((repBaseChange L).obj V) ⟶ V :=
    Rep.ofHom (X := (repRestrictScalars K).obj ((repBaseChange L).obj V)) (Y := V)
      { toFun := fun (x : ResCarrier K L (L ⊗[K] V.V)) ↦ πLin i x.val
        map_add' := fun (x y : ResCarrier K L (L ⊗[K] V.V)) ↦ map_add (πLin i) x.val y.val
        map_smul' := fun k (x : ResCarrier K L (L ⊗[K] V.V)) ↦ by
          change πLin i (algebraMap K L k • x.val) = k • πLin i x.val
          rw [algebraMap_smul, map_smul]
        isIntertwining' := fun g ↦ LinearMap.ext fun (x : ResCarrier K L (L ⊗[K] V.V)) ↦ by
          change πLin i ((Representation.baseChange L V.ρ g) x.val) = V.ρ g (πLin i x.val)
          induction x.val using TensorProduct.inductionOn with
          | tmul a v =>
            rw [Representation.baseChange_apply, LinearMap.baseChange_tmul, hπ_tmul, hπ_tmul,
              map_smul]
          | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz] }
  have hsame (i : Fin d) : ιMap i ≫ πMap i = 𝟙 V := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_))
    change πLin i (b i ⊗ₜ[K] v) = v
    rw [hπ_tmul, b.coord_apply, b.repr_self, Finsupp.single_eq_same, one_smul]
  have hne {i j : Fin d} (hij : i ≠ j) : ιMap i ≫ πMap j = 0 := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v ↦ ?_))
    change πLin j (b i ⊗ₜ[K] v) = 0
    rw [hπ_tmul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hij.symm, zero_smul]
  refine ⟨biproduct.lift πMap, biproduct.desc ιMap, ?_, ?_⟩
  · rw [biproduct.lift_desc]
    refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
    refine ResCarrier.ext ?_
    have hsum_val (s : Finset (Fin d)) :
        ((∑ j ∈ s, πMap j ≫ ιMap j).hom x).val = ∑ j ∈ s, b j ⊗ₜ[K] πLin j x.val := by
      classical
      induction s using Finset.induction_on with
      | empty => simp; rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Rep.add_hom, Finset.sum_insert ha]
        exact congrArg (b a ⊗ₜ[K] πLin a x.val + ·) ih
    change ((∑ j : Fin d, πMap j ≫ ιMap j).hom x).val = x.val
    rw [hsum_val]
    let y : L ⊗[K] V.V := x.val
    change ∑ j : Fin d, b j ⊗ₜ[K] πLin j y = y
    induction y using TensorProduct.inductionOn with
    | tmul a v =>
      simp_rw [hπ_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, b.coord_apply]
      rw [b.sum_repr a]
    | add y z hy hz =>
      simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hy, hz]
  · refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp,
      biproduct.ι_π]
    split_ifs with hij
    · subst hij; exact hsame i
    · exact hne hij

/-- Base change `L ⊗[K] V` is invariant under twisting by any `σ : L ≃ₐ[K] L`. -/
def repAutTwistBaseChangeIso (σ : L ≃ₐ[K] L) (V : Rep.{u} K G) :
    (repAutTwist σ.toRingEquiv).obj ((repBaseChange L).obj V) ≅ (repBaseChange L).obj V :=
  let φ : L ⊗[K] V.V ≃ₗ[K] L ⊗[K] V.V :=
    TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl K V.V)
  Rep.mkIso
    { toFun := fun (x : TwistCarrier σ.toRingEquiv (L ⊗[K] V.V)) ↦ φ x.val
      invFun := fun (y : L ⊗[K] V.V) ↦ (⟨φ.symm y⟩ : TwistCarrier σ.toRingEquiv (L ⊗[K] V.V))
      left_inv := fun (x : TwistCarrier σ.toRingEquiv (L ⊗[K] V.V)) ↦
        TwistCarrier.ext (φ.symm_apply_apply x.val)
      right_inv := fun (y : L ⊗[K] V.V) ↦ φ.apply_symm_apply y
      map_add' := fun (x y : TwistCarrier σ.toRingEquiv (L ⊗[K] V.V)) ↦ map_add φ x.val y.val
      map_smul' := fun c (x : TwistCarrier σ.toRingEquiv (L ⊗[K] V.V)) ↦ by
        change φ (σ.symm c • x.val) = c • φ x.val
        induction x.val using TensorProduct.inductionOn with
        | tmul a v =>
          change φ ((σ.symm c * a) ⊗ₜ[K] v) = (c * σ a) ⊗ₜ[K] v
          simp [φ]
        | add y z hy hz =>
          rw [smul_add, map_add, map_add, smul_add, hy, hz]
      isIntertwining' := fun g ↦
        LinearMap.ext fun (x : TwistCarrier σ.toRingEquiv (L ⊗[K] V.V)) ↦ by
          change φ ((Representation.baseChange L V.ρ g) x.val) =
            (Representation.baseChange L V.ρ g) (φ x.val)
          induction x.val using TensorProduct.inductionOn with
          | tmul a v => simp [φ, Representation.baseChange_apply]
          | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz] }

/-- **Galois decomposition of `L ⊗[K] Res_K^L(U)`**: for a finite Galois extension `L / K` and a
finite-dimensional `U : Rep.{u} L G`, `L ⊗[K] Res_K^L(U) ≅ ⨁_{σ ∈ Gal(L/K)} U^σ`. -/
def repBaseChangeRestrictScalarsIso [FiniteDimensional K L] [IsGalois K L]
    (U : Rep.{u} L G) [Module.Finite L U] :
    (repBaseChange L).obj ((repRestrictScalars K).obj U) ≅
      biproduct (fun σ : L ≃ₐ[K] L ↦ (repAutTwist σ.toRingEquiv).obj U) := by
  classical
  let d := Module.finrank K L
  let n := Module.finrank L U.V
  let b : Module.Basis (Fin d) K L := Module.finBasis K L
  let e : Module.Basis (Fin n) L U.V := Module.finBasis L U.V
  let fam := fun σ : L ≃ₐ[K] L ↦ (repAutTwist σ.toRingEquiv).obj U
  let f0 (σ : L ≃ₐ[K] L) :
      (repRestrictScalars K).obj U ⟶ (repRestrictScalars K).obj (fam σ) :=
    Rep.ofHom (X := (repRestrictScalars K).obj U) (Y := (repRestrictScalars K).obj (fam σ))
      { toFun := fun (x : ResCarrier K L U.V) ↦
          (⟨⟨x.val⟩⟩ : ResCarrier K L (TwistCarrier σ.toRingEquiv U.V))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun k x ↦ ResCarrier.ext (TwistCarrier.ext (by
          change algebraMap K L k • x.val = σ.symm (algebraMap K L k) • x.val
          rw [AlgEquiv.commutes]))
        isIntertwining' := fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  let πMap (σ : L ≃ₐ[K] L) :
      (repBaseChange L).obj ((repRestrictScalars K).obj U) ⟶ fam σ :=
    repBaseChangeLiftHom (f0 σ)
  let Φ : (repBaseChange L).obj ((repRestrictScalars K).obj U) ⟶ biproduct fam :=
    biproduct.lift πMap
  have hΦ_bij : Function.Bijective Φ.hom.toLinearMap := by
    have hdedekind (v : Fin d → L) (hv : ∀ σ : L ≃ₐ[K] L, ∑ i, v i * σ (b i) = 0) : v = 0 := by
      let T : ((L ≃ₐ[K] L) → L) →ₗ[L] (Fin d → L) :=
        { toFun := fun w i ↦ ∑ σ : L ≃ₐ[K] L, w σ * σ (b i)
          map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_assoc, Finset.mul_sum] }
      have hT_inj : Function.Injective T := by
        rw [injective_iff_map_eq_zero]
        intro w hw
        have hlin : ∑ σ : L ≃ₐ[K] L, w σ • σ.toAlgHom.toLinearMap = 0 :=
          b.ext fun i ↦ by
            simpa [T, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using (congrFun hw i)
        have hli : LinearIndependent L (fun σ : L ≃ₐ[K] L ↦ σ.toAlgHom.toLinearMap) :=
          (linearIndependent_algHom_toLinearMap K L L).comp AlgEquiv.toAlgHom
            AlgEquiv.coe_toAlgHom_injective
        exact funext (Fintype.linearIndependent_iff.mp hli w hlin)
      have hrank : Module.finrank L ((L ≃ₐ[K] L) → L) = Module.finrank L (Fin d → L) := by
        rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, ← Nat.card_eq_fintype_card,
          IsGalois.card_aut_eq_finrank K L]
      have hT_surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hT_inj
      funext i₀
      obtain ⟨w, hw⟩ := hT_surj (Pi.single i₀ (1 : L))
      have h1 : v i₀ = ∑ i : Fin d, (Pi.single i₀ (1 : L) : Fin d → L) i * v i := by
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
        simp
      rw [h1, ← hw]
      calc ∑ i : Fin d, (∑ σ : L ≃ₐ[K] L, w σ * σ (b i)) * v i
          = ∑ i : Fin d, ∑ σ : L ≃ₐ[K] L, w σ * (v i * σ (b i)) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
        _ = ∑ σ : L ≃ₐ[K] L, w σ * ∑ i : Fin d, v i * σ (b i) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun σ _ ↦ (Finset.mul_sum ..).symm
        _ = 0 := Finset.sum_eq_zero fun σ _ ↦ by rw [hv σ, mul_zero]
    have hπ_tmul (σ : L ≃ₐ[K] L) (a : L) (x : ResCarrier K L U.V) :
        ((πMap σ).hom (a ⊗ₜ[K] x)).val = σ.symm a • x.val :=
      congrArg TwistCarrier.val (repBaseChangeLiftHom_tmul (f0 σ) a x)
    let B_U : Module.Basis (Fin d × Fin n) K (ResCarrier K L U.V) :=
      Module.Basis.ofEquivFun
        { toFun := fun x p ↦ b.coord p.1 (e.coord p.2 x.val)
          invFun := fun f ↦ ⟨∑ j : Fin n, (∑ i : Fin d, f (i, j) • b i) • e j⟩
          map_add' := fun _ _ ↦ funext fun _ ↦ by simp
          map_smul' := fun k x ↦ funext fun p ↦ by
            change b.coord p.1 (e.coord p.2 (algebraMap K L k • x.val)) =
              k * b.coord p.1 (e.coord p.2 x.val)
            rw [map_smul, algebraMap_smul, map_smul, smul_eq_mul]
          left_inv := fun x ↦ ResCarrier.ext (by
            change ∑ j : Fin n, (∑ i : Fin d, b.coord i (e.coord j x.val) • b i) • e j = x.val
            simp_rw [b.coord_apply, b.sum_repr, e.coord_apply]
            exact e.sum_repr x.val)
          right_inv := fun f ↦ funext fun p ↦ by
            change b.coord p.1 (e.coord p.2 (∑ j : Fin n, (∑ i : Fin d, f (i, j) • b i) • e j)) =
              f p
            rw [map_sum, Finset.sum_eq_single p.2]
            · rw [map_smul, e.coord_apply, e.repr_self, Finsupp.single_eq_same, smul_eq_mul,
                mul_one, map_sum, Finset.sum_eq_single p.1]
              · simp [b.coord_apply, b.repr_self]
              · intro i _ hi; simp [b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne hi.symm]
              · intro h; exact absurd (Finset.mem_univ p.1) h
            · intro j _ hj; simp [e.coord_apply, e.repr_self, Finsupp.single_eq_of_ne hj.symm]
            · intro h; exact absurd (Finset.mem_univ p.2) h }
    have hBU_apply (p : Fin d × Fin n) : (B_U p).val = b p.1 • e p.2 := by
      have hEq : B_U p = ⟨b p.1 • e p.2⟩ := B_U.equivFun.injective <| funext fun q ↦ by
        rw [Module.Basis.equivFun_self]
        change (if p = q then (1 : K) else 0) = b.coord q.1 (e.coord q.2 (b p.1 • e p.2))
        rw [map_smul, e.coord_apply, e.repr_self]
        by_cases hq2 : p.2 = q.2
        · rw [hq2, Finsupp.single_eq_same, smul_eq_mul, mul_one, b.coord_apply, b.repr_self]
          by_cases hq1 : p.1 = q.1
          · have hpq : p = q := Prod.ext hq1 hq2
            subst hpq; simp
          · have hpq : p ≠ q := fun h ↦ hq1 (congrArg Prod.fst h)
            simp [hpq, hq1]
        · have hpq : p ≠ q := fun h ↦ hq2 (congrArg Prod.snd h)
          simp [hpq, hq2]
      exact congrArg ResCarrier.val hEq
    let B_L : Module.Basis (Fin d × Fin n) L (L ⊗[K] ResCarrier K L U.V) := B_U.baseChange L
    have hΦ_inj : Function.Injective Φ.hom.toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hx' : Φ.hom x = 0 := hx
      have hπ_zero (σ : L ≃ₐ[K] L) : (πMap σ).hom x = 0 := by
        have hcomp := congrArg (fun f ↦ f.hom x) (biproduct.lift_π πMap σ).symm
        change (πMap σ).hom x = (biproduct.π fam σ).hom (Φ.hom x) at hcomp
        rw [hcomp, hx', map_zero]
      let x' : L ⊗[K] ResCarrier K L U.V := x
      have hx_repr : x' = ∑ p : Fin d × Fin n, (B_L.repr x' p) ⊗ₜ[K] B_U p := by
        conv_lhs => rw [← B_L.sum_repr x']
        exact Finset.sum_congr rfl fun p _ ↦ by simp [B_L, TensorProduct.smul_tmul']
      have hcoeff (p : Fin d × Fin n) : B_L.repr x' p = 0 := by
        have hsum_zero : ∀ σ : L ≃ₐ[K] L, ∑ i : Fin d, B_L.repr x' (i, p.2) * σ (b i) = 0 := by
          intro σ
          let πVal : L ⊗[K] ResCarrier K L U.V →+ U.V :=
            { toFun := fun z ↦ ((πMap σ).hom z).val
              map_zero' := congrArg TwistCarrier.val (map_zero (πMap σ).hom.toLinearMap)
              map_add' := fun z₁ z₂ ↦
                congrArg TwistCarrier.val (map_add (πMap σ).hom.toLinearMap z₁ z₂) }
          have hval0 : πVal x' = 0 := congrArg TwistCarrier.val (hπ_zero σ)
          rw [hx_repr, map_sum] at hval0
          have hcoord := congrArg (e.coord p.2) hval0
          rw [map_sum, map_zero, Fintype.sum_prod_type_right] at hcoord
          have hterm (q : Fin d × Fin n) :
              e.coord p.2 (πVal ((B_L.repr x' q) ⊗ₜ[K] B_U q)) =
                (σ.symm (B_L.repr x' q) * b q.1) * (if q.2 = p.2 then (1 : L) else 0) := by
            change e.coord p.2 (((πMap σ).hom ((B_L.repr x' q) ⊗ₜ[K] B_U q)).val) = _
            rw [hπ_tmul, hBU_apply, smul_smul, map_smul, e.coord_apply, e.repr_self,
              Finsupp.single_apply, smul_eq_mul]
          simp_rw [hterm] at hcoord
          rw [Finset.sum_eq_single p.2] at hcoord
          · simp only [↓reduceIte, mul_one] at hcoord
            have hσ := congrArg σ hcoord
            simpa only [map_sum, map_mul, map_zero, AlgEquiv.apply_symm_apply] using hσ
          · intro j _ hj
            exact Finset.sum_eq_zero fun i _ ↦ by simp [hj]
          · intro h; exact absurd (Finset.mem_univ p.2) h
        exact congrFun (hdedekind (fun i ↦ B_L.repr x' (i, p.2)) hsum_zero) p.1
      change x' = 0
      rw [hx_repr]
      exact Finset.sum_eq_zero fun p _ ↦ by simp [hcoeff p]
    let F := forget₂ (Rep.{u} L G) (ModuleCat.{u} L)
    have hfinrank_twist (σ : L ≃ₐ[K] L) : Module.finrank L (fam σ) = n := by
      let eσ : Module.Basis (Fin n) L (TwistCarrier σ.toRingEquiv U.V) :=
        Module.Basis.ofEquivFun
          { toFun := fun x j ↦ σ (e.coord j x.val)
            invFun := fun f ↦ ⟨∑ j : Fin n, σ.symm (f j) • e j⟩
            map_add' := fun _ _ ↦ funext fun _ ↦ by simp
            map_smul' := fun c x ↦ funext fun j ↦ by
              change σ (e.coord j (σ.symm c • x.val)) = c * σ (e.coord j x.val); simp
            left_inv := fun x ↦ TwistCarrier.ext (by
              change ∑ j : Fin n, σ.symm (σ (e.coord j x.val)) • e j = x.val
              simp [e.coord_apply, e.sum_repr])
            right_inv := fun f ↦ funext fun j ↦ by
              change σ (e.coord j (∑ k : Fin n, σ.symm (f k) • e k)) = f j
              rw [map_sum, Finset.sum_eq_single j]
              · simp [e.coord_apply, e.repr_self]
              · intro k _ hk; simp [e.coord_apply, e.repr_self, Finsupp.single_eq_of_ne hk.symm]
              · intro h; exact absurd (Finset.mem_univ j) h }
      change Module.finrank L (TwistCarrier σ.toRingEquiv U.V) = n
      rw [Module.finrank_eq_card_basis eσ, Fintype.card_fin]
    let eqvPi : (biproduct fam : Rep.{u} L G).V ≃ₗ[L] (∀ σ : L ≃ₐ[K] L, (fam σ).V) :=
      ((F.mapIso (Rep.directSumIsoBiproduct fam).symm).toLinearEquiv).trans
        (DirectSum.linearEquivFunOnFintype L (L ≃ₐ[K] L) (fun σ ↦ (fam σ).V))
    have : Module.Finite L (biproduct fam : Rep.{u} L G) := Module.Finite.equiv eqvPi.symm
    have hrank_eq : Module.finrank L ((repBaseChange L).obj ((repRestrictScalars K).obj U)) =
        Module.finrank L (biproduct fam : Rep.{u} L G) := by
      have hL :
          Module.finrank L ((repBaseChange L).obj ((repRestrictScalars K).obj U)) = d * n := by
        change Module.finrank L (L ⊗[K] ResCarrier K L U.V) = d * n
        rw [Module.finrank_eq_card_basis B_L, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have hR : Module.finrank L (biproduct fam : Rep.{u} L G) = d * n := by
        rw [eqvPi.finrank_eq, Module.finrank_pi_fintype]
        simp_rw [hfinrank_twist]
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
          IsGalois.card_aut_eq_finrank K L]
      exact hL.trans hR.symm
    exact ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank_eq).mp hΦ_inj⟩
  exact Rep.mkIso
    { toLinearEquiv := LinearEquiv.ofBijective Φ.hom.toLinearMap hΦ_bij
      isIntertwining' := Φ.hom.isIntertwining' }

end GaloisIsos

/-! ### Krull–Schmidt corollaries on `Rep.{u} K G` -/

section KrullSchmidtCorollaries

variable {K G : Type u} [Field K] [Group G]

/-- Any nonzero retract `X` of a finite direct sum `W^d` of a finite-dimensional indecomposable
representation `W` is isomorphic to `W^s` for some `0 < s`. -/
theorem exists_iso_biproduct_const_of_retract {W X : Rep.{u} K G} [Module.Finite K W]
    (hW : Indecomposable W) (hX0 : ¬ IsZero X) {d : ℕ}
    (r : Retract X (biproduct (fun _ : Fin d ↦ W))) :
    ∃ s : ℕ, 0 < s ∧ Nonempty (X ≅ biproduct (fun _ : Fin s ↦ W)) := by
  classical
  have hW_loc : IsLocalRing (End W) := (Rep.indecomposable_iff_isLocalRing_end_of_field W).mp hW
  let Wfam : ULift.{u} (Fin d) → Rep.{u} K G := fun _ ↦ W
  let eU : biproduct (fun _ : Fin d ↦ W) ≅ biproduct Wfam :=
    biproduct.whiskerEquiv (g := Wfam) Equiv.ulift.symm (fun _ ↦ Iso.refl W)
  let r' : Retract X (biproduct Wfam) := r.trans (Retract.ofIso eU)
  let F := forget₂ (Rep.{u} K G) (ModuleCat.{u} K)
  let eqvDS : (biproduct Wfam : Rep.{u} K G).V ≃ₗ[K]
      DirectSum (ULift.{u} (Fin d)) (fun _ ↦ W.V) :=
    (F.mapIso (Rep.directSumIsoBiproduct Wfam).symm).toLinearEquiv
  let eqvPi : (biproduct Wfam : Rep.{u} K G).V ≃ₗ[K] (ULift.{u} (Fin d) → W.V) :=
    eqvDS.trans (DirectSum.linearEquivFunOnFintype K (ULift.{u} (Fin d)) (fun _ ↦ W.V))
  have _ : Module.Finite K (biproduct Wfam : Rep.{u} K G) := Module.Finite.equiv eqvPi.symm
  have _ : Module.Finite K X := Rep.module_finite_of_retract r'
  let _ := r'.instIsSplitMonoI
  let eSplit : biproduct Wfam ≅ X ⊞ cokernel r'.i :=
    biprod.uniqueUpToIso _ _
      (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel r'.i))
  let C : Rep.{u} K G := cokernel r'.i
  let rCok : Retract C (biproduct Wfam) :=
    ⟨biprod.inr ≫ eSplit.inv, eSplit.hom ≫ biprod.snd, by simp [C]⟩
  have _ : Module.Finite K C := Rep.module_finite_of_retract rCok
  obtain ⟨n, P, _, _, hP_loc, ⟨eX⟩⟩ := Rep.exists_indecomposable_iso_biproduct_of_field X
  obtain ⟨m, Q, _, _, hQ_loc, ⟨eCok⟩⟩ :=
    Rep.exists_indecomposable_iso_biproduct_of_field C
  have _ := TauCeti.hasBiproduct_sum_elim P Q
  let eTotal : (⨁ Sum.elim P Q) ≅ biproduct Wfam :=
    TauCeti.biproductSumIso P Q ≪≫ biprod.mapIso eX.symm eCok.symm ≪≫ eSplit.symm
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing
    (Sum.elim P Q) Wfam
    (fun s ↦ match s with | .inl i => hP_loc i | .inr j => hQ_loc j)
    (fun _ ↦ hW_loc) eTotal
  let eFin : X ≅ biproduct (fun _ : Fin n ↦ W) :=
    eX ≪≫ biproduct.whiskerEquiv (g := fun _ : Fin n ↦ W) (Equiv.refl (Fin n))
      (fun i ↦ (Classical.choice (hσ (.inl i))).symm)
  have hpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    have : IsEmpty (Fin n) := by rw [hn0]; exact inferInstance
    exact hX0 ((TauCeti.isZero_biproduct_of_isEmpty (fun _ : Fin n ↦ W)).of_iso eFin)
  exact ⟨n, hpos, ⟨eFin⟩⟩

/-- If a finite-dimensional indecomposable `V` is a retract of `B^d`, then `V` is a retract of
`B`. -/
theorem retract_of_retract_const_biproduct {V B : Rep.{u} K G} [Module.Finite K V]
    (hV : Indecomposable V) {d : ℕ} (r : Retract V (biproduct (fun _ : Fin d ↦ B))) :
    Nonempty (Retract V B) := by
  have _ : IsLocalRing (End V) := (Rep.indecomposable_iff_isLocalRing_end_of_field V).mp hV
  obtain ⟨_, h⟩ := Rep.exists_retract_of_retract_biproduct r
  exact h

/-- Every nonzero finite-dimensional representation `X : Rep.{u} K G` admits a finite-dimensional
indecomposable retract. -/
theorem exists_indecomposable_retract_of_not_isZero {X : Rep.{u} K G} [Module.Finite K X]
    (hX0 : ¬ IsZero X) :
    ∃ U : Rep.{u} K G, Module.Finite K U ∧ Indecomposable U ∧ Nonempty (Retract U X) := by
  obtain ⟨n, P, hP_ind, hP_fin, _, ⟨eX⟩⟩ := Rep.exists_indecomposable_iso_biproduct_of_field X
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    have : IsEmpty (Fin n) := by rw [hn0]; exact inferInstance
    exact hX0 ((TauCeti.isZero_biproduct_of_isEmpty P).of_iso eX)
  let i : Fin n := ⟨0, hn⟩
  exact ⟨P i, hP_fin i, hP_ind i,
    ⟨⟨biproduct.ι P i ≫ eX.inv, eX.hom ≫ biproduct.π P i, by simp⟩⟩⟩

end KrullSchmidtCorollaries

/-! ### Semisimplicity under scalar restriction and Galois extension -/

section Semisimplicity

variable {K L G : Type u} [Field K] [Field L] [Group G] [Algebra K L]

private lemma exists_simple_submodule_of_finite {k : Type u} [Field k] (X : Rep.{u} k G)
    [Module.Finite k X] [Nontrivial X.V] :
    ∃ S : Submodule k[G] X.ρ.asModule, IsSimpleModule k[G] S := by
  classical
  have : Module.Finite k X.ρ.asModule := Module.Finite.equiv X.ρ.asModuleEquiv.symm
  have : Nontrivial X.ρ.asModule := X.ρ.asModuleEquiv.toEquiv.nontrivial
  have hex : ∃ n : ℕ, ∃ S : Submodule k[G] X.ρ.asModule,
      S ≠ ⊥ ∧ Module.finrank k (S.restrictScalars k) = n :=
    ⟨_, ⊤, top_ne_bot, rfl⟩
  let m := Nat.find hex
  obtain ⟨S, hS_ne, hS_rank⟩ := Nat.find_spec hex
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hS_ne
  refine ⟨S, (isSimpleModule_iff k[G] S).mpr ⟨fun T ↦ ?_⟩⟩
  by_cases hT : T = ⊥
  · exact Or.inl hT
  · right
    let T' : Submodule k[G] X.ρ.asModule := T.map S.subtype
    have hT'_le : T' ≤ S := Submodule.map_subtype_le S T
    have hT'_ne : T' ≠ ⊥ := fun hbot ↦ hT <| by
      ext x
      simp only [Submodule.mem_bot]
      refine ⟨fun hxT ↦ Subtype.ext ?_, fun hx0 ↦ hx0 ▸ T.zero_mem⟩
      have hx : (x : X.ρ.asModule) ∈ T' := ⟨x, hxT, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hx
    have hle_k : T'.restrictScalars k ≤ S.restrictScalars k := hT'_le
    have heq_rank : Module.finrank k (T'.restrictScalars k) =
        Module.finrank k (S.restrictScalars k) :=
      le_antisymm (Submodule.finrank_mono hle_k)
        (hS_rank ▸ Nat.find_min' hex ⟨T', hT'_ne, rfl⟩)
    have hT'_eq : T'.restrictScalars k = S.restrictScalars k :=
      Submodule.eq_of_le_of_finrank_eq hle_k heq_rank
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : (x : X.ρ.asModule) ∈ T' := by
      have hxS : (x : X.ρ.asModule) ∈ S.restrictScalars k := x.2
      rwa [← hT'_eq] at hxS
    obtain ⟨y, hyT, hyx⟩ := hx
    exact Subtype.ext hyx ▸ hyT

private lemma simple_of_retract_of_isSemisimple {k : Type u} [Field k] {X Y : Rep.{u} k G}
    [IsSemisimpleModule k[G] Y.ρ.asModule] (hX : Indecomposable X) (r : Retract X Y) :
    Simple X := by
  let f : X.ρ.asModule →ₗ[k[G]] Y.ρ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule X.ρ Y.ρ r.i.hom
  let g : Y.ρ.asModule →ₗ[k[G]] X.ρ.asModule :=
    Representation.IntertwiningMap.equivLinearMapAsModule Y.ρ X.ρ r.r.hom
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
    have hcomp (x : X.ρ.asModule) : g (f x) = x :=
      X.ρ.asModuleEquiv.injective (congrArg (fun φ : X ⟶ X ↦ φ.hom (X.ρ.asModuleEquiv x)) r.retract)
    rw [← hcomp x₁, ← hcomp x₂, h]
  have : IsSemisimpleModule k[G] X.ρ.asModule := IsSemisimpleModule.of_injective f hf_inj
  have hInd : TauCeti.IsIndecomposableModule k[G] X.ρ.asModule :=
    (Rep.indecomposable_iff_isIndecomposableModule_asModule X).mp hX
  have : IsSimpleModule k[G] X.ρ.asModule := hInd.isSimpleModule
  have : Representation.IsIrreducible X.ρ :=
    (Representation.irreducible_iff_isSimpleModule_asModule X.ρ).mpr inferInstance
  exact (Rep.simple_iff_isIrreducible X).mpr inferInstance

/-- If `L / K` is finite and `U : Rep.{u} L G` is finite-dimensional simple, then every
indecomposable retract `W` of `Res_K^L(U)` is simple. -/
theorem simple_of_retract_repRestrictScalars_of_simple [FiniteDimensional K L]
    {U : Rep.{u} L G} [Module.Finite L U] [Simple U] {W : Rep.{u} K G}
    (hW : Indecomposable W) (r : Retract W ((repRestrictScalars K).obj U)) : Simple W := by
  let R := (repRestrictScalars K).obj U
  have : Nontrivial U.V := not_subsingleton_iff_nontrivial.mp
    fun h ↦ Simple.not_isZero U ((Rep.isZero_iff U).mpr h)
  have : Nontrivial R.V := (ResCarrier.equivVal (K := K) (L := L) (V := U.V)).nontrivial
  obtain ⟨S₀, hS₀⟩ := exists_simple_submodule_of_finite R
  let μ (a : L) : Module.End K[G] R.ρ.asModule :=
    Rep.endRingEquivAsModuleEnd R (End.of (Rep.ofHom (X := R) (Y := R)
      { toFun := fun (x : ResCarrier K L U.V) ↦ (⟨a • x.val⟩ : ResCarrier K L U.V)
        map_add' := fun x y ↦ ResCarrier.ext (smul_add a x.val y.val)
        map_smul' := fun k x ↦ ResCarrier.ext (by
          change a • (algebraMap K L k • x.val) = algebraMap K L k • (a • x.val)
          rw [smul_comm])
        isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ ResCarrier.ext (by
          change a • U.ρ g x.val = U.ρ g (a • x.val)
          exact (map_smul (U.ρ g) a x.val).symm) }))
  have hμ_comp (a b : L) : μ a ∘ₗ μ b = μ (a * b) := by
    ext x
    apply R.ρ.asModuleEquiv.injective
    exact ResCarrier.ext (mul_smul a b (R.ρ.asModuleEquiv x).val).symm
  have hμ_one : μ 1 = LinearMap.id := by
    ext x
    apply R.ρ.asModuleEquiv.injective
    exact ResCarrier.ext (one_smul L (R.ρ.asModuleEquiv x).val)
  have hss_map (a : L) : IsSemisimpleModule K[G] (S₀.map (μ a)) := by
    let f : S₀ →ₗ[K[G]] S₀.map (μ a) :=
      { toFun := fun x ↦ ⟨μ a x.1, Submodule.mem_map_of_mem x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (μ a) x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul (μ a) c x.1) }
    exact IsSemisimpleModule.of_surjective f fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let M : Submodule K[G] R.ρ.asModule := ⨆ a : L, S₀.map (μ a)
  let M_R : Subrepresentation R.ρ := Subrepresentation.ofSubmodule' M
  have hM_smul (b : L) {x : R.ρ.asModule} (hx : x ∈ M) : μ b x ∈ M := by
    have hle : M.map (μ b) ≤ M := by
      rw [Submodule.map_iSup]
      refine iSup_le fun a ↦ ?_
      rw [← Submodule.map_comp, hμ_comp]
      exact le_iSup (fun c : L ↦ S₀.map (μ c)) (b * a)
    exact hle ⟨x, hx, rfl⟩
  let M_U : Subrepresentation U.ρ :=
    { toSubmodule :=
        { carrier := { u : U.V | (⟨u⟩ : ResCarrier K L U.V) ∈ M_R.toSubmodule }
          zero_mem' := M_R.toSubmodule.zero_mem
          add_mem' := fun h₁ h₂ ↦ M_R.toSubmodule.add_mem h₁ h₂
          smul_mem' := fun a _ hu ↦ hM_smul a hu }
      apply_mem_toSubmodule := fun g _ hu ↦ M_R.apply_mem_toSubmodule g hu }
  have hMU_ne : M_U ≠ ⊥ := fun hbot ↦ by
    have hS0_ne : S₀ ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial K[G] S₀)
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0_ne
    have hxM : x ∈ M := (show S₀ ≤ M by
      simpa [hμ_one] using le_iSup (fun c : L ↦ S₀.map (μ c)) (1 : L)) hxS
    have hu : (R.ρ.asModuleEquiv x).val ∈ M_U.toSubmodule := hxM
    rw [hbot] at hu
    exact hx0 (R.ρ.asModuleEquiv.injective (by rw [map_zero]; exact ResCarrier.ext hu))
  have : Representation.IsIrreducible U.ρ := Rep.isIrreducible_of_simple U
  have hMU_top : M_U = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top M_U).resolve_left hMU_ne
  have hM_top : M = ⊤ := eq_top_iff.mpr fun x _ ↦
    show (R.ρ.asModuleEquiv x).val ∈ M_U.toSubmodule from hMU_top ▸ Submodule.mem_top
  have : IsSemisimpleModule K[G] R.ρ.asModule :=
    isSemisimpleModule_of_isSemisimpleModule_submodule' hss_map hM_top
  exact simple_of_retract_of_isSemisimple hW r

/-- For any (possibly infinite) Galois extension `L / K` and any finite-dimensional simple
`W : Rep.{u} K G`, the base change `L ⊗[K] W` is semisimple as an `L[G]`-module. -/
theorem isSemisimple_repBaseChange_of_simple_of_isGalois [IsGalois K L]
    (W : Rep.{u} K G) [Module.Finite K W] [Simple W] :
    IsSemisimpleModule L[G] ((repBaseChange L).obj W).ρ.asModule := by
  let ρL : Representation L G (L ⊗[K] W.V) := W.ρ.baseChange L
  let soc : Submodule L[G] ρL.asModule :=
    sSup { M : Submodule L[G] ρL.asModule | IsSimpleModule L[G] M }
  have : Nontrivial W.V := not_subsingleton_iff_nontrivial.mp
    fun h ↦ Simple.not_isZero W ((Rep.isZero_iff W).mpr h)
  have : Nontrivial ((repBaseChange L).obj W).V := by
    let b := Module.finBasis K W.V
    have hpos : 0 < Module.finrank K W.V := Module.finrank_pos
    exact ⟨⟨(b.baseChange L) ⟨0, hpos⟩, 0, (b.baseChange L).ne_zero ⟨0, hpos⟩⟩⟩
  obtain ⟨S₀, hS₀⟩ := exists_simple_submodule_of_finite ((repBaseChange L).obj W)
  have hsoc_ne : soc ≠ ⊥ := fun hbot ↦
    Submodule.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial L[G] S₀)
      (le_bot_iff.mp (hbot ▸ le_sSup hS₀))
  let ψ (σ : L ≃ₐ[K] L) : L ⊗[K] W.V ≃ₗ[K] L ⊗[K] W.V :=
    TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl K W.V)
  have hψ_smul (σ : L ≃ₐ[K] L) (a : L) (x : L ⊗[K] W.V) : ψ σ (a • x) = σ a • ψ σ x := by
    induction x using TensorProduct.inductionOn with
    | tmul b w => change (σ (a * b)) ⊗ₜ[K] w = (σ a * σ b) ⊗ₜ[K] w; rw [map_mul]
    | add x₁ x₂ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  have hψ_rho (σ : L ≃ₐ[K] L) (g : G) (x : L ⊗[K] W.V) : ψ σ (ρL g x) = ρL g (ψ σ x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a w => simp [ψ, ρL, Representation.baseChange_apply]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  have hψ_inv (σ : L ≃ₐ[K] L) (x : L ⊗[K] W.V) : ψ σ.symm (ψ σ x) = x := by
    induction x using TensorProduct.inductionOn with
    | tmul a w => simp [ψ]
    | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  let imgSub (σ : L ≃ₐ[K] L) (P : Subrepresentation ρL) : Subrepresentation ρL :=
    { toSubmodule :=
        { carrier := { x : L ⊗[K] W.V | ψ σ.symm x ∈ P.toSubmodule }
          zero_mem' := by
            change ψ σ.symm 0 ∈ P.toSubmodule; rw [map_zero]; exact P.toSubmodule.zero_mem
          add_mem' := fun hx hy ↦ by
            change ψ σ.symm (_ + _) ∈ P.toSubmodule
            rw [map_add]; exact P.toSubmodule.add_mem hx hy
          smul_mem' := fun a x hx ↦ by
            change ψ σ.symm (a • x) ∈ P.toSubmodule
            rw [hψ_smul]; exact P.toSubmodule.smul_mem (σ.symm a) hx }
      apply_mem_toSubmodule := fun g x hx ↦ by
        change ψ σ.symm (ρL g x) ∈ P.toSubmodule
        rw [hψ_rho]; exact P.apply_mem_toSubmodule g hx }
  let eSub (σ : L ≃ₐ[K] L) : Subrepresentation ρL ≃o Subrepresentation ρL :=
    { toFun := imgSub σ
      invFun := imgSub σ.symm
      left_inv := fun P ↦ Subrepresentation.ext (Submodule.ext fun x ↦ by
        change ψ σ.symm (ψ σ x) ∈ P.toSubmodule ↔ x ∈ P.toSubmodule
        rw [hψ_inv])
      right_inv := fun P ↦ Subrepresentation.ext (Submodule.ext fun x ↦ by
        change ψ σ (ψ σ.symm x) ∈ P.toSubmodule ↔ x ∈ P.toSubmodule
        simpa using (hψ_inv σ.symm x).symm ▸ Iff.rfl)
      map_rel_iff' := fun {P₁ P₂} ↦
        ⟨fun h x hx ↦ by
          have h1 : ψ σ x ∈ imgSub σ P₁ := by
            change ψ σ.symm (ψ σ x) ∈ P₁.toSubmodule; rwa [hψ_inv]
          have h2 : ψ σ.symm (ψ σ x) ∈ P₂.toSubmodule := h h1
          rwa [hψ_inv] at h2,
         fun h x hx ↦ h hx⟩ }
  let eIso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρL)
  let eMod (σ : L ≃ₐ[K] L) : Submodule L[G] ρL.asModule ≃o Submodule L[G] ρL.asModule :=
    eIso.symm.trans ((eSub σ).trans eIso)
  have hsoc_gal (σ : L ≃ₐ[K] L) : eMod σ soc ≤ soc := by
    rw [map_sSup]
    refine sSup_le ?_
    rintro _ ⟨M, hM, rfl⟩
    exact le_sSup (isSimpleModule_iff_isAtom.mpr
      (((eMod σ).isAtom_iff M).mpr (isSimpleModule_iff_isAtom.mp hM)))
  let S_L : Submodule L (L ⊗[K] W.V) := (eIso.symm soc).toSubmodule
  have hSL_gal : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ S_L,
      TensorProduct.map σ.toLinearMap LinearMap.id x ∈ S_L := fun σ x hx ↦ by
    have hmap : TensorProduct.map σ.toLinearMap LinearMap.id x = ψ σ x := rfl
    rw [hmap]
    have hmem : ψ σ x ∈ imgSub σ (eIso.symm soc) := by
      change ψ σ.symm (ψ σ x) ∈ (eIso.symm soc).toSubmodule
      rwa [hψ_inv]
    exact hsoc_gal σ hmem
  let p : Submodule K W.V := (S_L.restrictScalars K).comap (TensorProduct.mk K L W.V 1)
  have hp_base : p.baseChange L = S_L := S_L.baseChange_comap_eq_of_forall_map_mem hSL_gal
  let P_W : Subrepresentation W.ρ :=
    { toSubmodule := p
      apply_mem_toSubmodule := fun g w hw ↦ by
        have h1 : ρL g ((1 : L) ⊗ₜ[K] w) ∈ S_L := (eIso.symm soc).apply_mem_toSubmodule g hw
        change (1 : L) ⊗ₜ[K] W.ρ g w ∈ S_L
        simpa [ρL, Representation.baseChange_apply] using h1 }
  have : Representation.IsIrreducible W.ρ := Rep.isIrreducible_of_simple W
  have hPW_top : P_W = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top P_W).resolve_left fun hbot ↦ by
    have hp_bot : p = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    have hSL_bot : S_L = ⊥ := by rw [← hp_base, hp_bot, Submodule.baseChange_bot]
    exact hsoc_ne (eq_bot_iff.mpr fun x hx ↦ by
      have hx' : ρL.asModuleEquiv x ∈ S_L := hx
      rw [hSL_bot, Submodule.mem_bot] at hx'
      exact (Submodule.mem_bot L[G]).mpr (ρL.asModuleEquiv.injective (hx'.trans (map_zero _).symm)))
  have hp_top : p = ⊤ := congrArg Subrepresentation.toSubmodule hPW_top
  have hSL_top : S_L = ⊤ := by rw [← hp_base, hp_top, Submodule.baseChange_top]
  have hsoc_top : soc = ⊤ := eq_top_iff.mpr fun x _ ↦
    show ρL.asModuleEquiv x ∈ S_L from hSL_top ▸ Submodule.mem_top
  exact IsSemisimpleModule.of_sSup_simples_eq_top hsoc_top

/-- Under a Galois extension `L / K`, every indecomposable retract of `L ⊗[K] W` for a
finite-dimensional simple `W : Rep.{u} K G` is simple. -/
theorem simple_of_retract_repBaseChange_of_simple [IsGalois K L] {W : Rep.{u} K G}
    [Module.Finite K W] [Simple W] {V : Rep.{u} L G} (hV : Indecomposable V)
    (r : Retract V ((repBaseChange L).obj W)) : Simple V := by
  have : IsSemisimpleModule L[G] ((repBaseChange L).obj W).ρ.asModule :=
    isSemisimple_repBaseChange_of_simple_of_isGalois W
  exact simple_of_retract_of_isSemisimple hV r

/-- For any field extension `L / K`, if `L ⊗[K] W` is simple in `Rep.{u} L G`, then `W` is simple
in `Rep.{u} K G`. -/
theorem simple_of_simple_repBaseChange (W : Rep.{u} K G) [Simple ((repBaseChange L).obj W)] :
    Simple W := by
  let ρL : Representation L G (L ⊗[K] W.V) := W.ρ.baseChange L
  have : Nontrivial W.V :=
    not_subsingleton_iff_nontrivial.mp fun _ ↦ Simple.not_isZero ((repBaseChange L).obj W) <| by
      rw [Rep.isZero_iff]
      refine ⟨fun (x y : L ⊗[K] W.V) ↦ ?_⟩
      have h0 (z : L ⊗[K] W.V) : z = 0 := by
        induction z using TensorProduct.inductionOn with
        | tmul a w => rw [Subsingleton.elim w 0, TensorProduct.tmul_zero]
        | add z₁ z₂ h₁ h₂ => rw [h₁, h₂, add_zero]
      rw [h0 x, h0 y]
  have : Representation.IsIrreducible ρL := Rep.isIrreducible_of_simple ((repBaseChange L).obj W)
  have hIrr : Representation.IsIrreducible W.ρ := by
    have : Nontrivial (Subrepresentation W.ρ) := by
      obtain ⟨w, hw0⟩ := exists_ne (0 : W.V)
      refine ⟨⟨⊥, ⊤, fun h ↦ hw0 ?_⟩⟩
      exact (show w ∈ (⊥ : Subrepresentation W.ρ).toSubmodule from h ▸ Submodule.mem_top)
    refine ⟨fun P ↦ ?_⟩
    let P_L : Subrepresentation ρL :=
      { toSubmodule := P.toSubmodule.baseChange L
        apply_mem_toSubmodule := fun g x hx ↦ by
          have hmem : ρL g x ∈ (P.toSubmodule.baseChange L).map (ρL g) := ⟨x, hx, rfl⟩
          rw [show ρL g = (W.ρ g).baseChange L from Representation.baseChange_apply W.ρ g]
            at hmem ⊢
          rw [← Submodule.baseChange_map] at hmem
          have hle : P.toSubmodule.map (W.ρ g) ≤ P.toSubmodule := by
            rintro _ ⟨w, hw, rfl⟩
            exact P.apply_mem_toSubmodule g hw
          exact Submodule.baseChange_mono L hle hmem }
    rcases IsSimpleOrder.eq_bot_or_eq_top P_L with hbot | htop
    · left
      have hsub : P.toSubmodule.baseChange L = (⊥ : Submodule K W.V).baseChange L := by
        rw [Submodule.baseChange_bot]; exact congrArg Subrepresentation.toSubmodule hbot
      exact Subrepresentation.ext (Submodule.baseChange_injective hsub)
    · right
      have hsub : P.toSubmodule.baseChange L = (⊤ : Submodule K W.V).baseChange L := by
        rw [Submodule.baseChange_top]; exact congrArg Subrepresentation.toSubmodule htop
      exact Subrepresentation.ext (Submodule.baseChange_injective hsub)
  exact (Rep.simple_iff_isIrreducible W).mpr hIrr

end Semisimplicity

/-! ### Relative projectivity and Green theory under base change & scalar restriction -/

section GreenCompatibility

variable {K L G : Type u} [Field K] [Field L] [Group G] [Algebra K L]

/-- Base change preserves relative `Q`-projectivity. -/
theorem isRelProjective_repBaseChange {Q : Subgroup G} {V : Rep.{u} K G}
    (hV : V.IsRelProjective Q) : ((repBaseChange L).obj V).IsRelProjective Q := by
  obtain ⟨A, i, r, hir⟩ := Rep.isRelProjective_iff_exists_retract_ind.mp hV
  let rBC : Retract ((repBaseChange L).obj V) (Rep.ind Q.subtype ((repBaseChange L).obj A)) :=
    (retract_repBaseChange (L := L) ⟨i, r, hir⟩).trans
      (Retract.ofIso (repBaseChangeIndIso Q.subtype A).symm)
  exact (Rep.isRelProjective_ind Q ((repBaseChange L).obj A)).of_retract rBC.i rBC.r rBC.retract

/-- For a finite group `G`, scalar restriction preserves relative `Q`-projectivity. -/
theorem isRelProjective_repRestrictScalars [Finite G] {Q : Subgroup G} {U : Rep.{u} L G}
    (hU : U.IsRelProjective Q) : ((repRestrictScalars K).obj U).IsRelProjective Q := by
  obtain ⟨φ, hφ⟩ := Rep.isRelProjective_iff_exists_relTrace_eq_id.mp hU
  let ψ : Rep.res Q.subtype ((repRestrictScalars K).obj U) ⟶
      Rep.res Q.subtype ((repRestrictScalars K).obj U) :=
    ((repRestrictScalarsResNatIso (K := K) (L := L) Q.subtype).inv.app U) ≫
      (repRestrictScalars K).map φ ≫
      ((repRestrictScalarsResNatIso (K := K) (L := L) Q.subtype).hom.app U)
  refine Rep.isRelProjective_iff_exists_relTrace_eq_id.mpr ⟨ψ, ?_⟩
  let _ := Q.fintypeQuotientOfFiniteIndex
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
  refine ResCarrier.ext ?_
  let valAdd : ((repRestrictScalars K).obj U).V →+ U.V :=
    { toFun := ResCarrier.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change valAdd ((Rep.relTrace Q ψ).hom x) = x.val
  rw [Rep.relTrace_def, map_sum]
  exact congrArg (fun f : U ⟶ U ↦ f.hom x.val) hφ

private lemma mem_normalizer_of_le_inf_conj_smul [Finite G] {P : Subgroup G} {s : G}
    (hle : P ≤ P ⊓ MulAut.conj s • P) : s ∈ Subgroup.normalizer (P : Set G) := by
  have hcard : Nat.card (MulAut.conj s • P : Subgroup G) = Nat.card P :=
    (Subgroup.IsConjugate.card_eq (Subgroup.isConjugate_iff.mpr ⟨s, rfl⟩)).symm
  exact Subgroup.conjAct_pointwise_smul_iff.mp
    (Subgroup.eq_of_le_of_card_ge (hle.trans inf_le_right) hcard.le).symm

private lemma retract_or_retract_of_retract_biprod {k H : Type u} [Field k] [Group H]
    {X A B : Rep.{u} k H} [IsLocalRing (End X)] (r : Retract X (A ⊞ B)) :
    Nonempty (Retract X A) ∨ Nonempty (Retract X B) := by
  let fam : Bool → Rep.{u} k H := fun b ↦ if b then A else B
  let e : A ⊞ B ≅ biproduct fam :=
    { hom := biproduct.lift fun | true => biprod.fst | false => biprod.snd
      inv := biproduct.desc fun | true => biprod.inl | false => biprod.inr
      hom_inv_id := by
        refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_ <;>
          simp [fam, biproduct.lift_desc]
      inv_hom_id := by
        refine biproduct.hom_ext' _ _ fun b₁ ↦ biproduct.hom_ext _ _ fun b₂ ↦ ?_
        cases b₁ <;> cases b₂ <;> simp [fam] }
  obtain ⟨b, hb⟩ := Rep.exists_retract_of_retract_biproduct (r.trans (Retract.ofIso e))
  cases b with
  | true => exact Or.inl hb
  | false => exact Or.inr hb

/-- A Green correspondent `W_H` at `H = N_G(Q)` inherits the Green source of `W` at `Q`. -/
theorem greenCorrespondent_isGreenSource [Finite G] {Q : Subgroup G} {W : Rep.{u} K G}
    [Module.Finite K W] {𝒲 : Rep.{u} K Q}
    {W_H : Rep.{u} K (Subgroup.normalizer (Q : Set G))}
    (hSrc : Rep.IsGreenSource Q W 𝒲)
    (hCorr : Rep.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) W W_H) :
    Rep.IsGreenSource (Q.subgroupOf (Subgroup.normalizer (Q : Set G))) W_H
      (Rep.res (Subgroup.subgroupOfEquivOfLe
        (Subgroup.le_normalizer : Q ≤ Subgroup.normalizer (Q : Set G))).toMonoidHom 𝒲) := by
  let H := Subgroup.normalizer (Q : Set G)
  have hQleH : Q ≤ H := Subgroup.le_normalizer
  let eQH : Q.subgroupOf H ≃* Q := Subgroup.subgroupOfEquivOfLe hQleH
  let 𝒲_H : Rep.{u} K (Q.subgroupOf H) := Rep.res eQH.toMonoidHom 𝒲
  have h𝒲H_ind : Indecomposable 𝒲_H := by
    let E := MulEquiv.resFunctorEquiv (k := K) eQH
    have h1 := E.functor.indecomposable_obj_of_map_bijective hSrc.indecomposable_source
      (E.fullyFaithfulFunctor.map_bijective _ _)
    rwa [MulEquiv.resFunctorEquiv_functor] at h1
  obtain ⟨rW_ind⟩ := hSrc.nonempty_retract_ind
  obtain ⟨rWH_W⟩ := hCorr.nonempty_retract_res
  have _ : Module.Finite K (Rep.res H.subtype W) := inferInstanceAs (Module.Finite K W.V)
  have _ : Module.Finite K W_H := Rep.module_finite_of_retract rWH_W
  have _ : IsLocalRing (End W_H) := (Rep.indecomposable_iff_isLocalRing_end_of_field W_H).mp
    hCorr.isGreenVertex_right.indecomposable
  let rSplit : Retract W_H (Rep.ind (Q.subgroupOf H).subtype 𝒲_H ⊞ Rep.mackeyOffDiag Q H 𝒲) :=
    (rWH_W.trans (rW_ind.map (Rep.resFunctor H.subtype))).trans
      (Retract.ofIso (Rep.resIndMackeyOffDiagIso hQleH 𝒲))
  refine Rep.isGreenSource_iff.mpr ⟨hCorr.isGreenVertex_right, h𝒲H_ind, ?_⟩
  rcases retract_or_retract_of_retract_biprod rSplit with hInd | hOff
  · exact hInd
  · exfalso
    obtain ⟨rOff⟩ := hOff
    obtain ⟨d, ⟨rWH_d⟩⟩ := Rep.exists_retract_of_retract_biproduct rOff
    have hg_not : d.1.out ∉ H :=
      fun hmem ↦ d.2 ((Rep.doubleCoset_out_mem_iff_eq_mk_one hQleH d.1).mp hmem)
    have hWH_rel := (Rep.isRelProjective_mackeySummand Q H d.1.out 𝒲).of_retract
      rWH_d.i rWH_d.r rWH_d.retract
    have hsub := hCorr.isGreenVertex_right.isSubconjugate_of_isRelProjective_of_field hWH_rel
    exact Subgroup.not_isSubconjugate_subgroupOf_of_notMem
      (le_rfl : Subgroup.normalizer (Q : Set G) ≤ H) hg_not (Subgroup.isSubconjugate_refl _) hsub

/-- If `Y ∣ L ⊗[K] V` where `V` and `Y` share Green vertex `Q` with sources `𝒱` and `𝒴`, then
some `N_G(Q)`-conjugate of `𝒴` is a retract of `L ⊗[K] 𝒱`. -/
theorem exists_normalizerConj_retract_baseChange_source [Finite G] {Q : Subgroup G}
    {V : Rep.{u} K G} {𝒱 : Rep.{u} K Q}
    {Y : Rep.{u} L G} [Module.Finite L Y] {𝒴 : Rep.{u} L Q}
    (hV : Rep.IsGreenSource Q V 𝒱) (hY : Rep.IsGreenSource Q Y 𝒴)
    (hRet : Nonempty (Retract Y ((repBaseChange L).obj V))) :
    ∃ (h : G) (hh : h ∈ Subgroup.normalizer (Q : Set G)),
      Nonempty (Retract (Rep.normalizerConj Q hh 𝒴) ((repBaseChange L).obj 𝒱)) := by
  obtain ⟨rYV⟩ := hRet
  obtain ⟨rV_ind⟩ := hV.nonempty_retract_ind
  obtain ⟨rY_ind⟩ := hY.nonempty_retract_ind
  obtain ⟨r𝒴_Y⟩ := hY.nonempty_retract_res
  have _ : Module.Finite L 𝒴 := hY.module_finite
  have _ : IsLocalRing (End 𝒴) :=
    (Rep.indecomposable_iff_isLocalRing_end_of_field 𝒴).mp hY.indecomposable_source
  let rY_indBC : Retract Y (Rep.ind Q.subtype ((repBaseChange L).obj 𝒱)) :=
    rYV.trans ((retract_repBaseChange (L := L) rV_ind).trans
      (Retract.ofIso (repBaseChangeIndIso Q.subtype 𝒱).symm))
  let eMack := Rep.mackeyDecomposition (H := Q) (K := Q) ((repBaseChange L).obj 𝒱) ≪≫
    Rep.directSumIsoBiproduct (fun D : DoubleCoset.Quotient (Q : Set G) (Q : Set G) ↦
      Rep.mackeySummand Q Q D.out ((repBaseChange L).obj 𝒱))
  obtain ⟨D, ⟨r𝒴D⟩⟩ := Rep.exists_retract_of_retract_biproduct
    ((r𝒴_Y.trans (rY_indBC.map (Rep.resFunctor Q.subtype))).trans (Retract.ofIso eMack))
  let s : G := D.out
  let Qs : Subgroup G := Q ⊓ MulAut.conj s • Q
  have h𝒴_rel : 𝒴.IsRelProjective (Qs.subgroupOf Q) :=
    (Rep.isRelProjective_mackeySummand Q Q s ((repBaseChange L).obj 𝒱)).of_retract
      r𝒴D.i r𝒴D.r r𝒴D.retract
  have hInd𝒴_rel := h𝒴_rel.ind_map_subtype
  rw [Subgroup.map_subgroupOf_eq_of_le inf_le_left] at hInd𝒴_rel
  have hQs_eq := hY.isGreenVertex.eq_of_le_of_isRelProjective inf_le_left
    (hInd𝒴_rel.of_retract rY_ind.i rY_ind.r rY_ind.retract)
  have hs_norm : s ∈ Subgroup.normalizer (Q : Set G) :=
    mem_normalizer_of_le_inf_conj_smul hQs_eq.symm.le
  have hs_inv : s⁻¹ ∈ Subgroup.normalizer (Q : Set G) := Subgroup.inv_mem _ hs_norm
  let r𝒴_conj : Retract 𝒴 (Rep.normalizerConj Q hs_norm ((repBaseChange L).obj 𝒱)) :=
    r𝒴D.trans (Retract.ofIso (Rep.mackeySummandSelfNormalizerIso Q hs_norm
      ((repBaseChange L).obj 𝒱)))
  let φ₁ := (Subgroup.normalizerInvConjAut Q hs_inv).toMonoidHom
  let eCancel : Rep.normalizerConj Q hs_inv
      (Rep.normalizerConj Q hs_norm ((repBaseChange L).obj 𝒱)) ≅ (repBaseChange L).obj 𝒱 :=
    Rep.mkIso
      { toLinearEquiv := LinearEquiv.refl L ((repBaseChange L).obj 𝒱).V
        isIntertwining' := fun q ↦ LinearMap.ext fun x ↦ by
          have hq : (Subgroup.normalizerInvConjAut Q hs_norm)
              ((Subgroup.normalizerInvConjAut Q hs_inv) q) = q :=
            Subtype.ext (by simp; group)
          change ((repBaseChange L).obj 𝒱).ρ
            ((Subgroup.normalizerInvConjAut Q hs_norm)
              ((Subgroup.normalizerInvConjAut Q hs_inv) q)) x =
            ((repBaseChange L).obj 𝒱).ρ q x
          rw [hq] }
  exact ⟨s⁻¹, hs_inv,
    ⟨(r𝒴_conj.map (Rep.resFunctor φ₁)).trans (Retract.ofIso eCancel)⟩⟩

/-- Green correspondence is compatible with base change retracts: if `Y ∣ L ⊗[K] V` and `(V, V_H)`
and `(Y, Y_H)` are Green correspondents at `H = N_G(Q)`, then `Y_H ∣ L ⊗[K] V_H`. -/
theorem retract_baseChange_greenCorrespondent [Finite G] {Q : Subgroup G}
    {V : Rep.{u} K G} [Module.Finite K V]
    {V_H : Rep.{u} K (Subgroup.normalizer (Q : Set G))}
    {Y : Rep.{u} L G} [Module.Finite L Y]
    {Y_H : Rep.{u} L (Subgroup.normalizer (Q : Set G))}
    (hV : Rep.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) V V_H)
    (hY : Rep.IsGreenCorrespondent Q (Subgroup.normalizer (Q : Set G)) Y Y_H)
    (hRet : Nonempty (Retract Y ((repBaseChange L).obj V))) :
    Nonempty (Retract Y_H ((repBaseChange L).obj V_H)) := by
  let H := Subgroup.normalizer (Q : Set G)
  have hHN : Subgroup.normalizer (Q : Set G) ≤ H := le_rfl
  obtain ⟨rYV⟩ := hRet
  obtain ⟨V₀, X₀, _, hX₀_fin, ⟨eResV⟩, hCorr₀, _, hX₀_vtx⟩ :=
    Rep.exists_greenCorrespondent_res hHN hV.isGreenVertex_left
  obtain ⟨eVH⟩ := hV.nonempty_iso_right hHN hCorr₀
  let eResVH : Rep.res H.subtype V ≅ V_H ⊞ X₀ :=
    eResV ≪≫ biprod.mapIso eVH.symm (Iso.refl X₀)
  have _ : PreservesBinaryBiproducts (repBaseChange (K := K) (G := H) L) :=
    preservesBinaryBiproducts_of_preservesBiproducts (repBaseChange L)
  let eResBC : Rep.res H.subtype ((repBaseChange L).obj V) ≅
      (repBaseChange L).obj V_H ⊞ (repBaseChange L).obj X₀ :=
    repBaseChangeResIso H.subtype V ≪≫
      (repBaseChange L).mapIso eResVH ≪≫
      (repBaseChange L).mapBiprod V_H X₀
  obtain ⟨rYH_Y⟩ := hY.nonempty_retract_res
  have _ : Module.Finite L (Rep.res H.subtype Y) := inferInstanceAs (Module.Finite L Y.V)
  have _ : Module.Finite L Y_H := Rep.module_finite_of_retract rYH_Y
  have _ : IsLocalRing (End Y_H) := (Rep.indecomposable_iff_isLocalRing_end_of_field Y_H).mp
    hY.isGreenVertex_right.indecomposable
  let rSplit : Retract Y_H ((repBaseChange L).obj V_H ⊞ (repBaseChange L).obj X₀) :=
    (rYH_Y.trans (rYV.map (Rep.resFunctor H.subtype))).trans (Retract.ofIso eResBC)
  rcases retract_or_retract_of_retract_biprod rSplit with hRetVH | hRetX₀
  · exact hRetVH
  · exfalso
    obtain ⟨rRetX₀⟩ := hRetX₀
    obtain ⟨m, B, hB_ind, _, _, ⟨eX₀⟩⟩ := Rep.exists_indecomposable_iso_biproduct_of_field X₀
    have _ : PreservesBiproductsOfShape (Fin m) (repBaseChange (K := K) (G := H) L) :=
      inferInstance
    let eBCX₀ : (repBaseChange L).obj X₀ ≅
        biproduct (fun i : Fin m ↦ (repBaseChange L).obj (B i)) :=
      (repBaseChange L).mapIso eX₀ ≪≫ (repBaseChange L).mapBiproduct B
    obtain ⟨i, ⟨rYH_Bi⟩⟩ := Rep.exists_retract_of_retract_biproduct
      (rRetX₀.trans (Retract.ofIso eBCX₀))
    obtain ⟨P_i, hPi_vtx, ⟨g, hg_not, hPi_sub⟩, _⟩ := hX₀_vtx (B i) (hB_ind i)
      ⟨⟨biproduct.ι B i ≫ eX₀.inv, eX₀.hom ≫ biproduct.π B i, by simp⟩⟩
    have hBCBi_rel : ((repBaseChange L).obj (B i)).IsRelProjective P_i :=
      isRelProjective_repBaseChange hPi_vtx.isRelProjective
    have hYH_rel : Y_H.IsRelProjective P_i :=
      hBCBi_rel.of_retract rYH_Bi.i rYH_Bi.r rYH_Bi.retract
    have hQsubPi := hY.isGreenVertex_right.isSubconjugate_of_isRelProjective_of_field hYH_rel
    exact Subgroup.not_isSubconjugate_subgroupOf_of_notMem hHN hg_not hPi_sub hQsubPi

end GreenCompatibility

end

end Papers.arxiv_2501_17197
