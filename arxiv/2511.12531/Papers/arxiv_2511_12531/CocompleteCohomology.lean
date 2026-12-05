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

public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2511_12531.Extensions
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg
public import TauCeti.Algebra.Lie.Pi

import PaperLib.Algebra.Lie.OuterAction
import PaperLib.Algebra.Lie.SchurMultiplier.FiveTerm
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.FreeModule.Basic
import TauCeti.Algebra.Lie.Extension.Basic

/-!
# Cocomplete Lie Algebras and Cohomological Characterizations

This module formalizes the core definitions and cohomological characterizations in Section 4.1 of
`arXiv:2511.12531`:

1. **Cocomplete Lie algebras** (`IsCocomplete`, `splitsTrivially_of_isCocomplete`,
   `isCocomplete_congr`): definition via trivial splitting of central extensions by
   finite-dimensional abelian Lie algebras, and upgrade to arbitrary central extensions.
2. **Semisimple and direct-sum inheritance** (`isCocomplete_of_isSemisimple`,
   `isCocomplete_fst_of_prod`, `isCocomplete_snd_of_prod`, `isCocomplete_pi_apply`):
   semisimple Lie algebras in characteristic zero are cocomplete, and direct factors inherit
   cocompleteness.
3. **Cohomology with trivial coefficients** (`cohomologyTensorEquiv`,
   `cohomologyTwoEquivSecondCohomology`, `secondCohomologyTensorEquiv`,
   `isCocomplete_iff_subsingleton_secondCohomology`): universal-coefficient tensor decomposition
   `H^p(C, V) ≃ H^p(C, K) ⊗ V` and the criterion `IsCocomplete K C ↔ H²(C, K) = 0`.
4. **Betti numbers** (`bettiNumber`, `bettiNumber_def`,
   `isCocomplete_iff_bettiNumber_two_eq_zero`): `C` is cocomplete if and only if `b₂(C) = 0`.

## Main declarations

* `Papers.arxiv_2511_12531.IsCocomplete`,
  `Papers.arxiv_2511_12531.splitsTrivially_of_isCocomplete`,
  `Papers.arxiv_2511_12531.isCocomplete_congr`
* `Papers.arxiv_2511_12531.isCocomplete_of_isSemisimple`,
  `Papers.arxiv_2511_12531.isCocomplete_fst_of_prod`,
  `Papers.arxiv_2511_12531.isCocomplete_snd_of_prod`,
  `Papers.arxiv_2511_12531.isCocomplete_pi_apply`
* `Papers.arxiv_2511_12531.cohomologyTensorEquiv`,
  `Papers.arxiv_2511_12531.cohomologyTwoEquivSecondCohomology`,
  `Papers.arxiv_2511_12531.secondCohomologyTensorEquiv`,
  `Papers.arxiv_2511_12531.isCocomplete_iff_subsingleton_secondCohomology`
* `Papers.arxiv_2511_12531.bettiNumber`, `Papers.arxiv_2511_12531.bettiNumber_def`,
  `Papers.arxiv_2511_12531.isCocomplete_iff_bettiNumber_two_eq_zero`

## Source correspondence

* `ArXiv_Version.tex`: Definition `D311`, Propositions `P312`, `P43`, `P321`, Lemma
  `H^p(g,V)andH^p(g,K)`, Corollary 4.7.

## Formalization Notes

* None in Section 4.1 statements; Proposition 4.3's proof uses extension retractions directly
  rather than bare Lie-algebra cancellation of direct summands.
-/

public section

namespace Papers.arxiv_2511_12531

open LieAlgebra LieModule.Cohomology Module
open scoped TensorProduct

section DefinitionsAndBasic

universe uK uC uC₁ uC₂ uι uV uE

/-- **Definition 4.1**: a Lie algebra `C` over a field `K` is *cocomplete* if every central
extension `0 → V → E.L → C → 0` by a finite-dimensional abelian Lie algebra `V` splits
trivially. -/
def IsCocomplete (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] : Prop :=
  ∀ (V : Type uK) [LieRing V] [LieAlgebra K V] [IsLieAbelian V] [FiniteDimensional K V]
    (E : LieAlgebra.Extension.{uK, uK, uC, max uK uC} K V C),
    E.incl.range ≤ LieAlgebra.center K E.L → SplitsTrivially E

/-- Definitional expansion of `IsCocomplete`. -/
theorem isCocomplete_def (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] :
    IsCocomplete K C =
      (∀ (V : Type uK) [LieRing V] [LieAlgebra K V] [IsLieAbelian V] [FiniteDimensional K V]
        (E : LieAlgebra.Extension.{uK, uK, uC, max uK uC} K V C),
        E.incl.range ≤ LieAlgebra.center K E.L → SplitsTrivially E) := by rfl

private lemma isCocomplete_of_equiv_same
    {K : Type uK} {C₁ C₂ : Type uC} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (e : C₁ ≃ₗ⁅K⁆ C₂) (h : IsCocomplete K C₂) : IsCocomplete K C₁ := by
  intro V _ _ _ _ E₁ hcent₁
  let E₂ : LieAlgebra.Extension.{uK, uK, uC, max uK uC} K V C₂ :=
    { L := E₁.L
      instLieRing := E₁.instLieRing
      instLieAlgebra := E₁.instLieAlgebra
      incl := E₁.incl
      proj := e.toLieHom.comp E₁.proj
      IsExtension :=
        { ker_eq_bot := E₁.IsExtension.ker_eq_bot
          range_eq_top := (LieHom.range_eq_top _).mpr fun c₂ ↦ by
            obtain ⟨b, hb⟩ := E₁.proj_surjective (e.symm c₂)
            exact ⟨b, by change e (E₁.proj b) = c₂; rw [hb, e.apply_symm_apply]⟩
          exact := by
            ext x
            rw [E₁.IsExtension.exact]
            change E₁.proj x = 0 ↔ e (E₁.proj x) = 0
            exact (map_eq_zero_iff e e.injective).symm } }
  have hsplit := h V E₂ hcent₁
  rw [splitsTrivially_iff_exists_retraction] at hsplit ⊢
  exact hsplit

/-- **Proposition 4.2**: every finite-dimensional semisimple Lie algebra over a field of
characteristic zero is cocomplete. -/
theorem isCocomplete_of_isSemisimple
    {K : Type uK} {C : Type uC} [Field K] [CharZero K]
    [LieRing C] [LieAlgebra K C] [FiniteDimensional K C] [IsSemisimple K C] :
    IsCocomplete K C := by
  intro V _ _ _ _ E hcent
  obtain ⟨s, hs⟩ := E.proj.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr E.proj_surjective)
  have hs' : Function.LeftInverse E.proj s := fun c ↦ LinearMap.congr_fun hs c
  let _ : LieRingModule C V := E.ringModuleOf
  have _ : LieModule K C V := E.lieModuleOf
  have _ : FiniteDimensional K E.L :=
    Module.Finite.equiv ((LieAlgebra.ofProdLinearEquiv (E.twoCocycleOf hs')).trans
      (E.ofTwoCocycleEquiv hs').toLinearEquiv)
  rw [splitsTrivially_iff_exists_section_bracket_zero]
  obtain ⟨q, hq⟩ := exists_section_of_isSemisimple E.proj E.proj_surjective
  exact ⟨q, hq, fun c a ↦ (LieModule.mem_maxTrivSubmodule K E.L E.L _).mp (hcent ⟨a, rfl⟩) (q c)⟩

/-- **Proposition 4.3 (first factor)**: if `C₁ × C₂` is cocomplete, then `C₁` is cocomplete. -/
theorem isCocomplete_fst_of_prod
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (h : IsCocomplete K (C₁ × C₂)) : IsCocomplete K C₁ := by
  intro V _ _ _ _ E₁ hcent₁
  let E : LieAlgebra.Extension.{uK, uK, max uC₁ uC₂, max uK (max uC₁ uC₂)} K V (C₁ × C₂) :=
    { L := E₁.L × C₂
      instLieRing := inferInstance
      instLieAlgebra := inferInstance
      incl := E₁.incl.prod 0
      proj := E₁.proj.prodMap LieHom.id
      IsExtension :=
        { ker_eq_bot := (LieHom.ker_eq_bot _).mpr fun v₁ v₂ hv ↦
            E₁.incl_injective (congrArg Prod.fst hv)
          range_eq_top := (LieHom.range_eq_top _).mpr fun ⟨c₁, c₂⟩ ↦ by
            obtain ⟨b₁, hb₁⟩ := E₁.proj_surjective c₁
            exact ⟨(b₁, c₂), Prod.ext hb₁ rfl⟩
          exact := by
            ext ⟨b₁, c₂⟩
            simp only [LieHom.mem_range]
            constructor
            · rintro ⟨v, hv⟩
              have h1 : E₁.incl v = b₁ := congrArg Prod.fst hv
              have h2 : (0 : C₂) = c₂ := congrArg Prod.snd hv
              subst h2
              exact Prod.ext (h1 ▸ E₁.proj_incl v) rfl
            · intro h
              have h1 : E₁.proj b₁ = 0 := congrArg Prod.fst h
              have h2 : c₂ = 0 := congrArg Prod.snd h
              subst h2
              obtain ⟨v, hv⟩ :=
                (E₁.IsExtension.exact ▸ LieHom.mem_ker.mpr h1 : b₁ ∈ E₁.incl.range)
              exact ⟨v, Prod.ext hv rfl⟩ } }
  have hcent : E.incl.range ≤ LieAlgebra.center K E.L := by
    rintro _ ⟨v, rfl⟩
    change E.incl v ∈ LieAlgebra.center K E.L
    rw [LieModule.mem_maxTrivSubmodule]
    rintro ⟨b₁, c₂⟩
    exact Prod.ext
      ((LieModule.mem_maxTrivSubmodule K E₁.L E₁.L _).mp (hcent₁ ⟨v, rfl⟩) b₁) (lie_zero c₂)
  have hsplit := h V E hcent
  rw [splitsTrivially_iff_exists_retraction] at hsplit ⊢
  obtain ⟨r, hr⟩ := hsplit
  refine ⟨r.comp (LieHom.inl K E₁.L C₂), ?_⟩
  ext v; exact DFunLike.congr_fun hr v

/-- **Proposition 4.3 (second factor)**: if `C₁ × C₂` is cocomplete, then `C₂` is cocomplete. -/
theorem isCocomplete_snd_of_prod
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (h : IsCocomplete K (C₁ × C₂)) : IsCocomplete K C₂ :=
  isCocomplete_fst_of_prod (isCocomplete_of_equiv_same (LieEquiv.prodComm K C₂ C₁) h)

/-- **Proposition 4.3 (indexed family)**: if a product `∀ i, C i` is cocomplete, then each factor
`C i` is cocomplete. -/
theorem isCocomplete_pi_apply
    {K : Type uK} {ι : Type uι} {C : ι → Type uC} [Field K]
    [∀ i, LieRing (C i)] [∀ i, LieAlgebra K (C i)]
    (h : IsCocomplete K (∀ i, C i)) (i : ι) : IsCocomplete K (C i) := by
  classical
  intro V _ _ _ _ E₀ hcent₀
  let Rest := ∀ j : {j : ι // j ≠ i}, C j.1
  let projRest : E₀.L × Rest →ₗ⁅K⁆ ∀ j, C j :=
    { toFun := fun p j ↦ if hj : j = i then hj ▸ E₀.proj p.1 else p.2 ⟨j, hj⟩
      map_add' := fun _ _ ↦ funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]; rfl
      map_smul' := fun _ _ ↦ funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]; rfl
      map_lie' := fun {p₁ p₂} ↦ funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, LieAlgebra.Pi.bracket_apply]; rfl }
  let E : LieAlgebra.Extension.{uK, uK, max uι uC, max uK (max uι uC)} K V (∀ j, C j) :=
    { L := E₀.L × Rest
      instLieRing := inferInstance
      instLieAlgebra := inferInstance
      incl := E₀.incl.prod 0
      proj := projRest
      IsExtension :=
        { ker_eq_bot := (LieHom.ker_eq_bot _).mpr fun _ _ hv ↦
            E₀.incl_injective (congrArg Prod.fst hv)
          range_eq_top := (LieHom.range_eq_top _).mpr fun f ↦ by
            obtain ⟨b, hb⟩ := E₀.proj_surjective (f i)
            refine ⟨(b, fun j ↦ f j.1), funext fun j ↦ ?_⟩
            by_cases hj : j = i
            · subst hj; simp [projRest, hb]
            · simp [projRest, hj]
          exact := by
            ext ⟨b, g⟩
            simp only [LieHom.mem_range, LieHom.prod_apply, projRest]
            constructor
            · rintro ⟨v, hv⟩
              rcases Prod.ext_iff.mp hv with ⟨rfl, rfl⟩
              funext j; by_cases hj : j = i
              · subst hj; simp [E₀.proj_incl]
              · simp [hj]; rfl
            · intro hfg
              have hb : E₀.proj b = 0 := by simpa using congrFun hfg i
              obtain ⟨v, hv⟩ := (E₀.IsExtension.exact ▸ hb : b ∈ E₀.incl.range)
              refine ⟨v, Prod.ext hv ?_⟩
              funext ⟨j, hj⟩
              have hjj := congrFun hfg j; simp [hj] at hjj; exact hjj.symm } }
  have hcent : E.incl.range ≤ LieAlgebra.center K E.L := by
    rintro _ ⟨v, rfl⟩
    change E.incl v ∈ LieAlgebra.center K E.L
    rw [LieModule.mem_maxTrivSubmodule]
    rintro ⟨b, g⟩
    exact Prod.ext
      ((LieModule.mem_maxTrivSubmodule K E₀.L E₀.L _).mp (hcent₀ ⟨v, rfl⟩) b) (lie_zero g)
  have hsplit := h V E hcent
  rw [splitsTrivially_iff_exists_retraction] at hsplit ⊢
  obtain ⟨r, hr⟩ := hsplit
  refine ⟨r.comp (LieHom.inl K E₀.L Rest), ?_⟩
  ext v; exact DFunLike.congr_fun hr v

end DefinitionsAndBasic

section CohomologyTensor

universe uK uC uV

open CategoryTheory TauCeti.LieModule.Cohomology

private lemma compAlternatingMap_d
    {K C V W : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (φ : TrivialLieModule K C V →ₗ[K] TrivialLieModule K C W) (p : ℕ)
    (ω : C [⋀^Fin p]→ₗ[K] TrivialLieModule K C V) :
    φ.compAlternatingMap (d K C (TrivialLieModule K C V) p ω) =
      d K C (TrivialLieModule K C W) p (φ.compAlternatingMap ω) := by
  cases p with
  | zero => ext v; simp [d_zero_apply, trivial_lie_zero]
  | succ p =>
    ext v
    simp only [LinearMap.compAlternatingMap_apply, d_succ_apply, trivial_lie_zero, smul_zero,
      Finset.sum_const_zero, zero_add, map_sum, map_zsmul]

private def trivialCoboundaries
    (K C V : Type*) [Field K] [LieRing C] [LieAlgebra K C] [AddCommGroup V] [Module K V] :
    (p : ℕ) → Submodule K (LinearMap.ker (d K C (TrivialLieModule K C V) p))
  | 0 => ⊥
  | n + 1 => LinearMap.range ((d K C (TrivialLieModule K C V) n).codRestrict _ fun ω ↦ by
      rw [LinearMap.mem_ker, d_d])

private noncomputable def cohomologyEquivQuot
    {K C V : Type*} [Field K] [LieRing C] [LieAlgebra K C] [AddCommGroup V] [Module K V]
    (p : ℕ) :
    cohomology K C (TrivialLieModule K C V) p ≃ₗ[K]
      (LinearMap.ker (d K C (TrivialLieModule K C V) p) ⧸ trivialCoboundaries K C V p) := by
  cases p with
  | zero =>
    let S := (cochainComplex K C (TrivialLieModule K C V)).sc' 0 0 1
    have hg : S.g.hom = d K C (TrivialLieModule K C V) 0 := by
      change ((cochainComplex K C (TrivialLieModule K C V)).d 0 1).hom = _
      rw [cochainComplex_d_succ K C (TrivialLieModule K C V) 0]; rfl
    have hf0 : S.f.hom = 0 := congrArg ModuleCat.Hom.hom
      ((cochainComplex K C (TrivialLieModule K C V)).shape 0 0 (by simp))
    have hker : LinearMap.ker S.g.hom = LinearMap.ker (d K C (TrivialLieModule K C V) 0) :=
      SetLike.ext fun (ω : C [⋀^Fin 0]→ₗ[K] TrivialLieModule K C V) ↦ by
        change S.g.hom ω = 0 ↔ d K C (TrivialLieModule K C V) 0 ω = 0; rw [hg]; rfl
    have hrange : LinearMap.range S.moduleCatToCycles = ⊥ := by
      rw [eq_bot_iff]; rintro ⟨x, hx⟩ ⟨y, hy⟩
      exact Subtype.ext ((congrArg Subtype.val hy).symm.trans
        (by change S.f.hom y = 0; rw [hf0]; rfl))
    have hIso := ((cochainComplex K C (TrivialLieModule K C V)).homologyIsoSc' 0 0 1
      CochainComplex.prev_nat_zero (by simp)).toLinearEquiv
    have hQuot : (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[K]
        (LinearMap.ker (d K C (TrivialLieModule K C V) 0) ⧸ trivialCoboundaries K C V 0) :=
      Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) <| by
        rw [hrange, Submodule.map_bot]; rfl
    exact (hIso.trans S.moduleCatHomologyIso.toLinearEquiv).trans hQuot
  | succ n =>
    let S := (cochainComplex K C (TrivialLieModule K C V)).sc' n (n + 1) (n + 2)
    have hg : S.g.hom = d K C (TrivialLieModule K C V) (n + 1) := by
      change ((cochainComplex K C (TrivialLieModule K C V)).d (n + 1) (n + 2)).hom = _
      rw [cochainComplex_d_succ K C (TrivialLieModule K C V) (n + 1)]; rfl
    have hf : S.f.hom = d K C (TrivialLieModule K C V) n := by
      change ((cochainComplex K C (TrivialLieModule K C V)).d n (n + 1)).hom = _
      rw [cochainComplex_d_succ K C (TrivialLieModule K C V) n]; rfl
    have hker : LinearMap.ker S.g.hom =
        LinearMap.ker (d K C (TrivialLieModule K C V) (n + 1)) :=
      SetLike.ext fun (ω : C [⋀^Fin (n + 1)]→ₗ[K] TrivialLieModule K C V) ↦ by
        change S.g.hom ω = 0 ↔ d K C (TrivialLieModule K C V) (n + 1) ω = 0; rw [hg]; rfl
    have hIso := ((cochainComplex K C (TrivialLieModule K C V)).homologyIsoSc' n (n + 1) (n + 2)
      (CochainComplex.prev_nat_succ n) (by simp)).toLinearEquiv
    have hQuot : (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[K]
        (LinearMap.ker (d K C (TrivialLieModule K C V) (n + 1)) ⧸
          trivialCoboundaries K C V (n + 1)) :=
      Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hker) <| by
        ext ⟨x, hx⟩; rw [Submodule.mem_map]; constructor
        · rintro ⟨⟨z, hz⟩, ⟨y, hy⟩, hzx⟩
          have hy' : S.f.hom y = z := congrArg Subtype.val hy
          rw [hf] at hy'
          exact ⟨y, Subtype.ext (hy'.trans (congrArg Subtype.val hzx))⟩
        · rintro ⟨y, hy⟩
          have hmem : d K C (TrivialLieModule K C V) n y ∈ LinearMap.ker S.g.hom := by
            change S.g.hom (d K C _ n y) = 0; rw [hg]; exact d_d n y
          refine ⟨⟨d K C _ n y, hmem⟩, ⟨y, Subtype.ext (by change S.f.hom y = _; rw [hf]; rfl)⟩,
            Subtype.ext (congrArg Subtype.val hy)⟩
    exact (hIso.trans S.moduleCatHomologyIso.toLinearEquiv).trans hQuot

/-- Induced `K`-linear map on `p`-th Lie algebra cohomology with trivial coefficients from a
linear map `φ : V →ₗ[K] W`. -/
noncomputable def cohomologyTrivialMap
    {K C V W : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (φ : V →ₗ[K] W) (p : ℕ) :
    cohomology K C (TrivialLieModule K C V) p →ₗ[K]
      cohomology K C (TrivialLieModule K C W) p := by
  let ψ : TrivialLieModule K C V →ₗ[K] TrivialLieModule K C W :=
    (TrivialLieModule.equiv K C W).symm.toLinearMap ∘ₗ φ ∘ₗ
      (TrivialLieModule.equiv K C V).toLinearMap
  let mapZ : LinearMap.ker (d K C (TrivialLieModule K C V) p) →ₗ[K]
      LinearMap.ker (d K C (TrivialLieModule K C W) p) :=
    { toFun := fun ⟨ω, hω⟩ ↦ ⟨ψ.compAlternatingMap ω, by
        rw [LinearMap.mem_ker, ← compAlternatingMap_d ψ p ω, LinearMap.mem_ker.mp hω,
          LinearMap.compAlternatingMap_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (LinearMap.compAlternatingMap_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.compAlternatingMap_smul _ _ _) }
  have hle : trivialCoboundaries K C V p ≤ (trivialCoboundaries K C W p).comap mapZ := by
    cases p with
    | zero => exact bot_le
    | succ n =>
      rintro _ ⟨η, rfl⟩
      exact ⟨ψ.compAlternatingMap η, Subtype.ext (compAlternatingMap_d ψ n η).symm⟩
  exact (cohomologyEquivQuot p).symm.toLinearMap ∘ₗ
    Submodule.mapQ _ _ mapZ hle ∘ₗ (cohomologyEquivQuot p).toLinearMap

private lemma cohomologyEquivQuot_map
    {K C V W : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (φ : V →ₗ[K] W) (p : ℕ) (ω : LinearMap.ker (d K C (TrivialLieModule K C V) p)) :
    cohomologyEquivQuot p
        (cohomologyTrivialMap φ p ((cohomologyEquivQuot p).symm (Submodule.mkQ _ ω))) =
      Submodule.mkQ _ ⟨((TrivialLieModule.equiv K C W).symm.toLinearMap ∘ₗ φ ∘ₗ
        (TrivialLieModule.equiv K C V).toLinearMap).compAlternatingMap ω.1, by
        rw [LinearMap.mem_ker, ← compAlternatingMap_d _ p ω.1, LinearMap.mem_ker.mp ω.2,
          LinearMap.compAlternatingMap_zero]⟩ := by simp [cohomologyTrivialMap]

private lemma cohomologyEquivQuot_ext_mk
    {K C V W : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (p : ℕ) {f g : cohomology K C (TrivialLieModule K C V) p →ₗ[K]
      cohomology K C (TrivialLieModule K C W) p}
    (h : ∀ ω : LinearMap.ker (d K C (TrivialLieModule K C V) p),
      cohomologyEquivQuot p (f ((cohomologyEquivQuot p).symm (Submodule.mkQ _ ω))) =
        cohomologyEquivQuot p (g ((cohomologyEquivQuot p).symm (Submodule.mkQ _ ω)))) :
    f = g := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨ω, hq⟩ := Submodule.mkQ_surjective _ (cohomologyEquivQuot p x)
  have hx : x = (cohomologyEquivQuot p).symm (Submodule.mkQ _ ω) :=
    (cohomologyEquivQuot p).injective (by rw [LinearEquiv.apply_symm_apply, hq])
  rw [hx]; exact (cohomologyEquivQuot p).injective (h ω)

private lemma cohomologyTrivialMap_id
    {K C V : Type*} [Field K] [LieRing C] [LieAlgebra K C] [AddCommGroup V] [Module K V]
    (p : ℕ) :
    cohomologyTrivialMap (K := K) (C := C) (LinearMap.id : V →ₗ[K] V) p = LinearMap.id :=
  cohomologyEquivQuot_ext_mk p fun ω ↦ by
    simp only [cohomologyEquivQuot_map, LinearMap.id_apply, LinearEquiv.apply_symm_apply]
    exact congrArg _ (Subtype.ext (AlternatingMap.ext fun _ ↦ rfl))

private lemma cohomologyTrivialMap_comp
    {K C U V W : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ψ : V →ₗ[K] W) (φ : U →ₗ[K] V) (p : ℕ) :
    (cohomologyTrivialMap (K := K) (C := C) ψ p).comp
        (cohomologyTrivialMap (K := K) (C := C) φ p) =
      cohomologyTrivialMap (K := K) (C := C) (ψ.comp φ) p :=
  cohomologyEquivQuot_ext_mk p fun ω ↦ by
    simp only [LinearMap.comp_apply]
    have h2 := congrArg (cohomologyEquivQuot p).symm
      (cohomologyEquivQuot_map (K := K) (C := C) φ p ω)
    rw [LinearEquiv.symm_apply_apply] at h2
    rw [h2, cohomologyEquivQuot_map, cohomologyEquivQuot_map]
    exact congrArg _ (Subtype.ext (AlternatingMap.ext fun _ ↦ rfl))

private lemma cohomologyTrivialMap_add
    {K C V W : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (φ₁ φ₂ : V →ₗ[K] W) (p : ℕ) :
    cohomologyTrivialMap (K := K) (C := C) (φ₁ + φ₂) p =
      cohomologyTrivialMap (K := K) (C := C) φ₁ p +
        cohomologyTrivialMap (K := K) (C := C) φ₂ p :=
  cohomologyEquivQuot_ext_mk p fun ω ↦ by
    simp only [LinearMap.add_apply, map_add, cohomologyEquivQuot_map]
    rw [← map_add]; exact congrArg _ (Subtype.ext (AlternatingMap.ext fun _ ↦ rfl))

private lemma cohomologyTrivialMap_smul
    {K C V W : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (r : K) (φ : V →ₗ[K] W) (p : ℕ) :
    cohomologyTrivialMap (K := K) (C := C) (r • φ) p =
      r • cohomologyTrivialMap (K := K) (C := C) φ p :=
  cohomologyEquivQuot_ext_mk p fun ω ↦ by
    simp only [LinearMap.smul_apply, map_smul, cohomologyEquivQuot_map]
    rw [← map_smul]; exact congrArg _ (Subtype.ext (AlternatingMap.ext fun _ ↦ rfl))

private lemma cohomologyTrivialMap_sum
    {K C V W ι : Type*} [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (s : Finset ι) (φ : ι → (V →ₗ[K] W)) (p : ℕ) :
    cohomologyTrivialMap (K := K) (C := C) (∑ i ∈ s, φ i) p =
      ∑ i ∈ s, cohomologyTrivialMap (K := K) (C := C) (φ i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; ext x
    rw [show (0 : V →ₗ[K] W) = (0 : K) • 0 from by simp, cohomologyTrivialMap_smul, zero_smul]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cohomologyTrivialMap_add, ih]

/-- **Lemma 4.4**: for any Lie algebra `C` over a field `K`, any finite-dimensional vector space
`V` over `K` viewed as a trivial `C`-module, and any degree `p : ℕ`,
`H^p(C, V) ≃ₗ[K] H^p(C, K) ⊗[K] V`. -/
noncomputable def cohomologyTensorEquiv
    (K : Type uK) (C : Type uC) (V : Type uV) [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : ℕ) :
    cohomology K C (TrivialLieModule K C V) p ≃ₗ[K]
      cohomology K C (TrivialLieModule K C K) p ⊗[K] V := by
  let b := Module.finBasis K V
  let fwdBil : cohomology K C (TrivialLieModule K C K) p →ₗ[K]
      V →ₗ[K] cohomology K C (TrivialLieModule K C V) p :=
    { toFun := fun α ↦
        { toFun := fun v ↦
            cohomologyTrivialMap (K := K) (C := C) (LinearMap.toSpanSingleton K V v) p α
          map_add' := fun v₁ v₂ ↦ by
            rw [show LinearMap.toSpanSingleton K V (v₁ + v₂) = LinearMap.toSpanSingleton K V v₁ +
              LinearMap.toSpanSingleton K V v₂ from LinearMap.ext fun _ ↦ smul_add _ _ _,
              cohomologyTrivialMap_add, LinearMap.add_apply]
          map_smul' := fun r v ↦ by
            rw [show LinearMap.toSpanSingleton K V (r • v) =
              r • LinearMap.toSpanSingleton K V v from LinearMap.ext fun _ ↦ smul_comm _ _ _,
              cohomologyTrivialMap_smul, LinearMap.smul_apply, RingHom.id_apply] }
      map_add' := fun α₁ α₂ ↦ by ext v; simp [map_add]
      map_smul' := fun r α ↦ by ext v; simp [map_smul] }
  let inv := TensorProduct.lift fwdBil
  let fwd : cohomology K C (TrivialLieModule K C V) p →ₗ[K]
      cohomology K C (TrivialLieModule K C K) p ⊗[K] V :=
    ∑ i : Fin (finrank K V),
      (TensorProduct.mk K _ V).flip (b i) ∘ₗ cohomologyTrivialMap (K := K) (C := C) (b.coord i) p
  refine LinearEquiv.ofLinearMap fwd inv ?_ ?_
  · apply TensorProduct.ext'
    intro α v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, fwd, TensorProduct.lift.tmul,
      LinearMap.coe_sum, Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    dsimp only [fwdBil, LinearMap.coe_mk, AddHom.coe_mk]
    have hcomp (i : Fin (finrank K V)) :
        cohomologyTrivialMap (K := K) (C := C) (b.coord i) p
          (cohomologyTrivialMap (K := K) (C := C) (LinearMap.toSpanSingleton K V v) p α) =
          b.coord i v • α := by
      rw [← LinearMap.comp_apply, cohomologyTrivialMap_comp,
        show (b.coord i).comp (LinearMap.toSpanSingleton K V v) =
          (b.coord i v) • (LinearMap.id : K →ₗ[K] K) from
          LinearMap.ext fun k ↦ by simp [smul_eq_mul, mul_comm],
        cohomologyTrivialMap_smul, cohomologyTrivialMap_id,
        LinearMap.smul_apply, LinearMap.id_apply]
    simp only [hcomp, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, Basis.coord_apply,
      b.sum_repr v]
  · ext β
    simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, fwd, LinearMap.coe_sum,
      Finset.sum_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.flip_apply,
      TensorProduct.mk_apply, map_sum, TensorProduct.lift.tmul]
    dsimp only [fwdBil, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [← LinearMap.comp_apply, cohomologyTrivialMap_comp]
    rw [← LinearMap.sum_apply, ← cohomologyTrivialMap_sum,
      show ∑ i, (LinearMap.toSpanSingleton K V (b i)).comp (b.coord i) =
        (LinearMap.id : V →ₗ[K] V) from LinearMap.ext fun v ↦ by
          simp [Basis.coord_apply, b.sum_repr v],
      cohomologyTrivialMap_id, LinearMap.id_apply]

/-- Canonical `K`-linear equivalence between degree-2 Chevalley--Eilenberg cohomology
`TauCeti.LieModule.Cohomology.cohomology K C M 2` and discrete second cohomology
`LieModule.Cohomology.secondCohomology K C M`. -/
noncomputable def cohomologyTwoEquivSecondCohomology
    (K : Type uK) (C : Type uC) (M : Type uV) [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup M] [Module K M] [LieRingModule C M] [LieModule K C M] :
    cohomology K C M 2 ≃ₗ[K] secondCohomology K C M := by
  let S := (cochainComplex K C M).sc' 1 2 3
  have hg : S.g.hom = d K C M 2 := by
    change ((cochainComplex K C M).d 2 3).hom = _; rw [cochainComplex_d_succ K C M 2]; rfl
  have hf : S.f.hom = d K C M 1 := by
    change ((cochainComplex K C M).d 1 2).hom = _; rw [cochainComplex_d_succ K C M 1]; rfl
  have hmem_ker (ω : C [⋀^Fin 2]→ₗ[K] M) :
      ω ∈ LinearMap.ker S.g.hom ↔ twoCochainEquiv K C M ω ∈ twoCocycle K C M := by
    change S.g.hom ω = 0 ↔ _
    rw [hg, mem_twoCocycle_iff]
    constructor
    · intro h; ext x y z
      have h' : d K C M 2 ω = 0 := h
      change d₂₃ K C M (twoCochainEquiv K C M ω) x y z = 0
      rw [d₂₃_twoCochainEquiv, h']; rfl
    · intro h; refine AlternatingMap.ext fun v ↦ ?_
      have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      rw [hv]
      change (d K C M 2 ω) ![v 0, v 1, v 2] = 0
      rw [← d₂₃_twoCochainEquiv, h]; rfl
  let eKer : LinearMap.ker S.g.hom ≃ₗ[K] twoCocycle K C M :=
    { toFun := fun ⟨ω, hω⟩ ↦ ⟨twoCochainEquiv K C M ω, (hmem_ker ω).mp hω⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨(twoCochainEquiv K C M).symm c, (hmem_ker _).mpr (by simpa)⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext ((twoCochainEquiv K C M).symm_apply_apply ω)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext ((twoCochainEquiv K C M).apply_symm_apply c) }
  have hIso := ((cochainComplex K C M).homologyIsoSc' 1 2 3
    (CochainComplex.prev_nat_succ 1) (by simp)).toLinearEquiv
  have hQuot : (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[K]
      secondCohomology K C M :=
    Submodule.Quotient.equiv _ _ eKer <| by
      ext ⟨c, hc⟩; rw [Submodule.mem_map, mem_twoCoboundary_iff]; constructor
      · rintro ⟨⟨z, hz⟩, ⟨y, hy⟩, hzc⟩
        let y' : C [⋀^Fin 1]→ₗ[K] M := y
        have hy' : d K C M 1 y' = z := by
          have h1 : S.f.hom y' = z := congrArg Subtype.val hy; rwa [hf] at h1
        refine ⟨oneCochainEquiv K C M y', Subtype.ext ?_⟩
        rw [coe_d₁₂Cocycle, ← twoCochainEquiv_d_one, hy']
        exact congrArg Subtype.val hzc
      · rintro ⟨f, hf'⟩
        let η := (oneCochainEquiv K C M).symm f
        have hmem : d K C M 1 η ∈ LinearMap.ker S.g.hom := by
          change S.g.hom (d K C M 1 η) = 0; rw [hg]; exact d_d 1 η
        refine ⟨⟨d K C M 1 η, hmem⟩,
          ⟨η, Subtype.ext (by change S.f.hom η = d K C M 1 η; rw [hf]; rfl)⟩, Subtype.ext ?_⟩
        change twoCochainEquiv K C M (d K C M 1 η) = c
        rw [twoCochainEquiv_d_one, LinearEquiv.apply_symm_apply]
        exact (coe_d₁₂Cocycle K C M f).symm.trans (congrArg Subtype.val hf')
  exact (hIso.trans S.moduleCatHomologyIso.toLinearEquiv).trans hQuot

/-- **Lemma 4.4 (degree 2, discrete cohomology)**: for any finite-dimensional `K`-vector space
`V`, `secondCohomology K C (TrivialLieModule K C V)` is `K`-linearly isomorphic to
`secondCohomology K C (TrivialLieModule K C K) ⊗[K] V`. -/
noncomputable def secondCohomologyTensorEquiv
    (K : Type uK) (C : Type uC) (V : Type uV) [Field K] [LieRing C] [LieAlgebra K C]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    secondCohomology K C (TrivialLieModule K C V) ≃ₗ[K]
      secondCohomology K C (TrivialLieModule K C K) ⊗[K] V := by
  let eUCV := cohomologyToHomSecondHomologyEquivOfField' K C (TrivialLieModule K C V)
  let eUCK := cohomologyToHomSecondHomologyEquivOfField' K C (TrivialLieModule K C K)
  let eHomV := (TrivialLieModule.equiv K C V).congrRight (M := SecondHomology K C)
  let eDualK : (SecondHomology K C →ₗ[K] TrivialLieModule K C K) ≃ₗ[K]
      Module.Dual K (SecondHomology K C) :=
    (TrivialLieModule.equiv K C K).congrRight
  let eDT : Module.Dual K (SecondHomology K C) ⊗[K] V ≃ₗ[K]
      (SecondHomology K C →ₗ[K] V) :=
    LinearEquiv.ofBijective (dualTensorHom K (SecondHomology K C) V)
      dualTensorHom_bijective_of_finite_projective_right
  exact (eUCV.trans eHomV).trans
    (eDT.symm.trans (TensorProduct.congr (eUCK.trans eDualK).symm (LinearEquiv.refl K V)))

end CohomologyTensor

section CohomologicalCriterion

universe uK uC uC₁ uC₂ uV uE

private lemma subsingleton_dual_iff_subsingleton
    (K : Type uK) (M : Type uV) [Field K] [AddCommGroup M] [Module K M] :
    Subsingleton (Module.Dual K M) ↔ Subsingleton M := by
  refine ⟨fun h ↦ subsingleton_iff_forall_eq 0 |>.mpr fun z ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hz
  let b := Module.Free.chooseBasis K M
  obtain ⟨i, hi⟩ : ∃ i, b.coord i z ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hz (b.repr.injective (Finsupp.ext fun i ↦ by simpa [Basis.coord_apply] using hall i))
  have hf0 : b.coord i = 0 := h.elim (b.coord i) 0
  exact hi (DFunLike.congr_fun hf0 z)

private lemma subsingleton_secondHomology_of_subsingleton_secondCohomology
    {K : Type uK} {C : Type uC} [Field K] [LieRing C] [LieAlgebra K C]
    (h : Subsingleton (secondCohomology K C (TrivialLieModule K C K))) :
    Subsingleton (SecondHomology K C) := by
  let e := cohomologyToHomSecondHomologyEquivOfField' K C (TrivialLieModule K C K)
  let eDual : (SecondHomology K C →ₗ[K] TrivialLieModule K C K) ≃ₗ[K]
      Module.Dual K (SecondHomology K C) :=
    (TrivialLieModule.equiv K C K).congrRight
  exact (subsingleton_dual_iff_subsingleton K (SecondHomology K C)).mp
    ((e.trans eDual).symm.injective.subsingleton)

private lemma splitsTrivially_of_subsingleton_secondCohomology
    {K : Type uK} {C : Type uC} {V : Type uV}
    [Field K] [LieRing C] [LieAlgebra K C] [LieRing V] [LieAlgebra K V] [IsLieAbelian V]
    (hH2 : Subsingleton (secondCohomology K C (TrivialLieModule K C K)))
    (E : LieAlgebra.Extension.{uK, uV, uC, uE} K V C)
    (hcent : E.incl.range ≤ LieAlgebra.center K E.L) : SplitsTrivially E := by
  have _ : Subsingleton (SecondHomology K C) :=
    subsingleton_secondHomology_of_subsingleton_secondCohomology hH2
  have _ : Subsingleton (SecondHomology K C →ₗ[K] TrivialLieModule K C V) := inferInstance
  have hH2V : Subsingleton (secondCohomology K C (TrivialLieModule K C V)) :=
    (cohomologyToHomSecondHomologyEquivOfField' K C
      (TrivialLieModule K C V)).injective.subsingleton
  obtain ⟨s, hs⟩ := E.proj.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr E.proj_surjective)
  have hs' : Function.LeftInverse E.proj s := fun c ↦ LinearMap.congr_fun hs c
  let _ : LieRingModule C V := E.ringModuleOf
  have _ : LieModule K C V := E.lieModuleOf
  have _ : LieModule.IsTrivial C V := ⟨fun c v ↦ by
    apply E.incl_injective; rw [E.incl_lie hs', map_zero]
    exact (LieModule.mem_maxTrivSubmodule K E.L E.L _).mp (hcent ⟨v, rfl⟩) (s c)⟩
  let eId : V ≃ₗ[K] TrivialLieModule K C V := (TrivialLieModule.equiv K C V).symm
  let c0 := twoCocycleMap eId.toLinearMap LieHom.id (E.twoCocycleOf hs')
  obtain ⟨f, hf⟩ := (subsingleton_secondCohomology_iff K C (TrivialLieModule K C V)).mp hH2V c0
  let f0 : C →ₗ[K] V := (TrivialLieModule.equiv K C V).toLinearMap.comp f
  have hf0 (x y : C) : (E.twoCocycleOf hs' : C →ₗ[K] C →ₗ[K] V) x y = - f0 ⁅x, y⁆ := by
    have hxy := congrArg (fun c : twoCocycle K C (TrivialLieModule K C V) ↦
      TrivialLieModule.equiv K C V (c.1 x y)) hf
    rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, map_neg] at hxy
    have hc0 : TrivialLieModule.equiv K C V (c0.1 x y) =
        (E.twoCocycleOf hs' : C →ₗ[K] C →ₗ[K] V) x y := by
      rw [coe_twoCocycleMap, twoCochainMap_apply_apply]
      exact (TrivialLieModule.equiv K C V).apply_symm_apply _
    rw [← hc0, ← hxy]; rfl
  rw [splitsTrivially_iff_exists_section_bracket_zero]
  let q : C →ₗ⁅K⁆ E.L :=
    { toLinearMap := s - E.incl.toLinearMap.comp f0
      map_lie' := fun {x y} ↦ by
        change s ⁅x, y⁆ - E.incl (f0 ⁅x, y⁆) =
          ⁅s x - E.incl (f0 x), s y - E.incl (f0 y)⁆
        have h1 : ⁅s x, E.incl (f0 y)⁆ = 0 :=
          (LieModule.mem_maxTrivSubmodule K E.L E.L _).mp (hcent ⟨f0 y, rfl⟩) (s x)
        have h2' : ⁅s y, E.incl (f0 x)⁆ = 0 :=
          (LieModule.mem_maxTrivSubmodule K E.L E.L _).mp (hcent ⟨f0 x, rfl⟩) (s y)
        have h2 : ⁅E.incl (f0 x), s y⁆ = 0 := by rw [← lie_skew, h2', neg_zero]
        have h3 : ⁅E.incl (f0 x), E.incl (f0 y)⁆ = 0 := by
          rw [← LieHom.map_lie, trivial_lie_zero, map_zero]
        rw [sub_lie, lie_sub, lie_sub, h1, h2, h3, sub_zero, sub_zero, sub_zero]
        have hincl : E.incl (f0 ⁅x, y⁆) = s ⁅x, y⁆ - ⁅s x, s y⁆ := by
          have h := E.incl_twoCocycleOf hs' x y; rw [hf0 x y, map_neg] at h
          rw [← neg_neg (E.incl (f0 ⁅x, y⁆)), h]; abel
        rw [hincl]; abel }
  refine ⟨q, LieHom.ext fun x ↦ ?_, fun c a ↦ ?_⟩
  · change E.proj (s x - E.incl (f0 x)) = x; rw [map_sub, E.proj_incl, sub_zero, hs' x]
  · exact (LieModule.mem_maxTrivSubmodule K E.L E.L _).mp (hcent ⟨a, rfl⟩) (q c)

/-- **Proposition 4.5**: a Lie algebra `C` over a field `K` is cocomplete if and only if
`H²(C, K) = 0`. -/
theorem isCocomplete_iff_subsingleton_secondCohomology
    (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] :
    IsCocomplete K C ↔ Subsingleton (secondCohomology K C (TrivialLieModule K C K)) := by
  constructor
  · intro hC
    let V := AbelianLie K
    have : FiniteDimensional K V := Module.Finite.equiv (AbelianLie.linearEquiv K K)
    let eTriv : TrivialLieModule K C V ≃ₗ[K] TrivialLieModule K C K :=
      (TrivialLieModule.equiv K C V).trans
        ((AbelianLie.linearEquiv K K).symm.trans (TrivialLieModule.equiv K C K).symm)
    suffices hV : Subsingleton (secondCohomology K C (TrivialLieModule K C V)) by
      exact (secondCohomologyEquiv eTriv (LieEquiv.refl : C ≃ₗ⁅K⁆ C)).symm.injective.subsingleton
    rw [subsingleton_secondCohomology_iff]; intro c
    let _ : LieRingModule C V :=
      { bracket := fun _ _ ↦ 0, add_lie := fun _ _ _ ↦ (add_zero 0).symm,
        lie_add := fun _ _ _ ↦ (add_zero 0).symm, leibniz_lie := fun _ _ _ ↦ (add_zero 0).symm }
    have _ : LieModule K C V :=
      { smul_lie := fun _ _ _ ↦ (smul_zero _).symm, lie_smul := fun _ _ _ ↦ (smul_zero _).symm }
    have _ : LieModule.IsTrivial C V := ⟨fun _ _ ↦ rfl⟩
    let cV : twoCocycle K C V :=
      twoCocycleMap (TrivialLieModule.equiv K C V).toLinearMap LieHom.id c
    let E : LieAlgebra.Extension.{uK, uK, uC, max uK uC} K V C :=
      LieAlgebra.Extension.ofTwoCocycle cV
    have hcent : E.incl.range ≤ LieAlgebra.center K E.L := by
      rintro _ ⟨v, rfl⟩; change E.incl v ∈ LieAlgebra.center K E.L
      rw [LieModule.mem_maxTrivSubmodule]; intro x
      let x' : ofTwoCocycle cV := x; change ⁅x', ofProd cV (0, v)⁆ = 0
      rw [bracket_ofTwoCocycle]
      simp only [Equiv.symm_apply_apply, lie_zero, map_zero, trivial_lie_zero, add_zero, sub_zero]
      rfl
    obtain ⟨q, hq, _⟩ := (splitsTrivially_iff_exists_section_bracket_zero _).mp (hC V E hcent)
    let g : C →ₗ[K] TrivialLieModule K C V :=
      { toFun := fun x ↦ (TrivialLieModule.equiv K C V).symm ((ofProd cV).symm (q x)).2
        map_add' := fun x y ↦ by rw [map_add]; rfl
        map_smul' := fun r x ↦ by rw [map_smul]; rfl }
    refine ⟨-g, Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
    have hq_eq (z : C) : q z = ofProd cV (z, TrivialLieModule.equiv K C V (g z)) := by
      apply (ofProd cV).symm.injective; simp only [Equiv.symm_apply_apply]
      exact Prod.ext (DFunLike.congr_fun hq z) (LinearEquiv.apply_symm_apply _ _).symm
    have hlie := q.map_lie x y
    rw [hq_eq ⁅x, y⁆, hq_eq x, hq_eq y] at hlie
    change ofProd cV (⁅x, y⁆, TrivialLieModule.equiv K C V (g ⁅x, y⁆)) =
      ⁅ofProd cV (x, TrivialLieModule.equiv K C V (g x)),
        ofProd cV (y, TrivialLieModule.equiv K C V (g y))⁆ at hlie
    rw [bracket_ofTwoCocycle] at hlie
    have hsnd := congrArg Prod.snd ((ofProd cV).injective hlie)
    simp only [Equiv.symm_apply_apply, trivial_lie_zero, add_zero, sub_zero] at hsnd
    change TrivialLieModule.equiv K C V (g ⁅x, y⁆) = (cV.1 : twoCochain K C V) x y at hsnd
    rw [show (cV.1 : twoCochain K C V) x y = TrivialLieModule.equiv K C V (c.1 x y) by
      rw [coe_twoCocycleMap, twoCochainMap_apply_apply]; rfl] at hsnd
    change (d₁₂Cocycle K C (TrivialLieModule K C V) (-g) : twoCochain K C _) x y = c.1 x y
    rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, LinearMap.neg_apply, neg_neg]
    exact (TrivialLieModule.equiv K C V).injective hsnd
  · intro hH2 V _ _ _ _ E hcent
    exact splitsTrivially_of_subsingleton_secondCohomology hH2 E hcent

/-- **Definition 4.1 (arbitrary-universe splitting)**: if `C` is cocomplete, then **every**
central extension `0 → V → E.L → C → 0` splits trivially, regardless of the universes or
dimension of `V` and `E.L`. -/
theorem splitsTrivially_of_isCocomplete
    {K : Type uK} {C : Type uC} {V : Type uV} [Field K]
    [LieRing C] [LieAlgebra K C] [LieRing V] [LieAlgebra K V] [IsLieAbelian V]
    (hC : IsCocomplete K C) (E : LieAlgebra.Extension.{uK, uV, uC, uE} K V C)
    (hcent : E.incl.range ≤ LieAlgebra.center K E.L) : SplitsTrivially E :=
  splitsTrivially_of_subsingleton_secondCohomology
    ((isCocomplete_iff_subsingleton_secondCohomology K C).mp hC) E hcent

/-- Cocompleteness is preserved under Lie algebra isomorphisms (even across universes). -/
theorem isCocomplete_congr
    {K : Type uK} {C₁ : Type uC₁} {C₂ : Type uC₂} [Field K]
    [LieRing C₁] [LieAlgebra K C₁] [LieRing C₂] [LieAlgebra K C₂]
    (e : C₁ ≃ₗ⁅K⁆ C₂) : IsCocomplete K C₁ ↔ IsCocomplete K C₂ := by
  rw [isCocomplete_iff_subsingleton_secondCohomology,
    isCocomplete_iff_subsingleton_secondCohomology]
  let eTriv : TrivialLieModule K C₁ K ≃ₗ[K] TrivialLieModule K C₂ K :=
    (TrivialLieModule.equiv K C₁ K).trans (TrivialLieModule.equiv K C₂ K).symm
  let eqv := secondCohomologyEquiv eTriv e.symm
  exact ⟨fun _ ↦ eqv.symm.injective.subsingleton, fun _ ↦ eqv.injective.subsingleton⟩

end CohomologicalCriterion

section BettiNumber

universe uK uC

open TauCeti.LieModule.Cohomology

/-- **Corollary 4.7**: the `p`-th Betti number `b_p(C) = dim_K H^p(C, K)` of a Lie algebra `C`
over `K`. -/
noncomputable def bettiNumber
    (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] (p : ℕ) : ℕ :=
  Module.finrank K (cohomology K C (TrivialLieModule K C K) p)

/-- Definitional expansion of `bettiNumber`. -/
theorem bettiNumber_def
    (K : Type uK) (C : Type uC) [Field K] [LieRing C] [LieAlgebra K C] (p : ℕ) :
    bettiNumber K C p = Module.finrank K (cohomology K C (TrivialLieModule K C K) p) := by rfl

/-- **Corollary 4.7**: a finite-dimensional Lie algebra `C` over `K` is cocomplete if and only if
its second Betti number vanishes (`b₂(C) = 0`). -/
theorem isCocomplete_iff_bettiNumber_two_eq_zero
    {K : Type uK} {C : Type uC} [Field K] [LieRing C] [LieAlgebra K C] [FiniteDimensional K C] :
    IsCocomplete K C ↔ bettiNumber K C 2 = 0 := by
  rw [isCocomplete_iff_subsingleton_secondCohomology, bettiNumber]
  let e := cohomologyTwoEquivSecondCohomology K C (TrivialLieModule K C K)
  have _ := Module.Finite.equiv (TrivialLieModule.equiv K C K).symm
  have _ : FiniteDimensional K (cohomology K C (TrivialLieModule K C K) 2) :=
    Module.Finite.equiv e.symm
  rw [e.finrank_eq, Module.finrank_zero_iff (R := K)]

end BettiNumber

end Papers.arxiv_2511_12531
