module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, "Smooth geometry of graded
   skew Clifford algebras", arXiv:2511.15113 (v1), https://arxiv.org/abs/2511.15113. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2511_15113.IntegrableCriteria

import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.DFinsupp.Small
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differential Smoothness of Affine Algebras and Singular Counterexamples

This module formalizes under standard Lean axioms Brzeziński and Sitarz's notion of differential
smoothness for affine algebras (`IsDifferentiallySmooth`), its invariance under `k`-algebra
isomorphisms across arbitrary universes (`IsDifferentiallySmooth.congr`), zero-dimensional
smoothness of fields (`isDifferentiallySmooth_self`) versus non-smoothness of higher-rank
finite-dimensional algebras (`not_isDifferentiallySmooth_of_finite_of_one_lt_finrank`), the
positive-characteristic polynomial counterexample `(ZMod 3)[X]`
(`not_isDifferentiallySmooth_zmod3_polynomial`), and the singular coordinate-cross quotient
`k[x, y] / ⟨x y⟩` (`coordCrossQuotient`, `gkDim_coordCrossQuotient`,
`not_exists_connected_integrable_coordCrossQuotient`,
`not_isDifferentiallySmooth_coordCrossQuotient`,
`not_isDifferentiallySmooth_coordCrossQuotient_complex`).

## Main declarations

- `Papers.arxiv_2511_15113.IsDifferentiallySmooth`,
  `Papers.arxiv_2511_15113.IsDifferentiallySmooth.nontrivial`,
  `Papers.arxiv_2511_15113.IsDifferentiallySmooth.congr`: differential smoothness of affine
  algebras over a field, nontriviality, and invariance under `AlgEquiv` across universes.
- `Papers.arxiv_2511_15113.isDifferentiallySmooth_self`,
  `Papers.arxiv_2511_15113.not_isDifferentiallySmooth_of_finite_of_one_lt_finrank`:
  smoothness of `k` in dimension `0` and non-smoothness of finite-dimensional `k`-algebras of
  `finrank > 1`.
- `Papers.arxiv_2511_15113.not_isDifferentiallySmooth_zmod3_polynomial`: in characteristic `3`,
  `(ZMod 3)[X]` fails to be differentially smooth.
- `Papers.arxiv_2511_15113.coordCrossIdeal`, `Papers.arxiv_2511_15113.coordCrossQuotient`,
  `Papers.arxiv_2511_15113.coordCrossMk`, `Papers.arxiv_2511_15113.coordCrossGen`,
  `Papers.arxiv_2511_15113.coordCrossEv`, `Papers.arxiv_2511_15113.adjoin_coordCrossGen_eq_top`,
  `Papers.arxiv_2511_15113.linearIndependent_coordCrossGen_sq`,
  `Papers.arxiv_2511_15113.gkDim_coordCrossQuotient`,
  `Papers.arxiv_2511_15113.not_exists_connected_integrable_coordCrossQuotient`,
  `Papers.arxiv_2511_15113.not_isDifferentiallySmooth_coordCrossQuotient`,
  `Papers.arxiv_2511_15113.not_isDifferentiallySmooth_coordCrossQuotient_complex`:
  the singular coordinate cross `k[x, y] / ⟨x y⟩`, its Gelfand–Kirillov dimension `1`, and the
  nonexistence of a `1`-dimensional connected integrable differential calculus over any field `k`.

## Source correspondence

- `main.tex` (`arXiv:2511.15113v1`), Section 2.1 (lines 454–469):
  - `\label{BrzezinskiSitarz2017Definition2.4}` (lines 454–458): `IsDifferentiallySmooth`,
    `IsDifferentiallySmooth.congr`, `isDifferentiallySmooth_self`,
    `not_isDifferentiallySmooth_of_finite_of_one_lt_finrank`.
  - Remark on `ℂ[x, y] / ⟨x y⟩` (lines 466–468): `coordCrossQuotient`, `gkDim_coordCrossQuotient`,
    `not_exists_connected_integrable_coordCrossQuotient`,
    `not_isDifferentiallySmooth_coordCrossQuotient`,
    `not_isDifferentiallySmooth_coordCrossQuotient_complex`.
  - Characteristic-`3` sharpness counterexample supporting Section 3:
    `not_isDifferentiallySmooth_zmod3_polynomial`.

## Formalization Notes

None in this module.
-/

public section

open MulOpposite
open scoped DirectSum Polynomial

namespace Papers.arxiv_2511_15113

attribute [local instance] DifferentialCalculus.instRing DifferentialCalculus.instAlgebra
  DifferentialCalculus.instGradedAlgebra
universe u v v'

/-! ### 1. Differential smoothness of affine algebras -/

section DifferentialSmoothness

/-- An associative `k`-algebra `A` over a field `k` is **differentially smooth** if `A` is finitely
generated as a `k`-algebra, has integer Gelfand–Kirillov dimension `gkDim k A = n`, and admits an
`n`-dimensional, connected, integrable differential calculus under standard Lean axioms. -/
def IsDifferentiallySmooth (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] : Prop :=
  Algebra.FiniteType k A ∧
    ∃ n : ℕ, Algebra.gkDim k A = (n : EReal) ∧
      ∃ C : DifferentialCalculus k A, C.HasDimension n ∧ C.IsConnected ∧ C.IsIntegrable n

theorem isDifferentiallySmooth_def (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] :
    IsDifferentiallySmooth k A =
      (Algebra.FiniteType k A ∧
        ∃ n : ℕ, Algebra.gkDim k A = (n : EReal) ∧
          ∃ C : DifferentialCalculus k A,
            C.HasDimension n ∧ C.IsConnected ∧ C.IsIntegrable n) := by rfl

@[simp, grind =] theorem isDifferentiallySmooth_iff {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] :
    IsDifferentiallySmooth k A ↔
      Algebra.FiniteType k A ∧
        ∃ n : ℕ, Algebra.gkDim k A = (n : EReal) ∧
          ∃ C : DifferentialCalculus k A,
            C.HasDimension n ∧ C.IsConnected ∧ C.IsIntegrable n := by rfl

/-- Every differentially smooth `k`-algebra is nontrivial. -/
theorem IsDifferentiallySmooth.nontrivial {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] (h : IsDifferentiallySmooth k A) : Nontrivial A := by
  obtain ⟨_, n, _, C, hdim, _, hint⟩ := h
  obtain ⟨D⟩ := C.isIntegrable_iff.mp hint
  obtain ⟨x, y, hxy⟩ := (C.hasDimension_iff.mp hdim).1
  let π := C.volumeLeftProj D.isVolumeForm_integratingVolumeForm
  exact ⟨⟨π x, π y, fun heq ↦ hxy (π.injective heq)⟩⟩

@[simp] private lemma integralForms_mk_apply {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Algebra k A] {C : DifferentialCalculus k A} {m : ℕ}
    (f : C.Forms m →ₗ[Aᵐᵒᵖ] A) (ω : C.Forms m) : (⟨f⟩ : C.IntegralForms m) ω = f ω :=
  congrFun (DifferentialCalculus.IntegralForms.coe_toRightLinearMap ⟨f⟩).symm ω

@[simp] private lemma bimoduleEquiv_mk_apply {k : Type u} {A : Type v} {M N : Type*}
    [CommSemiring k] [Semiring A] [AddCommMonoid M] [AddCommMonoid N]
    [Module k M] [Module k N] [Module A M] [Module A N] [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]
    (e : M ≃ₗ[k] N) (hl : ∀ (a : A) (m : M), e (a • m) = a • e m)
    (hr : ∀ (a : A) (m : M), e (op a • m) = op a • e m) (m : M) :
    (⟨e, hl, hr⟩ : BimoduleEquiv k A M N) m = e m :=
  congrFun (BimoduleEquiv.coe_toLinearEquiv ⟨e, hl, hr⟩).symm m

@[simp] private lemma divergence_mk_apply {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Algebra k A] {C : DifferentialCalculus k A} (f : C.IntegralForms 1 →ₗ[k] A)
    (hl : ∀ (ϕ : C.IntegralForms 1) (a : A),
      f (op a • ϕ) = f ϕ * a + ϕ (C.diff 0 (C.formsZeroEquiv a)))
    (ϕ : C.IntegralForms 1) : (⟨f, hl⟩ : C.Divergence) ϕ = f ϕ :=
  congrFun (DifferentialCalculus.Divergence.coe_toLinearMap ⟨f, hl⟩).symm ϕ

private lemma small_calculus_carrier {k : Type u} {A : Type v} {B : Type v'}
    [CommRing k] [Ring A] [Algebra k A] (e : A ≃ B) (C : DifferentialCalculus k A) :
    Small.{max u v'} C.Ω := by
  have : Small.{max u v'} k :=
    small_of_injective (ULift.up_injective : Function.Injective ULift.up.{v'})
  have : Small.{max u v'} A :=
    small_of_injective
      (ULift.up_injective.comp e.injective : Function.Injective (ULift.up.{u} ∘ e))
  have : Small.{max u v'} ℕ :=
    small_of_injective (ULift.up_injective : Function.Injective ULift.up.{max u v'})
  have : ∀ m : ℕ, Small.{max u v'} (C.𝒜 m) := fun m ↦ by
    have : Small.{max u v'} (Fin m) :=
      small_of_injective (ULift.up_injective : Function.Injective ULift.up.{max u v'})
    let genFun : (Fin m → A) × A → C.𝒜 m := fun p ↦
      ⟨(List.ofFn fun i ↦ C.d (C.ι (p.1 i))).prod * C.ι p.2, by
        rw [C.𝒜_eq_rightDiffSpan m]; exact Submodule.subset_span ⟨p.1, p.2, rfl⟩⟩
    let comb : (((Fin m → A) × A) →₀ k) →ₗ[k] C.𝒜 m := Finsupp.linearCombination k genFun
    have hsurj : Function.Surjective comb := fun ⟨x, hx⟩ ↦ by
      suffices h : ∃ f : ((Fin m → A) × A) →₀ k, (comb f : C.Ω) = x from
        let ⟨f, hf⟩ := h; ⟨f, Subtype.ext hf⟩
      have hx' := C.𝒜_eq_rightDiffSpan m ▸ hx; clear hx
      induction hx' using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨as, aₙ, rfl⟩; exact ⟨Finsupp.single (as, aₙ) 1, by simp [comb, genFun]⟩
      | zero => exact ⟨0, by simp [comb]⟩
      | add _ _ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨f₁, hf₁⟩; rcases ih₂ with ⟨f₂, hf₂⟩
        exact ⟨f₁ + f₂, by rw [map_add, Submodule.coe_add, hf₁, hf₂]⟩
      | smul c _ _ ih =>
        rcases ih with ⟨f, hf⟩; exact ⟨c • f, by rw [map_smul, Submodule.coe_smul_of_tower, hf]⟩
    exact small_of_surjective hsurj
  have : Small.{max u v'} (⨁ m : ℕ, C.𝒜 m) := DFinsupp.small
  exact small_of_injective (DirectSum.decompose C.𝒜).injective

private lemma transportCalculus {k : Type u} {A : Type v} {B : Type v'}
    [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (e : A ≃ₐ[k] B) (C : DifferentialCalculus k A) {n : ℕ}
    (hdim : C.HasDimension n) (hconn : C.IsConnected) (D : C.IntegrableData n) :
    ∃ C' : DifferentialCalculus k B, C'.HasDimension n ∧ C'.IsConnected ∧ C'.IsIntegrable n := by
  have : Small.{max u v'} C.Ω := small_calculus_carrier e.toEquiv C
  let Ω' : Type (max u v') := Shrink.{max u v'} C.Ω
  let E : C.Ω ≃ₐ[k] Ω' := (Shrink.algEquiv k C.Ω).symm
  let 𝒜' : ℕ → Submodule k Ω' := fun m ↦ (C.𝒜 m).map E.toLinearMap
  have hGM : SetLike.GradedMonoid 𝒜' :=
    { one_mem := ⟨1, SetLike.one_mem_graded C.𝒜, map_one E⟩
      mul_mem := by
        rintro _ _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, SetLike.mul_mem_graded hx hy, map_mul E x y⟩ }
  let pEq : ∀ m : ℕ, C.𝒜 m ≃ₗ[k] 𝒜' m :=
    fun m ↦ Submodule.equivMapOfInjective E.toLinearMap E.injective (C.𝒜 m)
  let mapDS : (⨁ m, C.𝒜 m) →ₗ[k] ⨁ m, 𝒜' m :=
    DirectSum.toModule k ℕ _ fun m ↦ (DirectSum.lof k ℕ (fun i ↦ 𝒜' i) m).comp (pEq m).toLinearMap
  let decomp' : Ω' →ₗ[k] ⨁ m, 𝒜' m :=
    mapDS.comp ((DirectSum.decomposeLinearEquiv C.𝒜).toLinearMap.comp E.symm.toLinearMap)
  have hDec' : DirectSum.Decomposition 𝒜' :=
    DirectSum.Decomposition.ofLinearMap 𝒜' decomp'
      (by
        have hE : (DirectSum.coeLinearMap 𝒜' ∘ₗ decomp') ∘ₗ E.toLinearMap = E.toLinearMap :=
          DirectSum.decompose_lhom_ext C.𝒜 fun m ↦ LinearMap.ext fun x ↦ by
            have hp : ((pEq m x : 𝒜' m) : Ω') = E.toLinearMap x := rfl
            simp [decomp', mapDS, hp]
        exact LinearMap.ext fun y ↦ by
          obtain ⟨x, rfl⟩ := E.surjective y
          exact (LinearMap.comp_apply _ _ x).symm.trans (LinearMap.congr_fun hE x))
      (DirectSum.linearMap_ext k fun m ↦ LinearMap.ext fun y ↦ by
        rcases y with ⟨_, ⟨x, hx, rfl⟩⟩
        have hy : (⟨E.toLinearMap x, ⟨x, hx, rfl⟩⟩ : 𝒜' m) = pEq m ⟨x, hx⟩ := rfl
        rw [hy, LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
        have hp : ((pEq m ⟨x, hx⟩ : 𝒜' m) : Ω') = E x := rfl
        have hdec : DirectSum.decomposeLinearEquiv C.𝒜 x =
            DirectSum.lof k ℕ (fun i ↦ C.𝒜 i) m ⟨x, hx⟩ :=
          DirectSum.decomposeLinearEquiv_apply_coe C.𝒜 m ⟨x, hx⟩
        rw [hp]; dsimp only [decomp', mapDS]
        rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
          E.symm_apply_apply, LinearEquiv.coe_toLinearMap, hdec, DirectSum.toModule_lof]; rfl)
  let instGA : GradedAlgebra 𝒜' := { hGM, hDec' with }
  let d' : Ω' →ₗ[k] Ω' := E.toLinearMap ∘ₗ C.d ∘ₗ E.symm.toLinearMap
  let ι' : B →ₐ[k] Ω' := E.toAlgHom.comp (C.ι.comp e.symm.toAlgHom)
  have hlist_E : ∀ {m : ℕ} (as : Fin m → A),
      E ((List.ofFn fun i ↦ C.d (C.ι (as i))).prod) =
        (List.ofFn fun i ↦ d' (ι' (e (as i)))).prod := fun as ↦ by
    rw [map_list_prod]
    exact congrArg List.prod <| List.ext_get (by simp) fun _ _ _ ↦ by simp [d', ι']
  let C' : DifferentialCalculus k B :=
    { Ω := Ω', 𝒜 := 𝒜', d := d', ι := ι'
      isDGA :=
        { map_mem := by rintro _ _ ⟨x, hx, rfl⟩; exact ⟨C.d x, C.isDGA.map_mem hx, by simp [d']⟩
          d_comp_d := LinearMap.ext fun y ↦ by simp [d', C.isDGA.d_d]
          leibniz := by
            rintro _ _ ⟨x, hx, rfl⟩ y; obtain ⟨z, rfl⟩ := E.surjective y
            simp [d', ← map_mul, C.isDGA.leibniz hx z] }
      ι_injective := E.injective.comp (C.ι_injective.comp e.symm.injective)
      range_ι := by
        ext y; simp only [𝒜', Submodule.mem_map, ← C.range_ι, LinearMap.mem_range,
          AlgHom.toLinearMap_apply, ι', AlgHom.comp_apply]
        exact ⟨fun ⟨b, hb⟩ ↦ ⟨C.ι (e.symm b), ⟨e.symm b, rfl⟩, hb⟩,
          fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨e a, by simpa using ha⟩⟩
      density := fun m ↦ le_antisymm
        (by
          rintro _ ⟨x, hx, rfl⟩; rw [C.density m, leftDiffSpan_def] at hx
          refine Submodule.span_induction
            (p := fun x _ ↦ E.toLinearMap x ∈ leftDiffSpan d' ι' m) ?_ (by simp)
            (fun y z _ _ hy hz ↦ by rw [map_add]; exact Submodule.add_mem _ hy hz)
            (fun c y _ hy ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hy) hx
          rintro _ ⟨a₀, as, rfl⟩; rw [leftDiffSpan_def]
          exact Submodule.subset_span ⟨e a₀, fun i ↦ e (as i), by
            change E (C.ι a₀ * _) = _; rw [map_mul, hlist_E]; simp [ι']⟩)
        (by
          rw [leftDiffSpan_def]
          exact Submodule.span_le.mpr fun _ ⟨b₀, bs, h⟩ ↦ h ▸
            ⟨C.ι (e.symm b₀) * (List.ofFn fun i ↦ C.d (C.ι (e.symm (bs i)))).prod,
              by rw [C.density m, leftDiffSpan_def]
                 exact Submodule.subset_span ⟨e.symm b₀, fun i ↦ e.symm (bs i), rfl⟩,
              by change E (C.ι _ * _) = _; rw [map_mul, hlist_E]; simp [ι']⟩) }
  let fEq : ∀ m : ℕ, C.Forms m ≃ₗ[k] C'.Forms m := fun m ↦
    { toFun := fun ω ↦ ⟨E ω.val, ⟨ω.val, ω.mem, rfl⟩⟩
      invFun := fun ω' ↦ ⟨E.symm ω'.val, by
        rcases ω'.mem with ⟨x, hx, hEx⟩; change E x = ω'.val at hEx
        rwa [← hEx, E.symm_apply_apply]⟩
      left_inv := fun ω ↦ DifferentialCalculus.Forms.ext (E.symm_apply_apply ω.val)
      right_inv := fun ω' ↦ DifferentialCalculus.Forms.ext (E.apply_symm_apply ω'.val)
      map_add' := fun ω₁ ω₂ ↦ DifferentialCalculus.Forms.ext (map_add E ω₁.val ω₂.val)
      map_smul' := fun _ _ ↦ DifferentialCalculus.Forms.ext <| by simp [map_smul] }
  have hfEq_left : ∀ (m : ℕ) (a : A) (ω : C.Forms m), fEq m (a • ω) = e a • fEq m ω :=
    fun _ _ _ ↦ DifferentialCalculus.Forms.ext <| by simp [fEq, C', ι', map_mul]
  have hfEq_right : ∀ (m : ℕ) (a : A) (ω : C.Forms m), fEq m (op a • ω) = op (e a) • fEq m ω :=
    fun _ _ _ ↦ DifferentialCalculus.Forms.ext <| by simp [fEq, C', ι', map_mul]
  have hfEq_symm_left : ∀ (m : ℕ) (b : B) (ω' : C'.Forms m),
      (fEq m).symm (b • ω') = e.symm b • (fEq m).symm ω' := fun m b ω' ↦
    (fEq m).injective <| by
      rw [LinearEquiv.apply_symm_apply, hfEq_left, e.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hfEq_symm_right : ∀ (m : ℕ) (b : B) (ω' : C'.Forms m),
      (fEq m).symm (op b • ω') = op (e.symm b) • (fEq m).symm ω' := fun m b ω' ↦
    (fEq m).injective <| by
      rw [LinearEquiv.apply_symm_apply, hfEq_right, e.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
  have hfEq_diff : ∀ (m : ℕ) (ω : C.Forms m), fEq (m + 1) (C.diff m ω) = C'.diff m (fEq m ω) :=
    fun _ _ ↦ DifferentialCalculus.Forms.ext <| by simp [fEq, C', d']
  have hdim' : C'.HasDimension n := by
    rw [C'.hasDimension_iff]; refine ⟨?_, fun m hnm ↦ ?_⟩
    · obtain ⟨x, y, hxy⟩ := (C.hasDimension_iff.mp hdim).1
      exact ⟨⟨fEq n x, fEq n y, fun h ↦ hxy ((fEq n).injective h)⟩⟩
    · have : Subsingleton (C.Forms m) := (C.hasDimension_iff.mp hdim).2 m hnm
      exact ⟨fun _ _ ↦ (fEq m).symm.injective (Subsingleton.elim _ _)⟩
  have hconn' : C'.IsConnected := C'.isConnected_of_imp fun b hb ↦ by
    have hd0 : C.d (C.ι (e.symm b)) = 0 := E.injective <| by simpa [C', d', ι'] using hb
    obtain ⟨c, hc⟩ := (C.isConnected_iff.mp hconn (e.symm b)).mp hd0
    exact ⟨c, by rw [← e.apply_symm_apply b, ← hc, e.commutes]⟩
  let iEq : ∀ m : ℕ, C.IntegralForms m ≃ₗ[k] C'.IntegralForms m := fun m ↦
    { toFun := fun ϕ ↦
        ⟨{ toFun := fun ω' ↦ e (ϕ ((fEq m).symm ω')), map_add' := fun _ _ ↦ by simp [map_add]
           map_smul' := fun r _ ↦ by
             induction r using MulOpposite.rec' with
             | h _ =>
               rw [RingHom.id_apply, hfEq_symm_right,
                 DifferentialCalculus.IntegralForms.map_op_smul, map_mul, e.apply_symm_apply]
               rfl }⟩
      invFun := fun ϕ' ↦
        ⟨{ toFun := fun ω ↦ e.symm (ϕ' (fEq m ω)), map_add' := fun _ _ ↦ by simp [map_add]
           map_smul' := fun r _ ↦ by
             induction r using MulOpposite.rec' with
             | h _ =>
               rw [RingHom.id_apply, hfEq_right,
                 DifferentialCalculus.IntegralForms.map_op_smul, map_mul, e.symm_apply_apply]
               rfl }⟩
      left_inv := fun _ ↦ DifferentialCalculus.IntegralForms.ext fun _ ↦ by simp
      right_inv := fun _ ↦ DifferentialCalculus.IntegralForms.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ DifferentialCalculus.IntegralForms.ext fun _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ DifferentialCalculus.IntegralForms.ext fun _ ↦ by simp [map_smul] }
  let ν' : B ≃ₐ[k] B := e.symm.trans (D.ν.trans e)
  let nabla' : C'.Divergence :=
    { toLinearMap := e.toLinearMap ∘ₗ D.nabla.toLinearMap ∘ₗ (iEq 1).symm.toLinearMap
      leibniz := fun ϕ' b ↦ by
        have hsymm_op : (iEq 1).symm (op b • ϕ') = op (e.symm b) • (iEq 1).symm ϕ' :=
          DifferentialCalculus.IntegralForms.ext fun _ ↦ by simp [iEq, hfEq_left]
        have hf0 : fEq 0 (C.formsZeroEquiv (e.symm b)) = C'.formsZeroEquiv b :=
          DifferentialCalculus.Forms.ext <| by simp [fEq, C', ι']
        simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearEquiv.coe_toLinearMap,
          DifferentialCalculus.Divergence.coe_toLinearMap, hsymm_op, D.nabla.leibniz_apply]
        rw [map_add, map_mul, e.apply_symm_apply]; congr 1; simp [iEq, hfEq_diff, hf0] }
  let twEq : ∀ m : ℕ,
      TwistedBimodule D.ν (C.IntegralForms m) ≃ₗ[k] TwistedBimodule ν' (C'.IntegralForms m) :=
    fun m ↦
      { toFun := fun x ↦ ⟨iEq m x.val⟩, invFun := fun y ↦ ⟨(iEq m).symm y.val⟩
        left_inv := fun x ↦ TwistedBimodule.ext ((iEq m).symm_apply_apply x.val)
        right_inv := fun y ↦ TwistedBimodule.ext ((iEq m).apply_symm_apply y.val)
        map_add' := fun x y ↦ TwistedBimodule.ext (map_add (iEq m) x.val y.val)
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply]; exact TwistedBimodule.ext (by simp [map_smul]) }
  let Θ' : ∀ k' : ℕ, k' ≤ n →
      BimoduleEquiv k B (C'.Forms k') (TwistedBimodule ν' (C'.IntegralForms (n - k'))) :=
    fun k' hk ↦
      { toLinearEquiv := (fEq k').symm.trans ((D.Θ k' hk).toLinearEquiv.trans (twEq (n - k')))
        map_smul_left' := fun _ _ ↦ TwistedBimodule.ext <|
          DifferentialCalculus.IntegralForms.ext fun _ ↦ by simp [twEq, iEq, ν', hfEq_symm_left]
        map_smul_right' := fun _ _ ↦ TwistedBimodule.ext <|
          DifferentialCalculus.IntegralForms.ext fun _ ↦ by
            simp [twEq, iEq, hfEq_symm_left, hfEq_symm_right] }
  have hΘ'_val : ∀ (j : ℕ) (hj : j ≤ n) (ω : C.Forms j) (ζ : C.Forms (n - j)),
      (Θ' j hj (fEq j ω)).val (fEq (n - j) ζ) = e ((D.Θ j hj ω).val ζ) :=
    fun _ _ _ _ ↦ by simp [Θ', twEq, iEq]
  have hcomm' : ∀ (k' : ℕ) (hk : k' + 1 ≤ n) (η' : C'.Forms k'),
      (Θ' (k' + 1) hk (C'.diff k' η')).val =
        nabla'.extend (n - (k' + 1))
          (C'.integralFormsCast (by omega) (Θ' k' (Nat.le_of_succ_le hk) η').val) := by
    intro k' hk η'
    obtain ⟨η, rfl⟩ := (fEq k').surjective η'
    rw [← hfEq_diff]; ext ξ'
    obtain ⟨ξ, rfl⟩ := (fEq (n - (k' + 1))).surjective ξ'
    have hnk : n - k' = n - (k' + 1) + 1 := by omega
    have hcast_fEq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (ω' : C'.Forms m₂),
        (fEq m₁).symm (C'.formsCast hm.symm ω') = C.formsCast hm.symm ((fEq m₂).symm ω') := by
      intro _ _ hm _; subst hm; simp
    have hcast_fEq' : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (ω : C.Forms m₂),
        C'.formsCast hm.symm (fEq m₂ ω) = fEq m₁ (C.formsCast hm.symm ω) := by
      intro _ _ hm _; subst hm; simp
    have hcontract : (iEq 1).symm
        (C'.contractForms
          (C'.integralFormsCast hnk (Θ' k' (Nat.le_of_succ_le hk) (fEq k' η)).val)
          (fEq (n - (k' + 1)) ξ)) =
        C.contractForms
          (C.integralFormsCast hnk (D.Θ k' (Nat.le_of_succ_le hk) η).val) ξ := by
      ext ζ
      have hwedge : (fEq (n - (k' + 1) + 1)).symm
          (C'.wedge (fEq (n - (k' + 1)) ξ) (fEq 1 ζ)) = C.wedge ξ ζ :=
        (fEq (n - (k' + 1) + 1)).injective <| by
          rw [LinearEquiv.apply_symm_apply]
          exact DifferentialCalculus.Forms.ext <| by simp [fEq, map_mul]
      simp [iEq, Θ', twEq, hcast_fEq hnk, hwedge]
    have hdiff_eval : C'.integralFormsCast hnk
        (Θ' k' (Nat.le_of_succ_le hk) (fEq k' η)).val
        (C'.diff (n - (k' + 1)) (fEq (n - (k' + 1)) ξ)) =
        e (C.integralFormsCast hnk (D.Θ k' (Nat.le_of_succ_le hk) η).val
          (C.diff (n - (k' + 1)) ξ)) := by
      rw [← hfEq_diff, C'.integralFormsCast_apply, hcast_fEq' hnk, hΘ'_val,
        C.integralFormsCast_apply]
    rw [hΘ'_val (k' + 1) hk (C.diff k' η) ξ, D.comm k' hk η,
      DifferentialCalculus.Divergence.extend_apply,
      DifferentialCalculus.Divergence.extend_apply, hdiff_eval,
      ← map_smul e ((-1 : k) ^ (n - (k' + 1) + 1)), map_add]
    congr 1; simp [nabla', hcontract]
  exact ⟨C', hdim', hconn', C'.isIntegrable_iff.mpr ⟨⟨nabla', ν', Θ', hcomm'⟩⟩⟩

private lemma isDifferentiallySmooth_map {k : Type u} {A : Type v} {B : Type v'}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] (e : A ≃ₐ[k] B) :
    IsDifferentiallySmooth k A → IsDifferentiallySmooth k B := by
  rintro ⟨hft, n, hgk, C, hdim, hconn, hint⟩
  obtain ⟨D⟩ := C.isIntegrable_iff.mp hint
  exact ⟨Algebra.FiniteType.equiv hft e, n, (Algebra.gkDim_congr e).symm.trans hgk,
    transportCalculus e C hdim hconn D⟩

/-- Differential smoothness is invariant under `k`-algebra isomorphisms across arbitrary
universes. -/
theorem IsDifferentiallySmooth.congr {k : Type u} {A : Type v} {B : Type v'}
    [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] (e : A ≃ₐ[k] B) :
    IsDifferentiallySmooth k A ↔ IsDifferentiallySmooth k B :=
  ⟨isDifferentiallySmooth_map e, isDifferentiallySmooth_map e.symm⟩

/-- Every field `k` is differentially smooth as a `k`-algebra over itself (of dimension `0`). -/
theorem isDifferentiallySmooth_self (k : Type u) [Field k] : IsDifferentiallySmooth k k := by
  let 𝒜0 : ℕ → Submodule k k := fun m ↦ match m with | 0 => ⊤ | _ + 1 => ⊥
  have hGM : SetLike.GradedMonoid 𝒜0 :=
    { one_mem := trivial
      mul_mem := fun {i j x y} hx hy ↦ by
        cases i with
        | zero => cases j with
          | zero => trivial
          | succ _ =>
            dsimp only [𝒜0] at hy ⊢; rw [(Submodule.mem_bot k).mp hy, mul_zero]; exact zero_mem _
        | succ i =>
          rw [show i + 1 + j = (i + j) + 1 by omega]
          dsimp only [𝒜0] at hx ⊢; rw [(Submodule.mem_bot k).mp hx, zero_mul]; exact zero_mem _ }
  let toZero : k →ₗ[k] 𝒜0 0 :=
    { toFun := fun c ↦ ⟨c, trivial⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let decomp : k →ₗ[k] ⨁ m, 𝒜0 m := (DirectSum.lof k ℕ (fun m ↦ 𝒜0 m) 0).comp toZero
  have hDec : DirectSum.Decomposition 𝒜0 :=
    DirectSum.Decomposition.ofLinearMap 𝒜0 decomp (LinearMap.ext fun _ ↦ by simp [decomp, toZero])
      (DirectSum.linearMap_ext k fun m ↦ LinearMap.ext fun y ↦ by
        cases m with
        | zero => ext; simp [decomp, toZero]
        | succ _ =>
          have hy : y = 0 := Subtype.ext ((Submodule.mem_bot k).mp y.2); subst hy; simp)
  let instGA : GradedAlgebra 𝒜0 := { hGM, hDec with }
  let C : DifferentialCalculus k k :=
    { Ω := k, 𝒜 := 𝒜0, d := 0, ι := AlgHom.id k k
      isDGA := { map_mem := fun _ ↦ zero_mem _, d_comp_d := LinearMap.zero_comp _,
                 leibniz := fun _ _ ↦ by simp }
      ι_injective := Function.injective_id
      range_ι := Submodule.ext fun c ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨c, rfl⟩⟩
      density := fun m ↦ by
        cases m with
        | zero =>
          dsimp only [𝒜0]; rw [leftDiffSpan_def]; symm; rw [eq_top_iff]
          rintro c -; exact Submodule.subset_span ⟨c, (Fin.elim0 : Fin 0 → k), by simp⟩
        | succ _ =>
          dsimp only [𝒜0]; rw [leftDiffSpan_def]; symm; rw [eq_bot_iff, Submodule.span_le]
          rintro _ ⟨_, _, rfl⟩; simp [List.ofFn_succ] }
  have hdim : C.HasDimension 0 := by
    rw [C.hasDimension_iff]
    refine ⟨⟨⟨C.formsZeroEquiv 1, 0, fun h ↦
      (one_ne_zero : (1 : k) ≠ 0) (by simpa [C] using congrArg DifferentialCalculus.Forms.val h)⟩⟩,
      fun m hm ↦ ?_⟩
    cases m with
    | zero => omega
    | succ _ =>
      exact ⟨fun x y ↦ DifferentialCalculus.Forms.ext
        (((Submodule.mem_bot k).mp x.mem).trans ((Submodule.mem_bot k).mp y.mem).symm)⟩
  have hconn : C.IsConnected := C.isConnected_of_imp fun a _ ↦ ⟨a, rfl⟩
  have hω : C.IsVolumeForm (C.formsZeroEquiv 1) := by
    rw [C.isVolumeForm_iff,
      show (fun a : k ↦ a • C.formsZeroEquiv 1) = C.formsZeroEquiv from
        funext fun a ↦ by rw [← C.formsZeroEquiv_smul_left, mul_one],
      show (fun a : k ↦ op a • C.formsZeroEquiv 1) = C.formsZeroEquiv from
        funext fun a ↦ by rw [← C.formsZeroEquiv_smul_right, one_mul]]
    exact ⟨C.formsZeroEquiv.bijective, C.formsZeroEquiv.bijective⟩
  exact ⟨inferInstance, 0, by simpa using Algebra.gkDim_eq_zero_of_finite k k, C, hdim, hconn,
    C.isIntegrable_iff.mpr ⟨integrableData_of_dualBasis hω (fun _ ↦ Fin.elim0)
      (fun _ ↦ Fin.elim0) hdim (fun _ _ hk ↦ by omega) (fun _ _ hk ↦ by omega)⟩⟩

/-- Every finite-dimensional `k`-algebra of `k`-dimension strictly greater than `1` fails to be
differentially smooth. -/
theorem not_isDifferentiallySmooth_of_finite_of_one_lt_finrank {k : Type u} {A : Type v}
    [Field k] [Ring A] [Algebra k A] [Module.Finite k A] (hfin : 1 < Module.finrank k A) :
    ¬ IsDifferentiallySmooth k A := by
  rintro ⟨_, n, hgk, C, hdim, hconn, _⟩
  have hn : n = 0 := by exact_mod_cast hgk.symm.trans (Algebra.gkDim_eq_zero_of_finite k A)
  subst hn
  have hsurj : Function.Surjective (Algebra.linearMap k A) := fun a ↦ by
    have hd0 : C.diff 0 (C.formsZeroEquiv a) = 0 :=
      ((C.hasDimension_iff.mp hdim).2 1 zero_lt_one).elim _ 0
    have hd0' : C.d (C.ι a) = 0 := by simpa using congrArg DifferentialCalculus.Forms.val hd0
    exact (C.isConnected_iff.mp hconn a).mp hd0'
  have hle : Module.finrank k A ≤ 1 := by
    calc Module.finrank k A
        = Module.finrank k (⊤ : Submodule k A) := (LinearEquiv.ofTop ⊤ rfl).finrank_eq.symm
      _ = Module.finrank k (LinearMap.range (Algebra.linearMap k A)) := by
          rw [LinearMap.range_eq_top.mpr hsurj]
      _ ≤ Module.finrank k k := LinearMap.finrank_range_le (Algebra.linearMap k A)
      _ = 1 := Module.finrank_self k
  omega

end DifferentialSmoothness

/-! ### 2. Positive-characteristic polynomial counterexample -/

section ZMod3Counterexample

private noncomputable def volumeDerivation {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Algebra k A] (C : DifferentialCalculus k A) {ω : C.Forms 1} (hω : C.IsVolumeForm ω) :
    A →ₗ[k] A where
  toFun a := C.volumeRightProj hω (C.diff 0 (C.formsZeroEquiv a))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' _ _ := by rw [RingHom.id_apply, map_smul, map_smul, C.volumeRightProj_smul_base]

private lemma volumeDerivation_mul {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
    (C : DifferentialCalculus k A) {ω : C.Forms 1} (hω : C.IsVolumeForm ω) (a b : A) :
    volumeDerivation C hω (a * b) =
      volumeDerivation C hω a * b + C.volumeAut hω a * volumeDerivation C hω b := by
  have hdiff : C.diff 0 (C.formsZeroEquiv (a * b)) =
      op b • C.diff 0 (C.formsZeroEquiv a) + a • C.diff 0 (C.formsZeroEquiv b) :=
    DifferentialCalculus.Forms.ext <| by
      rw [DifferentialCalculus.diff_val, DifferentialCalculus.formsZeroEquiv_val, C.d_ι_mul]; simp
  change C.volumeRightProj hω (C.diff 0 (C.formsZeroEquiv (a * b))) = _
  rw [hdiff, map_add, LinearEquiv.map_smul, C.volumeRightProj_smul_left]; rfl

private lemma volumeDerivation_eq_zero_iff {k : Type u} {A : Type v} [CommRing k] [Ring A]
    [Algebra k A] (C : DifferentialCalculus k A) (hconn : C.IsConnected) {ω : C.Forms 1}
    (hω : C.IsVolumeForm ω) (a : A) :
    volumeDerivation C hω a = 0 ↔ a ∈ Set.range (algebraMap k A) := by
  change C.volumeRightProj hω (C.diff 0 (C.formsZeroEquiv a)) = 0 ↔ _
  rw [map_eq_zero_iff (C.volumeRightProj hω) (C.volumeRightProj hω).injective,
    DifferentialCalculus.Forms.ext_iff, DifferentialCalculus.diff_val,
    DifferentialCalculus.formsZeroEquiv_val, DifferentialCalculus.Forms.zero_val]
  exact C.isConnected_iff.mp hconn a

/-- The univariate polynomial algebra `(ZMod 3)[X]` in characteristic `3` is not differentially
smooth under standard Lean axioms, because every algebra automorphism of `(ZMod 3)[X]` forces
every twisted derivation on a `1`-dimensional integrable calculus to annihilate a nonconstant
polynomial. -/
theorem not_isDifferentiallySmooth_zmod3_polynomial :
    ¬ IsDifferentiallySmooth (ZMod 3) (Polynomial (ZMod 3)) := by
  rintro ⟨_, n, hgk, C, _, hconn, hint⟩; obtain ⟨D⟩ := C.isIntegrable_iff.mp hint
  have hn : n = 1 := by exact_mod_cast hgk.symm.trans (Algebra.gkDim_polynomial (ZMod 3))
  subst hn
  let hω := D.isVolumeForm_integratingVolumeForm
  let ν : (ZMod 3)[X] ≃ₐ[ZMod 3] (ZMod 3)[X] := C.volumeAut hω
  let der : (ZMod 3)[X] →ₗ[ZMod 3] (ZMod 3)[X] := volumeDerivation C hω
  have hder_C_mul : ∀ (c : ZMod 3) (f : (ZMod 3)[X]),
      der (Polynomial.C c * f) = Polynomial.C c * der f := fun c f ↦ by
    rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul]
  let p : (ZMod 3)[X] := ν Polynomial.X
  have hqp : (ν.symm Polynomial.X).comp p = Polynomial.X := by
    rw [Polynomial.comp_eq_aeval, show Polynomial.aeval p = ν.toAlgHom from
      Polynomial.algHom_ext (Polynomial.aeval_X p)]
    exact ν.apply_symm_apply Polynomial.X
  obtain ⟨a, ha0, b, hab⟩ :=
      (Polynomial.natDegree_eq_one (p := p)).mp <| Nat.eq_one_of_mul_eq_one_left <| by
    rw [← Polynomial.natDegree_comp, hqp, Polynomial.natDegree_X]
  have hνX : ν Polynomial.X = Polynomial.C a * Polynomial.X + Polynomial.C b := hab.symm
  have ha_cases : a = 1 ∨ a = 2 := by fin_cases a; exacts [absurd rfl ha0, Or.inl rfl, Or.inr rfl]
  let u : (ZMod 3)[X] := der Polynomial.X
  have hX2 : der (Polynomial.X ^ 2) =
      (Polynomial.C (1 + a) * Polynomial.X + Polynomial.C b) * u := by
    rw [sq]; dsimp only [der]; rw [volumeDerivation_mul, show C.volumeAut hω = ν from rfl, hνX,
      map_add, map_one]; dsimp only [u, der]; ring
  rcases ha_cases with rfl | rfl
  · have hX3 : der (Polynomial.X ^ 3) = Polynomial.C (b ^ 2) * u := by
      rw [show (Polynomial.X : (ZMod 3)[X]) ^ 3 = Polynomial.X ^ 2 * Polynomial.X by ring]
      dsimp only [der]; rw [volumeDerivation_mul, show C.volumeAut hω = ν from rfl]
      change der (Polynomial.X ^ 2) * Polynomial.X + ν (Polynomial.X ^ 2) * u = _
      rw [hX2, show (1 + 1 : ZMod 3) = 2 from rfl, map_pow, hνX, map_one, one_mul,
        show ((Polynomial.C (2 : ZMod 3) * Polynomial.X + Polynomial.C b) * u) * Polynomial.X +
            (Polynomial.X + Polynomial.C b) ^ 2 * u =
          ((Polynomial.C (2 : ZMod 3) + 1) * Polynomial.X ^ 2 +
            3 * Polynomial.C b * Polynomial.X + Polynomial.C b ^ 2) * u by ring,
        show (Polynomial.C (2 : ZMod 3) + 1 : (ZMod 3)[X]) = 0 by
          rw [← map_one Polynomial.C, ← map_add]; exact map_zero Polynomial.C,
        show (3 : (ZMod 3)[X]) = 0 by
          change ((3 : ℕ) : (ZMod 3)[X]) = 0; rw [← map_natCast Polynomial.C]; exact map_zero _,
        zero_mul, zero_mul, zero_mul, zero_add, zero_add, ← map_pow]
    obtain ⟨c, hc⟩ := (volumeDerivation_eq_zero_iff C hconn hω _).mp (by
      change der (Polynomial.X ^ 3 - Polynomial.C (b ^ 2) * Polynomial.X) = 0
      rw [map_sub, hX3, hder_C_mul, sub_self])
    have hcoeff := congrArg (fun f : (ZMod 3)[X] ↦ f.coeff 3) hc
    simp only [Polynomial.algebraMap_eq, Polynomial.coeff_C_of_ne_zero (by decide : (3 : ℕ) ≠ 0),
      Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte, Polynomial.coeff_mul_X,
      Polynomial.coeff_C_of_ne_zero (by decide : (2 : ℕ) ≠ 0), sub_zero] at hcoeff
    exact zero_ne_one hcoeff
  · obtain ⟨c, hc⟩ := (volumeDerivation_eq_zero_iff C hconn hω _).mp (by
      change der (Polynomial.X ^ 2 - Polynomial.C b * Polynomial.X) = 0
      rw [map_sub, hX2, show (1 + 2 : ZMod 3) = 0 from rfl, map_zero, zero_mul, zero_add,
        hder_C_mul, sub_self])
    have hcoeff := congrArg (fun f : (ZMod 3)[X] ↦ f.coeff 2) hc
    simp [Polynomial.algebraMap_eq] at hcoeff

end ZMod3Counterexample

/-! ### 3. Singular coordinate-cross quotient `k[x, y] / ⟨x y⟩` -/

section CoordCrossQuotient

/-- Defining principal ideal `⟨X 0 * X 1⟩` of the planar coordinate cross inside
`MvPolynomial (Fin 2) k`. -/
noncomputable def coordCrossIdeal (k : Type u) [CommRing k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k))

theorem coordCrossIdeal_def (k : Type u) [CommRing k] :
    coordCrossIdeal k =
      Ideal.span ({MvPolynomial.X 0 * MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) k)) := by rfl

/-- Coordinate ring `k[x, y] / ⟨x y⟩` of the planar coordinate cross `x y = 0`. -/
noncomputable abbrev coordCrossQuotient (k : Type u) [CommRing k] : Type u :=
  MvPolynomial (Fin 2) k ⧸ coordCrossIdeal k

/-- Canonical `k`-algebra quotient map `MvPolynomial (Fin 2) k →ₐ[k] coordCrossQuotient k`. -/
noncomputable def coordCrossMk {k : Type u} [CommRing k] :
    MvPolynomial (Fin 2) k →ₐ[k] coordCrossQuotient k :=
  Ideal.Quotient.mkₐ k (coordCrossIdeal k)

theorem coordCrossMk_def {k : Type u} [CommRing k] :
    (coordCrossMk : MvPolynomial (Fin 2) k →ₐ[k] coordCrossQuotient k) =
      Ideal.Quotient.mkₐ k (coordCrossIdeal k) := by rfl

theorem coordCrossMk_surjective (k : Type u) [CommRing k] :
    Function.Surjective (coordCrossMk (k := k)) :=
  Ideal.Quotient.mkₐ_surjective k (coordCrossIdeal k)

/-- Coordinate generator `x_i` (`i : Fin 2`) of `coordCrossQuotient k`. -/
noncomputable def coordCrossGen {k : Type u} [CommRing k] (i : Fin 2) : coordCrossQuotient k :=
  coordCrossMk (MvPolynomial.X i)

theorem coordCrossGen_def {k : Type u} [CommRing k] (i : Fin 2) :
    (coordCrossGen i : coordCrossQuotient k) = coordCrossMk (MvPolynomial.X i) := by rfl

@[simp] theorem coordCrossMk_X {k : Type u} [CommRing k] (i : Fin 2) :
    coordCrossMk (MvPolynomial.X i : MvPolynomial (Fin 2) k) = coordCrossGen i := by rfl

@[simp] theorem coordCrossGen_zero_mul_one {k : Type u} [CommRing k] :
    (coordCrossGen 0 : coordCrossQuotient k) * coordCrossGen 1 = 0 := by
  rw [coordCrossGen_def, coordCrossGen_def, ← map_mul, coordCrossMk_def, Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

@[simp] theorem coordCrossGen_one_mul_zero {k : Type u} [CommRing k] :
    (coordCrossGen 1 : coordCrossQuotient k) * coordCrossGen 0 = 0 := by
  rw [mul_comm, coordCrossGen_zero_mul_one]

theorem coordCrossGen_mul_eq_zero {k : Type u} [CommRing k] {i j : Fin 2} (h : i ≠ j) :
    (coordCrossGen i : coordCrossQuotient k) * coordCrossGen j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- The coordinate generators `coordCrossGen 0` and `coordCrossGen 1` generate
`coordCrossQuotient k` as a `k`-algebra. -/
theorem adjoin_coordCrossGen_eq_top (k : Type u) [CommRing k] :
    Algebra.adjoin k (Set.range (coordCrossGen (k := k))) = ⊤ := by
  rw [eq_top_iff]; rintro z -; obtain ⟨P, rfl⟩ := coordCrossMk_surjective k z
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | add _ _ hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X _ i hp =>
    rw [map_mul, coordCrossMk_X]; exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- Branch evaluation `k`-algebra homomorphism `coordCrossQuotient k →ₐ[k] k[X]` sending
`coordCrossGen j` to `Polynomial.X` and the complementary generator to `0`. -/
noncomputable def coordCrossEv {k : Type u} [CommRing k] (j : Fin 2) :
    coordCrossQuotient k →ₐ[k] k[X] :=
  Ideal.Quotient.liftₐ (coordCrossIdeal k)
    (MvPolynomial.aeval fun i : Fin 2 ↦ if i = j then Polynomial.X else 0) fun _ hp ↦ by
      rw [coordCrossIdeal_def] at hp
      refine Submodule.span_induction (fun _ h ↦ by rcases h with rfl; fin_cases j <;> simp)
        (map_zero _) (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [smul_eq_mul, map_mul, hx, mul_zero]) hp

theorem coordCrossEv_mk {k : Type u} [CommRing k] (j : Fin 2) (P : MvPolynomial (Fin 2) k) :
    coordCrossEv j (coordCrossMk P : coordCrossQuotient k) =
      MvPolynomial.aeval (fun i : Fin 2 ↦ if i = j then Polynomial.X else 0) P := by rfl

@[simp] theorem coordCrossEv_gen_self {k : Type u} [CommRing k] (j : Fin 2) :
    coordCrossEv j (coordCrossGen j : coordCrossQuotient k) = Polynomial.X := by
  rw [coordCrossGen_def, coordCrossEv_mk]; simp

@[simp] theorem coordCrossEv_zero_gen_one {k : Type u} [CommRing k] :
    coordCrossEv 0 (coordCrossGen 1 : coordCrossQuotient k) = 0 := by
  rw [coordCrossGen_def, coordCrossEv_mk]; simp

@[simp] theorem coordCrossEv_one_gen_zero {k : Type u} [CommRing k] :
    coordCrossEv 1 (coordCrossGen 0 : coordCrossQuotient k) = 0 := by
  rw [coordCrossGen_def, coordCrossEv_mk]; simp

theorem coordCrossEv_gen_of_ne {k : Type u} [CommRing k] {i j : Fin 2} (h : i ≠ j) :
    coordCrossEv j (coordCrossGen i : coordCrossQuotient k) = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- The squares `x_0 ^ 2` and `x_1 ^ 2` in `coordCrossQuotient k` are `k`-linearly independent over
any commutative ring `k`. -/
theorem linearIndependent_coordCrossGen_sq (k : Type u) [CommRing k] :
    LinearIndependent k (fun i : Fin 2 ↦ (coordCrossGen i : coordCrossQuotient k) ^ 2) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j; rw [Fin.sum_univ_two] at hc
  have hj := congrArg (fun f : k[X] ↦ f.coeff 2) (congrArg (coordCrossEv j) hc)
  fin_cases j <;> simpa [Polynomial.smul_eq_C_mul] using hj

section CoordCrossHelpers

variable {k : Type u} [CommRing k]

@[simp] private lemma coordCrossEv_aeval_gen (j : Fin 2) (p : k[X]) :
    coordCrossEv j (Polynomial.aeval (coordCrossGen j : coordCrossQuotient k) p) = p := by
  have h : (coordCrossEv j).comp (Polynomial.aeval (coordCrossGen j : coordCrossQuotient k)) =
      AlgHom.id k k[X] := Polynomial.algHom_ext (by simp)
  exact AlgHom.congr_fun h p

private lemma coordCross_aeval_zero_ev0_eq_ev1 (z : coordCrossQuotient k) :
    Polynomial.aeval (0 : k) (coordCrossEv 0 z) = Polynomial.aeval (0 : k) (coordCrossEv 1 z) := by
  obtain ⟨P, rfl⟩ := coordCrossMk_surjective k z; rw [coordCrossEv_mk, coordCrossEv_mk]
  have h : (Polynomial.aeval (0 : k)).comp
        (MvPolynomial.aeval fun i : Fin 2 ↦ if i = (0 : Fin 2) then (Polynomial.X : k[X]) else 0) =
      (Polynomial.aeval (0 : k)).comp
        (MvPolynomial.aeval fun i : Fin 2 ↦ if i = (1 : Fin 2) then (Polynomial.X : k[X]) else 0) :=
    MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp
  exact AlgHom.congr_fun h P

private lemma monomial_single_eq (i : Fin 2) (m : ℕ) (c : k) :
    MvPolynomial.monomial (Finsupp.single i m) c =
      algebraMap k (MvPolynomial (Fin 2) k) c * MvPolynomial.X i ^ m := by
  induction m with
  | zero => simp [MvPolynomial.monomial_zero', MvPolynomial.algebraMap_eq]
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ← ih, Finsupp.single_add, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma coordCross_eq_decomp (z : coordCrossQuotient k) :
    ∃ (c₀ : k) (p q : k[X]),
      z = algebraMap k _ c₀ + coordCrossGen 0 * Polynomial.aeval (coordCrossGen 0) p +
        coordCrossGen 1 * Polynomial.aeval (coordCrossGen 1) q := by
  obtain ⟨P, rfl⟩ := coordCrossMk_surjective k z
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs0 : s 0 = 0
    · by_cases hs1 : s 1 = 0
      · have hs : s = 0 := by ext i; fin_cases i <;> assumption
        exact ⟨c, 0, 0, by subst hs; rw [MvPolynomial.monomial_zero']; simp⟩
      · have hs : s = Finsupp.single 1 (s 1) := by ext i; fin_cases i <;> simp [hs0]
        refine ⟨0, 0, Polynomial.monomial (s 1 - 1) c, ?_⟩
        rw [hs, monomial_single_eq, map_mul, map_pow, AlgHom.commutes, coordCrossMk_X]
        simp only [map_zero, Polynomial.aeval_monomial, zero_add, mul_zero, Finsupp.single_eq_same]
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hs1)]
    · by_cases hs1 : s 1 = 0
      · have hs : s = Finsupp.single 0 (s 0) := by ext i; fin_cases i <;> simp [hs1]
        refine ⟨0, Polynomial.monomial (s 0 - 1) c, 0, ?_⟩
        rw [hs, monomial_single_eq, map_mul, map_pow, AlgHom.commutes, coordCrossMk_X]
        simp only [map_zero, Polynomial.aeval_monomial, zero_add, add_zero, mul_zero,
          Finsupp.single_eq_same]
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hs0)]
      · refine ⟨0, 0, 0, ?_⟩
        simp only [map_zero, zero_add, mul_zero, coordCrossMk_def, Ideal.Quotient.mkₐ_eq_mk]
        refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
        let s' : Fin 2 →₀ ℕ := s - (Finsupp.single 0 1 + Finsupp.single 1 1)
        have hs : s = Finsupp.single 0 1 + Finsupp.single 1 1 + s' := by
          ext i; fin_cases i <;> (simp [s']; omega)
        rw [show MvPolynomial.monomial s c =
            (MvPolynomial.X 0 * MvPolynomial.X 1) * MvPolynomial.monomial s' c by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul, one_mul, hs], coordCrossIdeal_def]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  | add _ _ ih₁ ih₂ =>
    obtain ⟨c₁, p₁, q₁, h₁⟩ := ih₁; obtain ⟨c₂, p₂, q₂, h₂⟩ := ih₂
    exact ⟨c₁ + c₂, p₁ + p₂, q₁ + q₂, by
      rw [map_add, h₁, h₂, map_add, map_add, map_add, mul_add, mul_add]; abel⟩

/-- Joint injectivity of the two branch evaluations `coordCrossEv 0` and `coordCrossEv 1` on
`coordCrossQuotient k`. -/
theorem coordCross_joint_injective {z : coordCrossQuotient k}
    (h0 : coordCrossEv 0 z = 0) (h1 : coordCrossEv 1 z = 0) : z = 0 := by
  obtain ⟨c₀, p, q, rfl⟩ := coordCross_eq_decomp z
  have hp0 : Polynomial.C c₀ + Polynomial.X * p = 0 := by
    simpa [AlgHom.commutes, Polynomial.algebraMap_eq] using h0
  have hq0 : Polynomial.C c₀ + Polynomial.X * q = 0 := by
    simpa [AlgHom.commutes, Polynomial.algebraMap_eq] using h1
  have hc0 : c₀ = 0 := by simpa using congrArg (fun f : k[X] ↦ f.coeff 0) hp0
  subst hc0; simp only [map_zero, zero_add] at hp0 hq0 ⊢
  have hp : p = 0 := by
    ext m
    simpa [Polynomial.coeff_X_mul] using congrArg (fun f : k[X] ↦ f.coeff (m + 1)) hp0
  have hq : q = 0 := by
    ext m
    simpa [Polynomial.coeff_X_mul] using congrArg (fun f : k[X] ↦ f.coeff (m + 1)) hq0
  simp [hp, hq]

end CoordCrossHelpers

/-- The coordinate-cross quotient `k[x, y] / ⟨x y⟩` over any field `k` has Gelfand–Kirillov
dimension `1` under standard Lean axioms. -/
theorem gkDim_coordCrossQuotient (k : Type u) [Field k] :
    Algebra.gkDim k (coordCrossQuotient k) = 1 := by
  have hlow : (1 : EReal) ≤ Algebra.gkDim k (coordCrossQuotient k) := by
    rw [← Algebra.gkDim_polynomial k]
    exact Algebra.gkDim_le_of_surjective (coordCrossEv 0)
      fun f ↦ ⟨Polynomial.aeval (coordCrossGen 0) f, coordCrossEv_aeval_gen 0 f⟩
  let evProd : coordCrossQuotient k →ₐ[k] k[X] × k[X] := (coordCrossEv 0).prod (coordCrossEv 1)
  have hinj : Function.Injective evProd := fun z₁ z₂ h ↦ sub_eq_zero.mp <| by
    have hz : evProd (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
    exact coordCross_joint_injective (congrArg Prod.fst hz) (congrArg Prod.snd hz)
  let Fp := Algebra.Filtration.polyDegreeFiltration k
  let F : ℕ → Submodule k (k[X] × k[X]) := fun n ↦ (Fp n).prod (Fp n)
  have hGM : SetLike.GradedMonoid F :=
    { one_mem := ⟨SetLike.one_mem_graded Fp, SetLike.one_mem_graded Fp⟩
      mul_mem := fun {_ _ _ _} hx hy ↦
        ⟨SetLike.mul_mem_graded hx.1 hy.1, SetLike.mul_mem_graded hx.2 hy.2⟩ }
  have hmono : Monotone F := fun _ _ hmn _ hx ↦
    ⟨Algebra.Filtration.mono Fp hmn hx.1, Algebra.Filtration.mono Fp hmn hx.2⟩
  have instRF : IsRingFiltration F (Algebra.Filtration.prev F) :=
    Algebra.Filtration.isRingFiltration hmono
  have instExh : Algebra.Filtration.IsExhaustive F :=
    (Algebra.Filtration.isExhaustive_iff_forall_exists_mem hmono).mpr fun pq ↦ by
      obtain ⟨n₁, hn₁⟩ := Algebra.Filtration.exists_mem Fp pq.1
      obtain ⟨n₂, hn₂⟩ := Algebra.Filtration.exists_mem Fp pq.2
      exact ⟨max n₁ n₂, Algebra.Filtration.mono Fp (le_max_left n₁ n₂) hn₁,
        Algebra.Filtration.mono Fp (le_max_right n₁ n₂) hn₂⟩
  have hFp_eq : ∀ n : ℕ, Fp n = Polynomial.degreeLT k (n + 1) := fun n ↦ by
    dsimp only [Fp]
    rw [Algebra.Filtration.polyDegreeFiltration_def, Polynomial.degreeLT_succ_eq_degreeLE]
  have hFp_fin : ∀ n : ℕ, Module.Finite k (Fp n) := fun n ↦
    Module.Finite.equiv ((LinearEquiv.ofEq _ _ (hFp_eq n)).trans
      (Polynomial.degreeLTEquiv k (n + 1))).symm
  have hFp_rank : ∀ n : ℕ, Module.finrank k (Fp n) = n + 1 := fun n ↦ by
    rw [((LinearEquiv.ofEq _ _ (hFp_eq n)).trans (Polynomial.degreeLTEquiv k (n + 1))).finrank_eq,
      Module.finrank_fin_fun]
  have hF_fin : ∀ n : ℕ, Module.Finite k (F n) := fun n ↦ by
    have := hFp_fin n; exact Module.Finite.equiv (Submodule.prodEquiv (Fp n) (Fp n)).symm
  have hupper : Algebra.gkDim k (k[X] × k[X]) ≤ (1 : EReal) := by
    simpa using Algebra.gkDim_le_of_filtration F hF_fin (d := 1) zero_le_one
      ⟨4, by norm_num, fun n hn ↦ by
        have := hFp_fin n
        rw [(Submodule.prodEquiv (Fp n) (Fp n)).finrank_eq, Module.finrank_prod, hFp_rank,
          Real.rpow_one]
        have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        push_cast; linarith⟩
  exact le_antisymm ((Algebra.gkDim_le_of_injective evProd hinj).trans hupper) hlow

private lemma linear_of_comp_eq_X {k : Type u} [Field k] {P Q : k[X]}
    (hcomp : Q.comp P = Polynomial.X) (hc0 : P.coeff 0 = 0) :
    ∃ a : k, P = Polynomial.C a * Polynomial.X := by
  obtain ⟨a, _, b, hb⟩ :=
      (Polynomial.natDegree_eq_one (p := P)).mp <| Nat.eq_one_of_mul_eq_one_left <| by
    rw [← Polynomial.natDegree_comp, hcomp, Polynomial.natDegree_X]
  have hb0 : b = 0 := by simpa [hc0] using congrArg (fun f : k[X] ↦ f.coeff 0) hb
  exact ⟨a, by subst hb0; simpa using hb.symm⟩

private lemma poly_aeval_mem {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    (S : Subalgebra k R) {x : R} (hx : x ∈ S) (p : k[X]) : Polynomial.aeval x p ∈ S := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add]; exact S.add_mem h₁ h₂
  | monomial n c =>
    rw [Polynomial.aeval_monomial]; exact S.mul_mem (S.algebraMap_mem c) (S.pow_mem hx n)

private lemma algHom_aeval_poly {k R S : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    [Semiring S] [Algebra k S] (φ : R →ₐ[k] S) (x : R) (p : k[X]) :
    φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | monomial n c => simp [Polynomial.aeval_monomial]

/-- There exists no `1`-dimensional, connected, integrable differential calculus over the
coordinate-cross quotient `k[x, y] / ⟨x y⟩` over any field `k` under standard Lean axioms. -/
theorem not_exists_connected_integrable_coordCrossQuotient (k : Type u) [Field k] :
    ¬ ∃ C : DifferentialCalculus k (coordCrossQuotient k),
      C.HasDimension 1 ∧ C.IsConnected ∧ C.IsIntegrable 1 := by
  rintro ⟨C, _, hconn, hint⟩; obtain ⟨D⟩ := C.isIntegrable_iff.mp hint
  let x₀ : coordCrossQuotient k := coordCrossGen 0
  let y₀ : coordCrossQuotient k := coordCrossGen 1
  let hω := D.isVolumeForm_integratingVolumeForm
  let ν : coordCrossQuotient k ≃ₐ[k] coordCrossQuotient k := C.volumeAut hω
  let der : coordCrossQuotient k →ₗ[k] coordCrossQuotient k := volumeDerivation C hω
  have hder_mul : ∀ a b : coordCrossQuotient k, der (a * b) = der a * b + ν a * der b :=
    volumeDerivation_mul C hω
  have hder_eq_zero : ∀ a : coordCrossQuotient k,
      der a = 0 ↔ a ∈ Set.range (algebraMap k (coordCrossQuotient k)) :=
    volumeDerivation_eq_zero_iff C hconn hω
  let u : coordCrossQuotient k := der x₀
  let v : coordCrossQuotient k := der y₀
  let J : Ideal (coordCrossQuotient k) := Ideal.span {u, v}
  have hder_mem_J : ∀ a : coordCrossQuotient k, der a ∈ J := by
    let S : Subalgebra k (coordCrossQuotient k) :=
      { carrier := {a : coordCrossQuotient k | der a ∈ J}
        mul_mem' := fun {a b} ha hb ↦ by
          change der (a * b) ∈ J; rw [hder_mul]
          exact J.add_mem (J.mul_mem_right b ha) (J.mul_mem_left (ν a) hb)
        one_mem' := by
          change der (algebraMap k _ 1) ∈ J; rw [(hder_eq_zero _).mpr ⟨1, rfl⟩]; exact J.zero_mem
        add_mem' := fun {a b} ha hb ↦ by change der (a + b) ∈ J; rw [map_add]; exact J.add_mem ha hb
        algebraMap_mem' := fun c ↦ by
          change der (algebraMap k _ c) ∈ J; rw [(hder_eq_zero _).mpr ⟨c, rfl⟩]; exact J.zero_mem }
    have hxS : x₀ ∈ S := Ideal.subset_span (Set.mem_insert u {v})
    have hyS : y₀ ∈ S := Ideal.subset_span (Set.mem_insert_of_mem u (Set.mem_singleton v))
    intro a; obtain ⟨c₀, p, q, rfl⟩ := coordCross_eq_decomp a
    exact S.add_mem (S.add_mem (S.algebraMap_mem c₀) (S.mul_mem hxS (poly_aeval_mem S hxS p)))
      (S.mul_mem hyS (poly_aeval_mem S hyS q))
  have hone_mem_J : (1 : coordCrossQuotient k) ∈ J := by
    let ω := D.integratingVolumeForm
    suffices h : ∀ ζ ∈ Submodule.span k
        { ζ : C.Ω | ∃ (as : Fin 1 → coordCrossQuotient k) (a₁ : coordCrossQuotient k),
          ζ = (List.ofFn fun i ↦ C.d (C.ι (as i))).prod * C.ι a₁ },
        ∃ η : C.Forms 1, η.val = ζ ∧ C.volumeRightProj hω η ∈ J by
      obtain ⟨η, hη, hJ⟩ := h ω.val (C.𝒜_eq_rightDiffSpan 1 ▸ ω.mem)
      rwa [DifferentialCalculus.Forms.ext hη, C.volumeRightProj_self] at hJ
    intro ζ hζ
    induction hζ using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨as, a₁, rfl⟩
      exact ⟨op a₁ • C.diff 0 (C.formsZeroEquiv (as 0)), by simp,
        by rw [LinearEquiv.map_smul]; exact J.mul_mem_right a₁ (hder_mem_J (as 0))⟩
    | zero => exact ⟨0, rfl, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨η₁, hη₁, h₁⟩; rcases ih₂ with ⟨η₂, hη₂, h₂⟩
      exact ⟨η₁ + η₂, by rw [DifferentialCalculus.Forms.add_val, hη₁, hη₂],
        by rw [map_add]; exact J.add_mem h₁ h₂⟩
    | smul c _ _ ih =>
      rcases ih with ⟨η, hη, hηJ⟩
      exact ⟨c • η, by rw [DifferentialCalculus.Forms.smul_base_val, hη],
        by rw [C.volumeRightProj_smul_base, Algebra.smul_def]; exact J.mul_mem_left _ hηJ⟩
  obtain ⟨u', hu', v', hv', huv1⟩ := Submodule.mem_sup.mp
    ((Set.singleton_union ▸ Ideal.span_union {u} {v}).symm ▸ hone_mem_J :
      (1 : coordCrossQuotient k) ∈ Ideal.span ({u} : Set _) ⊔ Ideal.span ({v} : Set _))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hu'
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hv'
  let ε : k[X] →ₐ[k] k := Polynomial.aeval 0
  let u₀ : k := ε (coordCrossEv 0 u)
  let v₀ : k := ε (coordCrossEv 0 v)
  have hu0_ev1 : ε (coordCrossEv 1 u) = u₀ := (coordCross_aeval_zero_ev0_eq_ev1 u).symm
  have hv0_ev1 : ε (coordCrossEv 1 v) = v₀ := (coordCross_aeval_zero_ev0_eq_ev1 v).symm
  have huv0_ne : ¬ (u₀ = 0 ∧ v₀ = 0) := fun ⟨hu0, hv0⟩ ↦ by
    have h1 := congrArg (fun z : coordCrossQuotient k ↦ ε (coordCrossEv 0 z)) huv1
    simp only [map_add, map_mul, map_one] at h1
    change ε (coordCrossEv 0 r) * u₀ + ε (coordCrossEv 0 s) * v₀ = 1 at h1
    rw [hu0, hv0, mul_zero, mul_zero, add_zero] at h1; exact zero_ne_one h1
  have hxy_zero : x₀ * y₀ = 0 := coordCrossGen_zero_mul_one
  have hrel1 : u * y₀ + ν x₀ * v = 0 := by
    have h0 := hder_mul x₀ y₀; rwa [hxy_zero, map_zero, eq_comm] at h0
  have hrel2 : v * x₀ + ν y₀ * u = 0 := by
    have h0 := hder_mul y₀ x₀; rwa [mul_comm y₀ x₀, hxy_zero, map_zero, eq_comm] at h0
  have hν_mul : ν x₀ * ν y₀ = 0 := by rw [← map_mul, hxy_zero, map_zero]
  have hν0 : coordCrossEv 0 (ν x₀) = 0 ∨ coordCrossEv 0 (ν y₀) = 0 :=
    mul_eq_zero.mp (by rw [← map_mul, hν_mul, map_zero])
  have hν1 : coordCrossEv 1 (ν x₀) = 0 ∨ coordCrossEv 1 (ν y₀) = 0 :=
    mul_eq_zero.mp (by rw [← map_mul, hν_mul, map_zero])
  have hνX_ne0 : ν x₀ ≠ 0 := fun h ↦ by
    have hX0 := congrArg (fun f : k[X] ↦ f.coeff 1)
      (congrArg (coordCrossEv 0) (ν.injective (h.trans (map_zero ν).symm)))
    simp [x₀] at hX0
  have hνY_ne0 : ν y₀ ≠ 0 := fun h ↦ by
    have hY0 := congrArg (fun f : k[X] ↦ f.coeff 1)
      (congrArg (coordCrossEv 1) (ν.injective (h.trans (map_zero ν).symm)))
    simp [y₀] at hY0
  rcases hν0 with h0X | h0Y
  · rcases hν1 with h1X | h1Y
    · exact hνX_ne0 (coordCross_joint_injective h0X h1X)
    · let φ0 : coordCrossQuotient k →ₐ[k] k[X] := (coordCrossEv 0).comp ν.toAlgHom
      let φ1 : coordCrossQuotient k →ₐ[k] k[X] := (coordCrossEv 1).comp ν.toAlgHom
      let P₁ : k[X] := φ0 y₀
      let Q₁ : k[X] := φ1 x₀
      obtain ⟨c₀, _, q, hw⟩ := coordCross_eq_decomp (ν.symm x₀)
      have hcompP : (Polynomial.C c₀ + Polynomial.X * q).comp P₁ = Polynomial.X := by
        have hv := congrArg φ0 hw
        have hl : φ0 (ν.symm x₀) = Polynomial.X := by
          change coordCrossEv 0 (ν (ν.symm x₀)) = _; rw [ν.apply_symm_apply]; simp [x₀]
        simp only [hl, map_add, map_mul, AlgHom.commutes, Polynomial.algebraMap_eq,
          show φ0 (coordCrossGen 0) = 0 from h0X, show φ0 (coordCrossGen 1) = P₁ from rfl,
          zero_mul, add_zero, algHom_aeval_poly, ← Polynomial.comp_eq_aeval] at hv
        rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        exact hv.symm
      have hc0P : P₁.coeff 0 = 0 := by
        have he := coordCross_aeval_zero_ev0_eq_ev1 (ν y₀); rw [h1Y, map_zero] at he
        simpa [P₁, φ0, Polynomial.aeval_def, Polynomial.eval₂_at_zero] using he
      obtain ⟨a, hP₁⟩ := linear_of_comp_eq_X hcompP hc0P
      obtain ⟨c₀', p', _, hw'⟩ := coordCross_eq_decomp (ν.symm y₀)
      have hcompQ : (Polynomial.C c₀' + Polynomial.X * p').comp Q₁ = Polynomial.X := by
        have hv := congrArg φ1 hw'
        have hl : φ1 (ν.symm y₀) = Polynomial.X := by
          change coordCrossEv 1 (ν (ν.symm y₀)) = _; rw [ν.apply_symm_apply]; simp [y₀]
        simp only [hl, map_add, map_mul, AlgHom.commutes, Polynomial.algebraMap_eq,
          show φ1 (coordCrossGen 1) = 0 from h1Y, show φ1 (coordCrossGen 0) = Q₁ from rfl,
          zero_mul, add_zero, algHom_aeval_poly, ← Polynomial.comp_eq_aeval] at hv
        rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
        exact hv.symm
      have hc0Q : Q₁.coeff 0 = 0 := by
        have he := (coordCross_aeval_zero_ev0_eq_ev1 (ν x₀)).symm; rw [h0X, map_zero] at he
        simpa [Q₁, φ1, Polynomial.aeval_def, Polynomial.eval₂_at_zero] using he
      obtain ⟨b, hQ₁⟩ := linear_of_comp_eq_X hcompQ hc0Q
      have hev0_vu : coordCrossEv 0 v + Polynomial.C a * coordCrossEv 0 u = 0 := by
        have he := congrArg (coordCrossEv 0) hrel2
        simp only [map_add, map_mul, map_zero, x₀, coordCrossEv_gen_self] at he
        change coordCrossEv 0 v * Polynomial.X + P₁ * coordCrossEv 0 u = 0 at he
        rw [hP₁, show Polynomial.C a * Polynomial.X * coordCrossEv 0 u =
            (Polynomial.C a * coordCrossEv 0 u) * Polynomial.X by ring, ← add_mul] at he
        exact (mul_eq_zero.mp he).resolve_right Polynomial.X_ne_zero
      have hev1_uv : coordCrossEv 1 u + Polynomial.C b * coordCrossEv 1 v = 0 := by
        have he := congrArg (coordCrossEv 1) hrel1
        simp only [map_add, map_mul, map_zero, y₀, coordCrossEv_gen_self] at he
        change coordCrossEv 1 u * Polynomial.X + Q₁ * coordCrossEv 1 v = 0 at he
        rw [hQ₁, show Polynomial.C b * Polynomial.X * coordCrossEv 1 v =
            (Polynomial.C b * coordCrossEv 1 v) * Polynomial.X by ring, ← add_mul] at he
        exact (mul_eq_zero.mp he).resolve_right Polynomial.X_ne_zero
      have hεC : ∀ c : k, ε (Polynomial.C c) = c := fun c ↦ by simp [ε]
      have hv0_eq : v₀ = -a * u₀ := by
        have he := congrArg ε hev0_vu; rw [map_add, map_mul, map_zero, hεC] at he
        exact (eq_neg_of_add_eq_zero_left he).trans (neg_mul a u₀).symm
      have hu0_eq : u₀ = -b * v₀ := by
        have he := congrArg ε hev1_uv
        rw [map_add, map_mul, map_zero, hεC, hu0_ev1, hv0_ev1] at he
        exact (eq_neg_of_add_eq_zero_left he).trans (neg_mul b v₀).symm
      have hu0_ne : u₀ ≠ 0 := fun hu0 ↦ huv0_ne ⟨hu0, by rw [hv0_eq, hu0, mul_zero]⟩
      have hab1 : a * b = 1 := by
        have hsub : (1 - a * b) * u₀ = 0 := by
          rw [sub_mul, one_mul, show u₀ - a * b * u₀ = -b * (-a * u₀) - a * b * u₀ by
            rw [← hv0_eq, ← hu0_eq]]; ring
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hu0_ne)).symm
      have hkill : der (a • x₀ + y₀) = 0 := by
        rw [map_add, map_smul]; refine coordCross_joint_injective ?_ ?_
        · rw [map_add, map_smul, Polynomial.smul_eq_C_mul, add_comm]; exact hev0_vu
        · rw [map_add, map_smul, Polynomial.smul_eq_C_mul,
            show coordCrossEv 1 (der x₀) = -(Polynomial.C b * coordCrossEv 1 v) from
              eq_neg_of_add_eq_zero_left hev1_uv,
            show coordCrossEv 1 (der y₀) = coordCrossEv 1 v from rfl,
            show Polynomial.C a * -(Polynomial.C b * coordCrossEv 1 v) + coordCrossEv 1 v =
              Polynomial.C (1 - a * b) * coordCrossEv 1 v by
            simp only [map_sub, map_one, map_mul]; ring, hab1, sub_self, map_zero, zero_mul]
      obtain ⟨c, hc⟩ := (hder_eq_zero _).mp hkill
      have hcoeff := congrArg (fun f : k[X] ↦ f.coeff 1) (congrArg (coordCrossEv 1) hc)
      simp [x₀, y₀, Polynomial.algebraMap_eq, AlgHom.commutes] at hcoeff
  · rcases hν1 with h1X | h1Y
    · have hev0_v : coordCrossEv 0 v = 0 := by
        have he := congrArg (coordCrossEv 0) hrel2
        simp only [map_add, map_mul, map_zero, x₀, coordCrossEv_gen_self, h0Y, zero_mul,
          add_zero] at he
        exact (mul_eq_zero.mp he).resolve_right Polynomial.X_ne_zero
      have hev1_u : coordCrossEv 1 u = 0 := by
        have he := congrArg (coordCrossEv 1) hrel1
        simp only [map_add, map_mul, map_zero, y₀, coordCrossEv_gen_self, h1X, zero_mul,
          add_zero] at he
        exact (mul_eq_zero.mp he).resolve_right Polynomial.X_ne_zero
      exact huv0_ne ⟨by rw [← hu0_ev1, hev1_u, map_zero], by dsimp [v₀]; rw [hev0_v, map_zero]⟩
    · exact hνY_ne0 (coordCross_joint_injective h0Y h1Y)

/-- The coordinate-cross quotient `k[x, y] / ⟨x y⟩` over any field `k` is not differentially
smooth. -/
theorem not_isDifferentiallySmooth_coordCrossQuotient (k : Type u) [Field k] :
    ¬ IsDifferentiallySmooth k (coordCrossQuotient k) := by
  rintro ⟨_, n, hgk, C, hdim, hconn, hint⟩
  have hn : n = 1 := by exact_mod_cast hgk.symm.trans (gkDim_coordCrossQuotient k)
  subst hn
  exact not_exists_connected_integrable_coordCrossQuotient k ⟨C, hdim, hconn, hint⟩

/-- Over `ℂ`, the coordinate-cross quotient `ℂ[x, y] / ⟨x y⟩` is not differentially smooth. -/
theorem not_isDifferentiallySmooth_coordCrossQuotient_complex :
    ¬ IsDifferentiallySmooth ℂ (coordCrossQuotient ℂ) :=
  not_isDifferentiallySmooth_coordCrossQuotient ℂ

end CoordCrossQuotient

end Papers.arxiv_2511_15113
