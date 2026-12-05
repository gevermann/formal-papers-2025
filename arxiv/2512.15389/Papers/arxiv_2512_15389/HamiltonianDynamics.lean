module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fraser Aidan Kelvin Sanders, "Contact
   geometry in infinite dimensions", arXiv:2512.15389, https://arxiv.org/abs/2512.15389.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2512_15389.ContactManifolds
public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Hamiltonian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Contact Hamiltonian Vector Fields (Section 5.1)

This module formalizes Section 5.1 (`060_Hamiltonian_dynamics.tex`, lines 1–66) of Fraser A.K.
Sanders, *Contact geometry in infinite dimensions* (`arXiv:2512.15389`), under standard Lean
axioms:

- **Definition 5.1**: Contactomorphisms, strict contactomorphisms, one-parameter families of
  contactomorphisms, and contact vector fields (`L_X η = f η`), connected directly to
  `Diffeomorph.IsContactomorphism` and `Diffeomorph.IsStrictContactomorphism` from `TauCeti`.
- **Definition 5.2**: The Hamiltonian `H_X = -η(X)` associated to a contact vector field, and
  Hamiltonian vector fields of a function `H` (`IsHamiltonianVectorField`), together with the
  sign-convention bridge to `TauCeti.SmoothForm.IsContactHamiltonianVectorField`.
- **Theorem 5.3**: For a weakly contact form `η`, if `X_H` is a Hamiltonian vector field of `H`
  with `L_{X_H} η = f η`, then `f = -R(H)`, `♭(X_H) = dH - (R(H) + H) η`, and `X_H` is unique;
  moreover, a Hamiltonian vector field exists if and only if `dH - (R(H) + H) η` (equivalently
  `dH`) lies in the range of `♭`, and for a strongly contact form on a Banach manifold, a unique
  smooth Hamiltonian vector field exists for every smooth `H`.
- **Remark 5.4**: The identity `dH(Y) = dη(X_H, Y) + R(H) η(Y)`, the dissipation law
  `(d/dt)(H ∘ γ) = -R(H)(γ t) · H(γ t)` along integral curves of `X_H`, and the closed-form
  exponential integral solution for separable Hamiltonians `H(z, q) = H₀(q) + f(z)` in a chart
  with `R = ∂/∂z` (including the constant-derivative case `f'(z) ≡ κ`).
-/

public section

noncomputable section

open Module Submodule TauCeti
open scoped Manifold Topology ContDiff

namespace Papers.arxiv_2512_15389

/-! ### Definition 5.1: Contactomorphisms, One-Parameter Families, and Contact Vector Fields -/

section Contactomorphisms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Definition 5.1: A diffeomorphism `F : M ≃ₘ⟮I, J⟯ N` is a contactomorphism between `(M, η)`
and `(N, η')` if and only if its pushforward maps the horizontal distribution `ℋ_M = ker η` onto
`ℋ_N = ker η'`. -/
theorem isContactomorphism_iff_map_horizontalDist {F : M ≃ₘ⟮I, J⟯ N}
    {η : SmoothForm I M ℝ 1} {η' : SmoothForm J N ℝ 1} :
    F.IsContactomorphism η η' ↔
      ∀ x : M, (horizontalDist η x).map
        (mfderiv I J F x : TangentSpace I x →ₗ[ℝ] TangentSpace J (F x)) =
          horizontalDist η' (F x) := by
  simp only [horizontalDist_def]
  exact F.isContactomorphism_iff_map_kerDistribution

/-- Definition 5.1 (sub-bundle characterization): For nowhere-vanishing smooth 1-forms `η` and
`η'`, a diffeomorphism `F : M ≃ₘ⟮I, J⟯ N` is a contactomorphism if and only if the pushforward of
`ℋ_M` is a sub-bundle of `ℋ_N`, i.e. `F_* ℋ_M ≤ ℋ_N`. -/
theorem isContactomorphism_iff_map_horizontalDist_le {F : M ≃ₘ⟮I, J⟯ N}
    {η : SmoothForm I M ℝ 1} {η' : SmoothForm J N ℝ 1}
    (hη : ∀ x : M, η.1 x ≠ 0) (hη' : ∀ y : N, η'.1 y ≠ 0) :
    F.IsContactomorphism η η' ↔
      ∀ x : M, (horizontalDist η x).map
        (mfderiv I J F x : TangentSpace I x →ₗ[ℝ] TangentSpace J (F x)) ≤
          horizontalDist η' (F x) := by
  rw [isContactomorphism_iff_map_horizontalDist]
  refine ⟨fun h x ↦ (h x).le, fun hle x ↦ le_antisymm (hle x) fun w hw ↦ ?_⟩
  have hsurj : Function.Surjective (mfderiv I J F x) := by
    intro y
    refine ⟨mfderiv J I F.symm (F x) y, ?_⟩
    have hcomp := ContinuousLinearMap.ext_iff.1
      (mfderiv_comp (I := J) (I' := I) (I'' := J) (f := F.symm) (g := F) (F x)
        (F.contMDiff.mdifferentiable (by simp) (F.symm (F x)))
        (F.symm.contMDiff.mdifferentiable (by simp) (F x))) y
    have hid : (F ∘ F.symm) = id := funext F.apply_symm_apply
    rw [F.symm_apply_apply] at hcomp
    rw [hid, mfderiv_id] at hcomp
    simp at hcomp
    exact hcomp.symm
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : TangentSpace I x, η.1 x ![v₀] ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hη x
    ext u
    have hu : u = ![u 0] := by ext i; fin_cases i; rfl
    rw [hu]
    exact h0 (u 0)
  have hFv₀ : η'.1 (F x) ![mfderiv I J F x v₀] ≠ 0 := by
    intro hzero
    apply hη' (F x)
    ext u
    have hu : u = ![u 0] := by ext i; fin_cases i; rfl
    rw [hu]
    obtain ⟨v, hv⟩ := hsurj (u 0)
    let c : ℝ := η.1 x ![v] / η.1 x ![v₀]
    have hvH : v - c • v₀ ∈ horizontalDist η x := by
      rw [mem_horizontalDist]
      have h1 := map_sub (SmoothForm.degreeOneEquiv η x) v (c • v₀)
      simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
      rw [h1, div_mul_cancel₀ _ hv₀, sub_self]
    have hFvH : mfderiv I J F x (v - c • v₀) ∈ horizontalDist η' (F x) :=
      hle x ⟨v - c • v₀, hvH, rfl⟩
    rw [mem_horizontalDist, map_sub, map_smul] at hFvH
    have h2 := map_sub (SmoothForm.degreeOneEquiv η' (F x)) (mfderiv I J F x v)
      (c • mfderiv I J F x v₀)
    simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h2
    rw [h2, hzero, mul_zero, sub_zero, hv] at hFvH
    exact hFvH
  obtain ⟨v, rfl⟩ := hsurj w
  refine ⟨v, ?_, rfl⟩
  change v ∈ horizontalDist η x
  rw [mem_horizontalDist]
  let c : ℝ := η.1 x ![v] / η.1 x ![v₀]
  have hvH : v - c • v₀ ∈ horizontalDist η x := by
    rw [mem_horizontalDist]
    have h1 := map_sub (SmoothForm.degreeOneEquiv η x) v (c • v₀)
    simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h1
    rw [h1, div_mul_cancel₀ _ hv₀, sub_self]
  have hFvH : mfderiv I J F x (v - c • v₀) ∈ horizontalDist η' (F x) :=
    hle x ⟨v - c • v₀, hvH, rfl⟩
  rw [mem_horizontalDist, map_sub, map_smul] at hFvH
  have h2 := map_sub (SmoothForm.degreeOneEquiv η' (F x)) (mfderiv I J F x v)
    (c • mfderiv I J F x v₀)
  simp only [SmoothForm.degreeOneEquiv_apply_apply_vec, map_smul, smul_eq_mul] at h2
  rw [h2, mem_horizontalDist.1 hw, zero_sub, neg_eq_zero, mul_eq_zero] at hFvH
  have hc0 : c = 0 := hFvH.resolve_right hFv₀
  exact (div_eq_zero_iff.1 hc0).resolve_right hv₀

/-- Definition 5.1 (pullback characterization): For a nowhere-vanishing 1-form `η`, a
diffeomorphism `F : M ≃ₘ⟮I, J⟯ N` is a contactomorphism if and only if `F* η' = f • η` for some
nowhere-vanishing smooth function `f : M → ℝ`. -/
theorem isContactomorphism_iff_exists_fun_smul {F : M ≃ₘ⟮I, J⟯ N}
    {η : SmoothForm I M ℝ 1} {η' : SmoothForm J N ℝ 1} (hη : ∀ x : M, η.1 x ≠ 0) :
    F.IsContactomorphism η η' ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ x : M, f x ≠ 0) ∧
        ∀ x : M, (SmoothForm.mpullback F F.contMDiff η').1 x = f x • η.1 x := by
  rw [F.isContactomorphism_iff_existsUnique_fun_smul hη]
  exact ⟨fun ⟨f, hf, _⟩ ↦ ⟨f, hf⟩, fun ⟨f, hf, hf₀, hpull⟩ ↦
    (F.isContactomorphism_iff_existsUnique_fun_smul hη).1 <| by
      rw [Diffeomorph.isContactomorphism_def]
      exact SmoothForm.kerDistribution_of_eq_smul hf₀ hpull⟩

/-- Definition 5.1: A diffeomorphism `F : M ≃ₘ⟮I, J⟯ N` is a strict contactomorphism if and only
if `F* η' = η`. -/
theorem isStrictContactomorphism_iff {F : M ≃ₘ⟮I, J⟯ N}
    {η : SmoothForm I M ℝ 1} {η' : SmoothForm J N ℝ 1} :
    F.IsStrictContactomorphism η η' ↔ SmoothForm.mpullback F F.contMDiff η' = η :=
  F.isStrictContactomorphism_def

/-- Definition 5.1: A one-parameter family `F : ℝ → M ≃ₘ⟮I, I⟯ M` of diffeomorphisms of `(M, η)`
is a **one-parameter family of contactomorphisms** if every `F t` is a contactomorphism of `η`. -/
def IsContactomorphismFamily (η : SmoothForm I M ℝ 1) (F : ℝ → M ≃ₘ⟮I, I⟯ M) : Prop :=
  ∀ t : ℝ, (F t).IsContactomorphism η η

theorem isContactomorphismFamily_def (η : SmoothForm I M ℝ 1) (F : ℝ → M ≃ₘ⟮I, I⟯ M) :
    IsContactomorphismFamily η F ↔ ∀ t : ℝ, (F t).IsContactomorphism η η :=
  Iff.rfl

/-- A one-parameter family of diffeomorphisms is a family of contactomorphisms if and only if
each `F t` preserves the horizontal distribution `ℋ = ker η`. -/
theorem isContactomorphismFamily_iff_map_horizontalDist {η : SmoothForm I M ℝ 1}
    {F : ℝ → M ≃ₘ⟮I, I⟯ M} :
    IsContactomorphismFamily η F ↔
      ∀ (t : ℝ) (x : M), (horizontalDist η x).map
        (mfderiv I I (F t) x : TangentSpace I x →ₗ[ℝ] TangentSpace I (F t x)) =
          horizontalDist η (F t x) := by
  simp only [isContactomorphismFamily_def, isContactomorphism_iff_map_horizontalDist]

/-- For a nowhere-vanishing 1-form `η`, a one-parameter family `F` is a family of
contactomorphisms if and only if `(F t)* η = f_t • η` for some smooth nowhere-vanishing `f_t`. -/
theorem isContactomorphismFamily_iff_exists_fun_smul {η : SmoothForm I M ℝ 1}
    {F : ℝ → M ≃ₘ⟮I, I⟯ M} (hη : ∀ x : M, η.1 x ≠ 0) :
    IsContactomorphismFamily η F ↔
      ∀ t : ℝ, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ x : M, f x ≠ 0) ∧
        ∀ x : M, (SmoothForm.mpullback (F t) (F t).contMDiff η).1 x = f x • η.1 x := by
  simp only [isContactomorphismFamily_def, isContactomorphism_iff_exists_fun_smul hη]

/-- Definition 5.1: A vector field `X` on `(M, η)` is a **contact vector field** if there exists
a smooth function `f : M → ℝ` such that `L_X η = f • η`. -/
def IsContactVectorField (η : SmoothForm I M ℝ 1) (X : (x : M) → TangentSpace I x) : Prop :=
  ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ mlieDerivForm X η.1 = fun x ↦ f x • η.1 x

theorem isContactVectorField_iff (η : SmoothForm I M ℝ 1) (X : (x : M) → TangentSpace I x) :
    IsContactVectorField η X ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ mlieDerivForm X η.1 = fun x ↦ f x • η.1 x :=
  Iff.rfl

end Contactomorphisms

/-! ### Definition 5.2 & Theorem 5.3: Hamiltonian Vector Fields and Uniqueness -/

section HamiltonianVectorFields

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Definition 5.2: The **Hamiltonian** associated to a vector field `X` on `(M, η)` is
`H_X(x) = -η_x(X_x)`. -/
def contactHamiltonianOf (η : SmoothForm I M ℝ 1) (X : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  -(η.1 x ![X x])

theorem contactHamiltonianOf_def (η : SmoothForm I M ℝ 1) (X : (x : M) → TangentSpace I x) :
    contactHamiltonianOf η X = fun x ↦ -(η.1 x ![X x]) := by
  rfl

@[simp]
theorem contactHamiltonianOf_apply (η : SmoothForm I M ℝ 1) (X : (x : M) → TangentSpace I x)
    (x : M) : contactHamiltonianOf η X x = -(η.1 x ![X x]) := by
  rfl

/-- Definition 5.2: A vector field `X` is a **Hamiltonian vector field** of `H : M → ℝ` with
respect to `η` if `η(X) = -H` and `L_X η = f • η` for some function `f : M → ℝ`. -/
def IsHamiltonianVectorField (η : SmoothForm I M ℝ 1) (H : M → ℝ)
    (X : (x : M) → TangentSpace I x) : Prop :=
  (∀ x : M, η.1 x ![X x] = -H x) ∧ ∃ f : M → ℝ, mlieDerivForm X η.1 = fun x ↦ f x • η.1 x

theorem isHamiltonianVectorField_iff (η : SmoothForm I M ℝ 1) (H : M → ℝ)
    (X : (x : M) → TangentSpace I x) :
    IsHamiltonianVectorField η H X ↔
      (∀ x : M, η.1 x ![X x] = -H x) ∧ ∃ f : M → ℝ, mlieDerivForm X η.1 = fun x ↦ f x • η.1 x :=
  Iff.rfl

/-- Every contact vector field `X` is a Hamiltonian vector field for its associated Hamiltonian
`H_X = -η(X)`. -/
theorem IsContactVectorField.isHamiltonianVectorField_contactHamiltonianOf
    {η : SmoothForm I M ℝ 1} {X : (x : M) → TangentSpace I x} (hX : IsContactVectorField η X) :
    IsHamiltonianVectorField η (contactHamiltonianOf η X) X := by
  obtain ⟨f, _, hf⟩ := hX
  exact ⟨fun x ↦ by simp [contactHamiltonianOf_apply], f, hf⟩

/-- Bridge to `TauCeti.SmoothForm.IsContactHamiltonianVectorField`: the paper's sign convention
`η(X_H) = -H` corresponds to `TauCeti`'s contact Hamiltonian vector field for `-H`. -/
theorem isHamiltonianVectorField_iff_tauCeti [FiniteDimensional ℝ E]
    {η : SmoothForm I M ℝ 1} (hη : η.IsContactForm) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x}
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M))) :
    IsHamiltonianVectorField η H X ↔ η.IsContactHamiltonianVectorField (-H) X := by
  rw [hη.isContactHamiltonianVectorField_iff_mlieDerivForm hXd, isHamiltonianVectorField_iff]
  rfl

/-- Theorem 5.3 (multiplier formula): If `η` is a weakly contact form, `X` is a differentiable
vector field satisfying `η(X) = -H` and `L_X η = c • η` at `x`, then `c = -R(H)(x)`. -/
theorem IsWeaklyContactForm.eq_neg_mvfderiv_reebVectorField
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x} (hH : ∀ y : M, η.1 y ![X y] = -H y) {x : M}
    (hXd : MDifferentiableAt I I.tangent (fun y ↦ (X y : TangentBundle I M)) x) {c : ℝ}
    (hc : mlieDerivForm X η.1 x = c • η.1 x) :
    c = -(mvfderiv I H x (reebVectorField η x)) := by
  have h := mlieDerivForm_apply_eq_mextDeriv_add (f := -H) hH (η.mdifferentiableAt x) hXd
    (reebVectorField η x)
  rw [hc, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hη.apply_reebVectorField,
    hη.mextDeriv_reebVectorField_right, mul_one, zero_add, mvfderiv_neg,
    FunLike.coe_neg, Pi.neg_apply] at h
  exact h

/-- Theorem 5.3 (equation `(*)`): For a weakly contact form `η` and a differentiable Hamiltonian
vector field `X` of `H`, the contact flat map satisfies `♭(X) = dH - (R(H) + H) η`. -/
theorem IsWeaklyContactForm.contactFlat_eq_of_isHamiltonianVectorField
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x}
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hX : IsHamiltonianVectorField η H X) (x : M) :
    η.contactFlat x (X x) =
      mvfderiv I H x -
        (mvfderiv I H x (reebVectorField η x) + H x) • SmoothForm.degreeOneEquiv η x := by
  obtain ⟨hH, f, hf⟩ := hX
  have hfx : f x = -(mvfderiv I H x (reebVectorField η x)) :=
    hη.eq_neg_mvfderiv_reebVectorField hH (hXd x) (congrFun hf x)
  ext v
  rw [SmoothForm.contactFlat_apply, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    SmoothForm.degreeOneEquiv_apply_apply_vec]
  have hcartan :=
    mlieDerivForm_apply_eq_mextDeriv_add (f := -H) hH (η.mdifferentiableAt x) (hXd x) v
  rw [congrFun hf x, ContinuousAlternatingMap.smul_apply, smul_eq_mul, hfx, mvfderiv_neg,
    FunLike.coe_neg, Pi.neg_apply] at hcartan
  rw [hH x]
  linarith

/-- Full characterization of Hamiltonian vector fields via equation `(*)`: a differentiable vector
field `X` on a weakly contact manifold `(M, η)` is a Hamiltonian vector field of `H` if and only if
`♭_x(X_x) = dH_x - (R(H)(x) + H(x)) η_x` for every `x ∈ M`. -/
theorem IsWeaklyContactForm.isHamiltonianVectorField_iff_contactFlat
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x}
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M))) :
    IsHamiltonianVectorField η H X ↔
      ∀ x : M, η.contactFlat x (X x) =
        mvfderiv I H x -
          (mvfderiv I H x (reebVectorField η x) + H x) • SmoothForm.degreeOneEquiv η x := by
  refine ⟨fun hX x ↦ hη.contactFlat_eq_of_isHamiltonianVectorField hXd hX x, fun hflat ↦ ?_⟩
  have hH : ∀ x : M, η.1 x ![X x] = -H x := fun x ↦ by
    have hR := ContinuousLinearMap.ext_iff.1 (hflat x) (reebVectorField η x)
    rw [SmoothForm.contactFlat_apply, hη.mextDeriv_reebVectorField_right, zero_add,
      hη.apply_reebVectorField, mul_one, FunLike.coe_sub, Pi.sub_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      SmoothForm.degreeOneEquiv_apply_apply_vec, hη.apply_reebVectorField, mul_one] at hR
    linarith
  refine ⟨hH, fun x ↦ -(mvfderiv I H x (reebVectorField η x)), funext fun x ↦ ?_⟩
  ext v
  obtain ⟨w, rfl⟩ : ∃ w, v = ![w] := ⟨v 0, by ext i; fin_cases i; rfl⟩
  rw [mlieDerivForm_apply_eq_mextDeriv_add (f := -H) hH (η.mdifferentiableAt x) (hXd x) w,
    mvfderiv_neg, FunLike.coe_neg, Pi.neg_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hw := ContinuousLinearMap.ext_iff.1 (hflat x) w
  rw [SmoothForm.contactFlat_apply, hH x, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    SmoothForm.degreeOneEquiv_apply_apply_vec] at hw
  linarith

/-- Theorem 5.3 (uniqueness): On a weakly contact manifold `(M, η)`, a function `H : M → ℝ` has
at most one differentiable Hamiltonian vector field. -/
theorem IsWeaklyContactForm.unique_isHamiltonianVectorField
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) {H : M → ℝ}
    {X₁ X₂ : (x : M) → TangentSpace I x}
    (hX₁d : MDifferentiable I I.tangent (fun y ↦ (X₁ y : TangentBundle I M)))
    (hX₂d : MDifferentiable I I.tangent (fun y ↦ (X₂ y : TangentBundle I M)))
    (hX₁ : IsHamiltonianVectorField η H X₁) (hX₂ : IsHamiltonianVectorField η H X₂) :
    X₁ = X₂ := by
  have hinj := (isWeaklyContactForm_iff_contactFlat_injective.1 hη).2
  funext x
  apply hinj x
  rw [hη.contactFlat_eq_of_isHamiltonianVectorField hX₁d hX₁ x,
    hη.contactFlat_eq_of_isHamiltonianVectorField hX₂d hX₂ x]

/-- For a weakly contact form `η`, the contact flat map sends the Reeb vector field to `η`. -/
@[simp]
theorem IsWeaklyContactForm.contactFlat_reebVectorField
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) (x : M) :
    η.contactFlat x (reebVectorField η x) = SmoothForm.degreeOneEquiv η x := by
  ext w
  rw [SmoothForm.contactFlat_apply, hη.mextDeriv_reebVectorField_left, zero_add,
    hη.apply_reebVectorField, one_mul, SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- Remark after Theorem 5.3: Since `η_x = ♭_x(R_x)` always lies in the range of `♭_x`, the
covector `dH_x - (R(H)(x) + H(x)) η_x` lies in the range of `♭_x` if and only if `dH_x` lies in
the range of `♭_x`. -/
theorem IsWeaklyContactForm.mem_range_contactFlat_sub_iff
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) (H : M → ℝ) (x : M) :
    (mvfderiv I H x -
      (mvfderiv I H x (reebVectorField η x) + H x) • SmoothForm.degreeOneEquiv η x) ∈
        Set.range (η.contactFlat x) ↔
      mvfderiv I H x ∈ Set.range (η.contactFlat x) := by
  set c : ℝ := mvfderiv I H x (reebVectorField η x) + H x
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v + c • reebVectorField η x, ?_⟩
    rw [map_add, map_smul, hv, hη.contactFlat_reebVectorField, sub_add_cancel]
  · rintro ⟨v, hv⟩
    refine ⟨v - c • reebVectorField η x, ?_⟩
    rw [map_sub, map_smul, hv, hη.contactFlat_reebVectorField]

/-- Remark after Theorem 5.3 (existence criterion): A function `H` admits a differentiable
Hamiltonian vector field if and only if there exists a differentiable vector field `X` solving
equation `(*)`, `♭_x(X_x) = dH_x - (R(H)(x) + H(x)) η_x`. -/
theorem IsWeaklyContactForm.exists_isHamiltonianVectorField_iff
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) (H : M → ℝ) :
    (∃ X : (x : M) → TangentSpace I x,
      MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)) ∧
        IsHamiltonianVectorField η H X) ↔
      ∃ X : (x : M) → TangentSpace I x,
        MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)) ∧
          ∀ x : M, η.contactFlat x (X x) =
            mvfderiv I H x -
              (mvfderiv I H x (reebVectorField η x) + H x) • SmoothForm.degreeOneEquiv η x :=
  exists_congr fun _ ↦ and_congr_right fun hXd ↦ hη.isHamiltonianVectorField_iff_contactFlat hXd

/-- For a strongly contact form on a Banach manifold (`[CompleteSpace E]`), the contact flat map
`♭_x : T_x M →L[ℝ] T_x' M` is invertible (a continuous linear isomorphism) at every point `x`. -/
theorem IsStronglyContactForm.isInvertible_contactFlat [CompleteSpace E]
    {η : SmoothForm I M ℝ 1} (hη : IsStronglyContactForm η) (x : M) :
    (η.contactFlat x).IsInvertible := by
  have hbij := (isStronglyContactForm_iff_contactFlat_bijective.1 hη).2 x
  let e : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt E (TangentSpace I) x)
  let eDual : (TangentSpace I x →L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] ℝ) :=
    ContinuousLinearEquiv.arrowCongr e.symm (ContinuousLinearEquiv.refl ℝ ℝ)
  let L : E →L[ℝ] (E →L[ℝ] ℝ) :=
    (eDual : _ →L[ℝ] _).comp ((η.contactFlat x).comp (e.symm : _ →L[ℝ] _))
  have hL_bij : Function.Bijective L :=
    eDual.bijective.comp (hbij.comp e.symm.bijective)
  have hL_inv : L.IsInvertible :=
    ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.ofBijective L
        (LinearMap.ker_eq_bot.2 hL_bij.1) (LinearMap.range_eq_top.2 hL_bij.2))
  exact (ContinuousLinearMap.isInvertible_comp_equiv (e := e.symm)).1
    ((ContinuousLinearMap.isInvertible_equiv_comp (e := eDual)).1 hL_inv)

/-- For a strongly contact form on a Banach manifold, the Reeb vector field is smooth (`C^∞`). -/
theorem IsStronglyContactForm.contMDiff_reebVectorField [CompleteSpace E]
    {η : SmoothForm I M ℝ 1} (hη : IsStronglyContactForm η) :
    ContMDiff I I.tangent ∞ (T% (reebVectorField η)) := by
  have hinv : ∀ x : M, (η.contactFlat x).IsInvertible := hη.isInvertible_contactFlat
  have hsmooth :=
    ((SmoothForm.contMDiff_contactFlat η).clm_bundle_inverse hinv).clm_bundle_apply
      (SmoothForm.degreeOneEquiv η).contMDiff
  have heq : (fun x : M ↦ (⟨x, (η.contactFlat x).inverse (SmoothForm.degreeOneEquiv η x)⟩ :
      TangentBundle I M)) = T% (reebVectorField η) := by
    funext x
    congr 1
    exact (hinv x).inverse_apply_eq.2 (hη.toIsWeaklyContactForm.contactFlat_reebVectorField x).symm
  exact heq ▸ hsmooth

/-- Remark after Theorem 5.3 (strongly contact existence and uniqueness): On a Banach manifold
equipped with a strongly contact form `η`, every smooth function `H : M → ℝ` admits a unique
differentiable (in fact smooth) Hamiltonian vector field `X_H`, which is also a contact vector
field. -/
theorem IsStronglyContactForm.existsUnique_isHamiltonianVectorField [CompleteSpace E]
    {η : SmoothForm I M ℝ 1} (hη : IsStronglyContactForm η)
    {H : M → ℝ} (hH : ContMDiff I 𝓘(ℝ) ∞ H) :
    ∃! X : (x : M) → TangentSpace I x,
      MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)) ∧
        IsHamiltonianVectorField η H X := by
  have hinv : ∀ x : M, (η.contactFlat x).IsInvertible := hη.isInvertible_contactFlat
  let RH : M → ℝ := fun x ↦ mvfderiv I H x (reebVectorField η x)
  have hRH : ContMDiff I 𝓘(ℝ) ∞ RH :=
    (hH.contMDiff_mvfderiv_apply (n := ∞) (by simp)).comp hη.contMDiff_reebVectorField
  let cov : (x : M) → TangentSpace I x →L[ℝ] ℝ := fun x ↦
    mvfderiv I H x - (RH x + H x) • SmoothForm.degreeOneEquiv η x
  have hcov : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ Bundle.TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (cov x)) :=
    (hH.contMDiff_totalSpaceMk_mvfderiv (n := ∞)).sub_section
      ((hRH.add hH).smul_section (SmoothForm.degreeOneEquiv η).contMDiff)
  let X : (x : M) → TangentSpace I x := fun x ↦ (η.contactFlat x).inverse (cov x)
  have hX_smooth : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) :=
    ((SmoothForm.contMDiff_contactFlat η).clm_bundle_inverse hinv).clm_bundle_apply hcov
  have hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)) :=
    hX_smooth.mdifferentiable (by simp)
  have hX_ham : IsHamiltonianVectorField η H X :=
    (hη.toIsWeaklyContactForm.isHamiltonianVectorField_iff_contactFlat hXd).2 fun x ↦
      (hinv x).self_apply_inverse (cov x)
  refine ⟨X, ⟨hXd, hX_ham⟩, ?_⟩
  rintro Y ⟨hYd, hY_ham⟩
  exact hη.toIsWeaklyContactForm.unique_isHamiltonianVectorField hYd hXd hY_ham hX_ham

end HamiltonianVectorFields

/-! ### Remark 5.4: Dissipation Law and Separable Chart Flows -/

section DissipationAndFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Remark 5.4 (exterior-derivative identity): For a weakly contact form `η` and a differentiable
Hamiltonian vector field `X` of `H`, `dH(v) = dη(X, v) + R(H) · η(v)`. -/
theorem IsWeaklyContactForm.mvfderiv_eq_mextDeriv_add
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x}
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hX : IsHamiltonianVectorField η H X) (x : M) (v : TangentSpace I x) :
    mvfderiv I H x v =
      mextDeriv η.1 x ![X x, v] + mvfderiv I H x (reebVectorField η x) * η.1 x ![v] := by
  have hflat := ContinuousLinearMap.ext_iff.1
    (hη.contactFlat_eq_of_isHamiltonianVectorField hXd hX x) v
  rw [SmoothForm.contactFlat_apply, hX.1 x, FunLike.coe_sub, Pi.sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    SmoothForm.degreeOneEquiv_apply_apply_vec] at hflat
  linarith

/-- Remark 5.4 (pointwise dissipation law): Along a differentiable Hamiltonian vector field `X` of
`H`, `dH(X) = -R(H) · H`. -/
theorem IsWeaklyContactForm.mvfderiv_apply_self_of_isHamiltonianVectorField
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x}
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hX : IsHamiltonianVectorField η H X) (x : M) :
    mvfderiv I H x (X x) = -(mvfderiv I H x (reebVectorField η x)) * H x := by
  have h := hη.mvfderiv_eq_mextDeriv_add hXd hX x (X x)
  rw [(mextDeriv η.1 x).map_eq_zero_of_eq ![X x, X x] (i := 0) (j := 1) rfl (by decide),
    hX.1 x, zero_add] at h
  linarith

/-- Remark 5.4 (dissipation law along an integral curve): Along an integral curve `γ : ℝ → M` of a
differentiable Hamiltonian vector field `X` of `H`,
`(d/dt)(H ∘ γ)(t) = -R(H)(γ t) · H(γ t)`. -/
theorem IsWeaklyContactForm.hasDerivAt_comp_integralCurve
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x}
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hX : IsHamiltonianVectorField η H X) {γ : ℝ → M} {t : ℝ}
    (hH : MDifferentiableAt I 𝓘(ℝ) H (γ t))
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) :
    HasDerivAt (H ∘ γ) (-(mvfderiv I H (γ t) (reebVectorField η (γ t))) * H (γ t)) t := by
  rw [← hη.mvfderiv_apply_self_of_isHamiltonianVectorField hXd hX (γ t)]
  exact TauCeti.Manifold.hasDerivAt_comp_curve hH hγ

/-- Equivalent form of the dissipation law along an integral curve specified by
`MDifferentiableAt` and `mfderiv 𝓘(ℝ) I γ t 1 = X (γ t)`. -/
theorem IsWeaklyContactForm.hasDerivAt_comp_integralCurve_of_mfderiv
    {η : SmoothForm I M ℝ 1} (hη : IsWeaklyContactForm η) {H : M → ℝ}
    {X : (x : M) → TangentSpace I x}
    (hXd : MDifferentiable I I.tangent (fun y ↦ (X y : TangentBundle I M)))
    (hX : IsHamiltonianVectorField η H X) {γ : ℝ → M} {t : ℝ}
    (hH : MDifferentiableAt I 𝓘(ℝ) H (γ t))
    (hγd : MDifferentiableAt 𝓘(ℝ) I γ t) (hγv : mfderiv 𝓘(ℝ) I γ t (1 : ℝ) = X (γ t)) :
    HasDerivAt (H ∘ γ) (-(mvfderiv I H (γ t) (reebVectorField η (γ t))) * H (γ t)) t := by
  have hγ : HasMFDerivAt 𝓘(ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))) := by
    have hv := TauCeti.Manifold.hasMFDerivAt_curveVelocity hγd
    rwa [TauCeti.Manifold.curveVelocity_apply, hγv] at hv
  exact hη.hasDerivAt_comp_integralCurve hXd hX hH hγ

section SeparableChart

variable {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  [TopologicalSpace HQ] {J : ModelWithCorners ℝ EQ HQ}
  [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold J ∞ Q]

/-- In a product chart `ℝ × Q` where the Reeb vector field is `∂/∂z = (1, 0)`, the Reeb
derivative of a separable Hamiltonian `H(z, q) = H₀(q) + f(z)` is `R(H)(z, q) = f'(z)`. -/
theorem mvfderiv_separable_reeb
    {η : SmoothForm (𝓘(ℝ).prod J) (ℝ × Q) ℝ 1}
    (hR : ∀ p : ℝ × Q,
      reebVectorField η p =
        (Manifold.tangentSpaceProdEquiv p).symm ((NormedSpace.fromTangentSpace p.1).symm 1, 0))
    {H₀ : Q → ℝ} {f : ℝ → ℝ} (p : ℝ × Q)
    (hH₀ : MDifferentiableAt J 𝓘(ℝ) H₀ p.2) (hf : DifferentiableAt ℝ f p.1) :
    mvfderiv (𝓘(ℝ).prod J) (fun q : ℝ × Q ↦ H₀ q.2 + f q.1) p (reebVectorField η p) =
      deriv f p.1 := by
  have h1 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) (H₀ ∘ Prod.snd) p :=
    hH₀.comp p (mdifferentiable_snd p)
  have h2 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) (f ∘ Prod.fst) p :=
    (hf.mdifferentiableAt).comp p (mdifferentiable_fst p)
  have hadd : mvfderiv (𝓘(ℝ).prod J) (fun q : ℝ × Q ↦ H₀ q.2 + f q.1) p =
      mvfderiv (𝓘(ℝ).prod J) (H₀ ∘ Prod.snd) p + mvfderiv (𝓘(ℝ).prod J) (f ∘ Prod.fst) p :=
    mvfderiv_add h1 h2
  rw [hadd, FunLike.coe_add, Pi.add_apply, TauCeti.mvfderiv_comp_snd_apply,
    (hf.hasDerivAt).mvfderiv_comp_fst_apply, hR p, Manifold.tangentSpaceProdEquiv_symm_apply]
  simp only [map_zero, zero_add, ContinuousLinearEquiv.apply_symm_apply, one_smul]

/-- Remark 5.4 (exact separable ODE): In a product chart `ℝ × Q` where `R = ∂/∂z`, along an
integral curve `γ(t) = (z(t), q(t))` of a Hamiltonian vector field for `H(z, q) = H₀(q) + f(z)`,
the Hamiltonian satisfies the exact ODE `(d/dt) H(γ t) = -f'(z(t)) · H(γ t)`. -/
theorem IsWeaklyContactForm.hasDerivAt_separable_hamiltonian
    {η : SmoothForm (𝓘(ℝ).prod J) (ℝ × Q) ℝ 1} (hη : IsWeaklyContactForm η)
    (hR : ∀ p : ℝ × Q,
      reebVectorField η p =
        (Manifold.tangentSpaceProdEquiv p).symm ((NormedSpace.fromTangentSpace p.1).symm 1, 0))
    {H₀ : Q → ℝ} {f : ℝ → ℝ}
    {X : (p : ℝ × Q) → TangentSpace (𝓘(ℝ).prod J) p}
    (hXd : MDifferentiable (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (fun p ↦ (X p : TangentBundle (𝓘(ℝ).prod J) (ℝ × Q))))
    (hX : IsHamiltonianVectorField η (fun q : ℝ × Q ↦ H₀ q.2 + f q.1) X)
    {γ : ℝ → ℝ × Q} {t : ℝ}
    (hH₀ : MDifferentiableAt J 𝓘(ℝ) H₀ (γ t).2) (hf : DifferentiableAt ℝ f (γ t).1)
    (hγ : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod J) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) :
    HasDerivAt (fun s ↦ H₀ (γ s).2 + f (γ s).1)
      (-(deriv f (γ t).1) * (H₀ (γ t).2 + f (γ t).1)) t := by
  have hH : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) (fun q : ℝ × Q ↦ H₀ q.2 + f q.1) (γ t) :=
    (hH₀.comp (γ t) (mdifferentiable_snd (γ t))).add
      ((hf.mdifferentiableAt).comp (γ t) (mdifferentiable_fst (γ t)))
  have hode := hη.hasDerivAt_comp_integralCurve hXd hX hH hγ
  rwa [mvfderiv_separable_reeb hR (γ t) hH₀ hf] at hode

/-- Remark 5.4 (closed-form integral solution): Under the hypotheses of
`hasDerivAt_separable_hamiltonian` on all of `ℝ` with `t ↦ f'(z(t))` continuous,
`H(γ t) = H(γ 0) · exp (-∫ s in 0..t, f'(z(s)))`. -/
theorem IsWeaklyContactForm.separable_hamiltonian_flow_eq
    {η : SmoothForm (𝓘(ℝ).prod J) (ℝ × Q) ℝ 1} (hη : IsWeaklyContactForm η)
    (hR : ∀ p : ℝ × Q,
      reebVectorField η p =
        (Manifold.tangentSpaceProdEquiv p).symm ((NormedSpace.fromTangentSpace p.1).symm 1, 0))
    {H₀ : Q → ℝ} {f : ℝ → ℝ}
    {X : (p : ℝ × Q) → TangentSpace (𝓘(ℝ).prod J) p}
    (hXd : MDifferentiable (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (fun p ↦ (X p : TangentBundle (𝓘(ℝ).prod J) (ℝ × Q))))
    (hX : IsHamiltonianVectorField η (fun q : ℝ × Q ↦ H₀ q.2 + f q.1) X)
    {γ : ℝ → ℝ × Q}
    (hH₀ : MDifferentiable J 𝓘(ℝ) H₀) (hf : Differentiable ℝ f)
    (hf'_cont : Continuous fun s : ℝ ↦ deriv f (γ s).1)
    (hγ : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod J) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))))
    (t : ℝ) :
    H₀ (γ t).2 + f (γ t).1 =
      (H₀ (γ 0).2 + f (γ 0).1) * Real.exp (-(∫ s in (0 : ℝ)..t, deriv f (γ s).1)) := by
  let h : ℝ → ℝ := fun s ↦ H₀ (γ s).2 + f (γ s).1
  let F : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, deriv f (γ u).1
  let g : ℝ → ℝ := fun s ↦ h s * Real.exp (F s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hh : HasDerivAt h (-(deriv f (γ s).1) * h s) s :=
      hη.hasDerivAt_separable_hamiltonian hR hXd hX (hH₀ (γ s).2) (hf (γ s).1) (hγ s)
    have hF : HasDerivAt F (deriv f (γ s).1) s :=
      intervalIntegral.integral_hasDerivAt_right (hf'_cont.intervalIntegrable 0 s)
        (hf'_cont.stronglyMeasurableAtFilter _ _) hf'_cont.continuousAt
    have hexp : HasDerivAt (fun u ↦ Real.exp (F u)) (Real.exp (F s) * deriv f (γ s).1) s :=
      hF.exp
    have hmul := hh.mul hexp
    convert hmul using 1
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hg0 : g 0 = h 0 := by simp [g, hF0]
  rw [hg0] at hconst
  calc
    h t = g t * Real.exp (-(F t)) := by
      simp only [g, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = h 0 * Real.exp (-(F t)) := by rw [hconst]

/-- Remark 5.4 (constant-derivative exponential decay): When `f'(z) ≡ κ` for a constant `κ : ℝ`,
the separable Hamiltonian decays exponentially as `H(γ t) = H(γ 0) · exp (-κ t)`. -/
theorem IsWeaklyContactForm.separable_hamiltonian_flow_eq_exp_neg_mul
    {η : SmoothForm (𝓘(ℝ).prod J) (ℝ × Q) ℝ 1} (hη : IsWeaklyContactForm η)
    (hR : ∀ p : ℝ × Q,
      reebVectorField η p =
        (Manifold.tangentSpaceProdEquiv p).symm ((NormedSpace.fromTangentSpace p.1).symm 1, 0))
    {H₀ : Q → ℝ} {f : ℝ → ℝ} {κ : ℝ}
    {X : (p : ℝ × Q) → TangentSpace (𝓘(ℝ).prod J) p}
    (hXd : MDifferentiable (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (fun p ↦ (X p : TangentBundle (𝓘(ℝ).prod J) (ℝ × Q))))
    (hX : IsHamiltonianVectorField η (fun q : ℝ × Q ↦ H₀ q.2 + f q.1) X)
    {γ : ℝ → ℝ × Q}
    (hH₀ : MDifferentiable J 𝓘(ℝ) H₀) (hf : Differentiable ℝ f)
    (hf' : ∀ z : ℝ, deriv f z = κ)
    (hγ : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod J) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))))
    (t : ℝ) :
    H₀ (γ t).2 + f (γ t).1 =
      (H₀ (γ 0).2 + f (γ 0).1) * Real.exp (-κ * t) := by
  have hf'_cont : Continuous fun s : ℝ ↦ deriv f (γ s).1 := by
    simp only [hf']
    exact continuous_const
  have hsol := hη.separable_hamiltonian_flow_eq hR hXd hX hH₀ hf hf'_cont hγ t
  have hint : ∫ s in (0 : ℝ)..t, deriv f (γ s).1 = κ * t := by
    simp only [hf', intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [hsol, hint]
  ring_nf

end SeparableChart

end DissipationAndFlow

end Papers.arxiv_2512_15389
