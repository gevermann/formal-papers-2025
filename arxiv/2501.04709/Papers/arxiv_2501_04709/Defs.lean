/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Pietrzycki, Marcel Scherer, Jan
   Stochel, "Hyperrigidity III", arXiv:2501.04709, https://arxiv.org/abs/2501.04709. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.CStarAlgebra.GNS.Basic

/-!
# Hyperrigidity and the Unique Extension Property

Definitions and universe/separability reductions for `arXiv:2501.04709`:
- `IsHyperrigid G` (Definition 1.1): hyperrigidity of a nonempty subset `G` of a
  unital $C^*$-algebra `A` relative to `A` via norm-convergent sequences of unital completely
  positive maps on `B(H)` for every faithful representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)`.
- `HasUniqueExtensionProperty G π` (Theorem 1.2(iii)): Arveson's unique extension
  property for `π|_G`.
- Cyclic GNS compression (`hasUniqueExtensionProperty_of_forall_type_u`,
  `hasUniqueExtensionProperty_of_forall_separable_type_u`,
  `forall_hasUniqueExtensionProperty_iff_universe`): reducing the universal unique extension
  property across arbitrary Hilbert space universes (and from non-separable to separable Hilbert
  spaces when `A` is separable).

## Main declarations

- `Papers.arxiv_2501_04709.IsHyperrigid`
- `Papers.arxiv_2501_04709.isHyperrigid_def`
- `Papers.arxiv_2501_04709.isHyperrigid_iff`
- `Papers.arxiv_2501_04709.IsHyperrigid.nonempty`
- `Papers.arxiv_2501_04709.HasUniqueExtensionProperty`
- `Papers.arxiv_2501_04709.hasUniqueExtensionProperty_def`
- `Papers.arxiv_2501_04709.hasUniqueExtensionProperty_iff`
- `Papers.arxiv_2501_04709.hasUniqueExtensionProperty_of_forall_type_u`
- `Papers.arxiv_2501_04709.hasUniqueExtensionProperty_of_forall_separable_type_u`
- `Papers.arxiv_2501_04709.forall_hasUniqueExtensionProperty_iff_universe`

## Source correspondence

- `main.tex`:
  - Definition 1.1: `IsHyperrigid`, `isHyperrigid_def`, `isHyperrigid_iff`.
  - Theorem 1.2 (`\label{murzeqiv}\label{arahc}`): `HasUniqueExtensionProperty`,
    `forall_hasUniqueExtensionProperty_iff_universe`, and the Hilbert-space separability
    independence remark.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ComplexOrder CStarAlgebra ENNReal InnerProductSpace lp

namespace Papers.arxiv_2501_04709

section Definitions

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Hyperrigidity** (Definition 1.1): a nonempty subset `G` of a unital
$C^*$-algebra `A` is *hyperrigid* relative to `A` if for every faithful unital
$\star$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` on a complex Hilbert space `H` and every
sequence `Φ : ℕ → ((H →L[ℂ] H) →CP (H →L[ℂ] H))` of unital completely positive maps,
norm convergence `‖Φ n (π g) - π g‖ → 0` for all `g ∈ G` implies `‖Φ n (π a) - π a‖ → 0` for all
`a : A`. -/
def IsHyperrigid (G : Set A) : Prop :=
  G.Nonempty ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective π →
      ∀ (Φ : ℕ → ((H →L[ℂ] H) →CP (H →L[ℂ] H))), (∀ n, Φ n 1 = 1) →
      (∀ g ∈ G, Tendsto (fun n ↦ ‖Φ n (π g) - π g‖) atTop (𝓝 0)) →
      ∀ a : A, Tendsto (fun n ↦ ‖Φ n (π a) - π a‖) atTop (𝓝 0)

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `IsHyperrigid`. -/
theorem isHyperrigid_def (G : Set A) :
    IsHyperrigid G ↔
      G.Nonempty ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective π →
          ∀ (Φ : ℕ → ((H →L[ℂ] H) →CP (H →L[ℂ] H))), (∀ n, Φ n 1 = 1) →
          (∀ g ∈ G, Tendsto (fun n ↦ ‖Φ n (π g) - π g‖) atTop (𝓝 0)) →
          ∀ a : A, Tendsto (fun n ↦ ‖Φ n (π a) - π a‖) atTop (𝓝 0) :=
  Iff.rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- Characterization of `IsHyperrigid`. -/
@[simp, grind =]
theorem isHyperrigid_iff (G : Set A) :
    IsHyperrigid G ↔
      G.Nonempty ∧
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), Function.Injective π →
          ∀ (Φ : ℕ → ((H →L[ℂ] H) →CP (H →L[ℂ] H))), (∀ n, Φ n 1 = 1) →
          (∀ g ∈ G, Tendsto (fun n ↦ ‖Φ n (π g) - π g‖) atTop (𝓝 0)) →
          ∀ a : A, Tendsto (fun n ↦ ‖Φ n (π a) - π a‖) atTop (𝓝 0) :=
  Iff.rfl

omit [PartialOrder A] [StarOrderedRing A] in
/-- A hyperrigid subset is nonempty. -/
theorem IsHyperrigid.nonempty {G : Set A} (hG : IsHyperrigid G) : G.Nonempty := hG.1

/-- **Unique extension property** (Theorem 1.2(iii)): a unital
$\star$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` has the unique extension property with respect
to `G ⊆ A` if every unital completely positive map `Φ : A →CP (H →L[ℂ] H)` agreeing with `π` on
`G` agrees with `π` on all of `A`. -/
def HasUniqueExtensionProperty {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (G : Set A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) : Prop :=
  ∀ (Φ : A →CP (H →L[ℂ] H)), Φ 1 = 1 → (∀ g ∈ G, Φ g = π g) → ∀ a : A, Φ a = π a

/-- Definitional unfolding of `HasUniqueExtensionProperty`. -/
theorem hasUniqueExtensionProperty_def {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (G : Set A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasUniqueExtensionProperty G π ↔
      ∀ (Φ : A →CP (H →L[ℂ] H)), Φ 1 = 1 → (∀ g ∈ G, Φ g = π g) → ∀ a : A, Φ a = π a :=
  Iff.rfl

/-- Characterization of `HasUniqueExtensionProperty`. -/
@[simp, grind =]
theorem hasUniqueExtensionProperty_iff {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (G : Set A) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasUniqueExtensionProperty G π ↔
      ∀ (Φ : A →CP (H →L[ℂ] H)), Φ 1 = 1 → (∀ g ∈ G, Φ g = π g) → ∀ a : A, Φ a = π a :=
  Iff.rfl

end Definitions

section CyclicGNSCompression

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Given a unital $\star$-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` and a vector `ξ : H`,
the vector state `a ↦ ⟪ξ, π a ξ⟫_ℂ` as a positive linear functional on `A`. -/
private noncomputable def vectorFunctional {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) : A →ₚ[ℂ] ℂ :=
  { toFun := fun a ↦ ⟪ξ, π a ξ⟫_ℂ
    map_add' := fun a b ↦ by simp [map_add]
    map_smul' := fun c a ↦ by simp [map_smul]
    monotone' := fun a b hab ↦ by
      change ⟪ξ, π a ξ⟫_ℂ ≤ ⟪ξ, π b ξ⟫_ℂ
      rw [← sub_nonneg, ← inner_sub_right, ← sub_apply, ← map_sub]
      have hpos : 0 ≤ π (b - a) := by
        simpa only [map_zero] using OrderHomClass.mono π (sub_nonneg.mpr hab)
      exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).inner_nonneg_right ξ }

private lemma vectorFunctional_apply {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) :
    vectorFunctional π ξ a = ⟪ξ, π a ξ⟫_ℂ := rfl

/-- Canonical linear isometry from `(vectorFunctional π ξ).GNS` (`Type u`) into `H` (`Type v`)
intertwining the GNS representation with `π` and sending `gnsVector` to `ξ`. -/
private noncomputable def cyclicGNSIsometry {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    (vectorFunctional π ξ).GNS →ₗᵢ[ℂ] H :=
  LinearIsometry.fromCompletion
    { toLinearMap :=
        { toFun := fun x ↦ π ((vectorFunctional π ξ).ofPreGNS x) ξ
          map_add' := fun x y ↦ by simp [map_add]
          map_smul' := fun c x ↦ by simp [map_smul] }
      norm_map' := fun x ↦ by
        change ‖π ((vectorFunctional π ξ).ofPreGNS x) ξ‖ = ‖x‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj]
        push_cast
        rw [(vectorFunctional π ξ).preGNS_norm_sq, vectorFunctional_apply, map_mul, map_star,
          ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp]
        simp only [ContinuousLinearMap.adjoint_inner_right]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (π ((vectorFunctional π ξ).ofPreGNS x) ξ)).symm }

private lemma cyclicGNSIsometry_gnsVector {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    cyclicGNSIsometry π ξ (vectorFunctional π ξ).gnsVector = ξ := by
  rw [PositiveLinearMap.gnsVector_def]
  unfold cyclicGNSIsometry
  rw [LinearIsometry.fromCompletion_apply_coe]
  simp

private lemma cyclicGNSIsometry_gnsStarAlgHom {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) (a : A) (η : (vectorFunctional π ξ).GNS) :
    cyclicGNSIsometry π ξ ((vectorFunctional π ξ).gnsStarAlgHom a η) =
      π a (cyclicGNSIsometry π ξ η) := by
  refine UniformSpace.Completion.induction_on η
    (isClosed_eq ((cyclicGNSIsometry π ξ).continuous.comp
      ((vectorFunctional π ξ).gnsStarAlgHom a).continuous)
      ((π a).continuous.comp (cyclicGNSIsometry π ξ).continuous)) fun x ↦ ?_
  have hcoe : (vectorFunctional π ξ).gnsStarAlgHom a (x : (vectorFunctional π ξ).GNS) =
      ((vectorFunctional π ξ).leftMulMapPreGNS a x : (vectorFunctional π ξ).GNS) :=
    PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe (vectorFunctional π ξ)
  rw [hcoe]
  simp only [cyclicGNSIsometry, LinearIsometry.fromCompletion_apply_coe, LinearIsometry.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, PositiveLinearMap.leftMulMapPreGNS_apply,
    PositiveLinearMap.ofPreGNS_toPreGNS, map_mul, mul_apply_eq_comp]

/-- Compression of a completely positive map `Φ : A →CP (H →L[ℂ] H)` along `U : G →L[ℂ] H`. -/
private noncomputable def compressCPMap {G H : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : A →CP (H →L[ℂ] H)) (U : G →L[ℂ] H) : A →CP (G →L[ℂ] G) where
  toLinearMap :=
    (CStarAlgebra.compressionLinearMap (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) U).comp
      Φ.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    have heq : M.map ((CStarAlgebra.compressionLinearMap
        (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) U).comp Φ.toLinearMap) =
        (M.map Φ).map (CStarAlgebra.compressionLinearMap
          (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) U) := by
      ext i j; rfl
    rw [heq]
    exact
      (CStarAlgebra.compressionCP (NonUnitalStarAlgHom.id ℂ (H →L[ℂ] H)) U).map_cstarMatrix_nonneg'
        k (M.map Φ) (Φ.map_cstarMatrix_nonneg' k M hM)

/-- Pointwise unique extension reduction: if `HasUniqueExtensionProperty G` holds for every cyclic
GNS representation `(vectorFunctional π ζ).gnsStarAlgHom` (`ζ : H`), then it holds for `π`. -/
private theorem hasUniqueExtensionProperty_of_cyclicGNS {G : Set A}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (hcyc : ∀ ζ : H, HasUniqueExtensionProperty G (vectorFunctional π ζ).gnsStarAlgHom) :
    HasUniqueExtensionProperty G π := by
  intro Φ hΦ1 hΦG a
  ext ξ
  apply ext_inner_left ℂ
  intro η
  suffices hdiag : ∀ ζ : H, ⟪ζ, Φ a ζ⟫_ℂ = ⟪ζ, π a ζ⟫_ℂ by
    have h1 := hdiag (η + ξ)
    have h2 := hdiag (η - ξ)
    have h3 := hdiag (η + Complex.I • ξ)
    have h4 := hdiag (η - Complex.I • ξ)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, map_add, map_sub, map_smul, Complex.conj_I] at h1 h2 h3 h4
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 4 : ℂ) * h1 - (1 / 4 : ℂ) * h2 -
      (Complex.I / 4) * h3 + (Complex.I / 4) * h4 +
      ((1 / 2 : ℂ) * (⟪η, Φ a ξ⟫_ℂ - ⟪ξ, Φ a η⟫_ℂ + ⟪ξ, π a η⟫_ℂ - ⟪η, π a ξ⟫_ℂ)) * hI2
  intro ζ
  let ω := vectorFunctional π ζ
  let U : ω.GNS →L[ℂ] H := (cyclicGNSIsometry π ζ).toContinuousLinearMap
  have hU_adj_comp : U.adjoint.comp U = 1 := by
    ext v; apply ext_inner_left ℂ; intro u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact (cyclicGNSIsometry π ζ).inner_map_map u v
  have hU_intertwine (b : A) : U.adjoint.comp ((π b).comp U) = ω.gnsStarAlgHom b := by
    ext v
    have h1 : (π b).comp U v = U (ω.gnsStarAlgHom b v) :=
      (cyclicGNSIsometry_gnsStarAlgHom π ζ b v).symm
    rw [ContinuousLinearMap.comp_apply, h1]
    exact DFunLike.congr_fun hU_adj_comp (ω.gnsStarAlgHom b v)
  let Ψ : A →CP (ω.GNS →L[ℂ] ω.GNS) := compressCPMap Φ U
  have hΨ1 : Ψ 1 = 1 := by
    ext v
    change U.adjoint (Φ 1 (U v)) = v
    rw [hΦ1, one_apply_eq_self]
    exact DFunLike.congr_fun hU_adj_comp v
  have hΨG : ∀ g ∈ G, Ψ g = ω.gnsStarAlgHom g := by
    intro g hg
    change U.adjoint.comp ((Φ g).comp U) = ω.gnsStarAlgHom g
    rw [hΦG g hg, hU_intertwine g]
  have hΨa : Ψ a = ω.gnsStarAlgHom a := hcyc ζ Ψ hΨ1 hΨG a
  have hU_vec : U ω.gnsVector = ζ := cyclicGNSIsometry_gnsVector π ζ
  calc ⟪ζ, Φ a ζ⟫_ℂ
      = ⟪U ω.gnsVector, Φ a (U ω.gnsVector)⟫_ℂ := by conv_lhs => rw [← hU_vec]
    _ = ⟪ω.gnsVector, U.adjoint (Φ a (U ω.gnsVector))⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪ω.gnsVector, Ψ a ω.gnsVector⟫_ℂ := rfl
    _ = ⟪ω.gnsVector, ω.gnsStarAlgHom a ω.gnsVector⟫_ℂ := by rw [hΨa]
    _ = ⟪ω.gnsVector, U.adjoint (π a (U ω.gnsVector))⟫_ℂ := by
        rw [← hU_intertwine a]; rfl
    _ = ⟪U ω.gnsVector, π a (U ω.gnsVector)⟫_ℂ :=
        ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = ⟪ζ, π a ζ⟫_ℂ := by rw [hU_vec]

/-- Universal unique extension property on Hilbert spaces in `Type u` implies the unique extension
property on Hilbert spaces `H : Type v` in **any** universe `v` (via cyclic GNS compression). -/
theorem hasUniqueExtensionProperty_of_forall_type_u {G : Set A}
    (hu : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasUniqueExtensionProperty G π :=
  hasUniqueExtensionProperty_of_cyclicGNS π fun ζ ↦
    hu (vectorFunctional π ζ).GNS (vectorFunctional π ζ).gnsStarAlgHom

/-- When `A` is separable, universal unique extension property on **separable** Hilbert spaces
in `Type u` implies the unique extension property on **all** Hilbert spaces `H : Type v`
(separable or not). -/
theorem hasUniqueExtensionProperty_of_forall_separable_type_u
    [TopologicalSpace.SeparableSpace A] {G : Set A}
    (hu : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)),
      HasUniqueExtensionProperty G π)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) :
    HasUniqueExtensionProperty G π :=
  hasUniqueExtensionProperty_of_cyclicGNS π fun ζ ↦ by
    let ω := vectorFunctional π ζ
    have hsep : TopologicalSpace.SeparableSpace ω.GNS :=
      ω.denseRange_toGNS.separableSpace ω.toGNS.continuous
    exact hu ω.GNS ω.gnsStarAlgHom

/-- Equivalence of the global unique extension property across arbitrary Hilbert space universes. -/
theorem forall_hasUniqueExtensionProperty_iff_universe (G : Set A) :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π) ↔
    (∀ (H : Type (max u v)) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)), HasUniqueExtensionProperty G π) := by
  refine ⟨fun hu H _ _ _ π ↦ hasUniqueExtensionProperty_of_forall_type_u hu π,
    fun huv H _ _ _ π Φ hΦ1 hΦG a ↦ ?_⟩
  let Hv := lp (fun _ : ULift.{v} PUnit ↦ H) 2
  let singleU (x : H) : Hv :=
    lp.single (E := fun _ : ULift.{v} PUnit ↦ H) 2 (ULift.up PUnit.unit) x
  let U : H →L[ℂ] Hv :=
    LinearMap.mkContinuous
      { toFun := singleU
        map_add' := fun x y ↦ lp.single_add (E := fun _ : ULift.{v} PUnit ↦ H) 2
          (ULift.up PUnit.unit) x y
        map_smul' := fun c x ↦ lp.single_smul (E := fun _ : ULift.{v} PUnit ↦ H) 2
          (ULift.up PUnit.unit) c x }
      1
      (fun x ↦ by
        rw [one_mul]
        exact (lp.norm_single (E := fun _ : ULift.{v} PUnit ↦ H)
          (by norm_num : (0 : ℝ≥0∞) < 2) (ULift.up PUnit.unit) x).le)
  have hU_apply (x : H) (i : ULift.{v} PUnit) : U x i = x := by
    cases i with
    | up u => cases u; simp [U, singleU, lp.single_apply]
  have hU_adj_apply (w : Hv) : U.adjoint w = w (ULift.up PUnit.unit) := by
    apply ext_inner_left ℂ; intro x
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum,
      tsum_eq_single (ULift.up PUnit.unit)]
    · rw [hU_apply]
    · intro i hi; cases i with | up u => cases u; exact absurd rfl hi
  have hU_adj_comp : U.adjoint.comp U = 1 := by
    ext x; simp [ContinuousLinearMap.comp_apply, hU_adj_apply, hU_apply]
  let conjRep : (H →L[ℂ] H) →⋆ₐ[ℂ] (Hv →L[ℂ] Hv) :=
    { toFun := fun T ↦ U.comp (T.comp U.adjoint)
      map_one' := by
        ext w i
        simp [ContinuousLinearMap.comp_apply, hU_apply, hU_adj_apply]
      map_mul' := fun T₁ T₂ ↦ by
        ext w i
        simp [ContinuousLinearMap.comp_apply, hU_apply, hU_adj_apply]
      map_zero' := by
        ext w i
        simp
      map_add' := fun T₁ T₂ ↦ by
        ext w i
        simp [ContinuousLinearMap.comp_apply, hU_apply, hU_adj_apply]
      commutes' := fun c ↦ by
        ext w i
        cases i with
        | up u =>
          cases u
          simp only [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.comp_apply,
            smul_apply, one_apply_eq_self, hU_adj_apply, hU_apply]
          rfl
      map_star' := fun T ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc] }
  let π' : A →⋆ₐ[ℂ] (Hv →L[ℂ] Hv) := conjRep.comp π
  let Φ' : A →CP (Hv →L[ℂ] Hv) := compressCPMap Φ U.adjoint
  have hΦ'_apply (b : A) (w : Hv) : Φ' b w = U (Φ b (U.adjoint w)) := by
    change U.adjoint.adjoint (Φ b (U.adjoint w)) = U (Φ b (U.adjoint w))
    rw [ContinuousLinearMap.adjoint_adjoint]
  have hΦ'1 : Φ' 1 = 1 := by
    ext w i
    cases i with
    | up u =>
      cases u
      rw [hΦ'_apply, hΦ1, one_apply_eq_self, hU_apply, hU_adj_apply]
      rfl
  have hΦ'G : ∀ g ∈ G, Φ' g = π' g := by
    intro g hg; ext w i
    rw [hΦ'_apply, hΦG g hg]
    dsimp only [π', conjRep]
    rw [StarAlgHom.comp_apply]
    rfl
  have hΦ'a := huv Hv π' Φ' hΦ'1 hΦ'G a
  ext x
  have h0 := congrArg (fun T : Hv →L[ℂ] Hv ↦ T (U x) (ULift.up PUnit.unit)) hΦ'a
  rw [hΦ'_apply] at h0
  dsimp only [π', conjRep] at h0
  rw [StarAlgHom.comp_apply] at h0
  change U (Φ a (U.adjoint (U x))) (ULift.up PUnit.unit) =
    U (π a (U.adjoint (U x))) (ULift.up PUnit.unit) at h0
  have hadjU : U.adjoint (U x) = x := DFunLike.congr_fun hU_adj_comp x
  simpa only [hadjU, hU_apply] using h0

end CyclicGNSCompression

end Papers.arxiv_2501_04709
