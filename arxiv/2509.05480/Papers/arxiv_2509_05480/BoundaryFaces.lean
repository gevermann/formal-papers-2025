module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Proper Boundary Affine Faces and Linear Boundary Faces

This module formalizes proper boundary affine faces and linear boundary faces of subsets of real
topological vector spaces, their uniqueness, and their invariance under continuous `ℝ`-linear
equivalences, proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_05480.IsLocalBoundaryAffineSubspace`,
  `Papers.arxiv_2509_05480.IsProperBoundaryAffineFace`,
  `Papers.arxiv_2509_05480.IsLinearBoundaryFace`: local boundary affine subspaces, maximal
  (proper) boundary affine faces at a boundary point, and linear boundary faces.
- `Papers.arxiv_2509_05480.IsProperBoundaryAffineFace.unique`,
  `Papers.arxiv_2509_05480.IsProperBoundaryAffineFace.eq_iff`: uniqueness and equality
  characterization of the proper boundary affine face at a point.
- `Papers.arxiv_2509_05480.isLocalBoundaryAffineSubspace_image_iff`,
  `Papers.arxiv_2509_05480.isLocalBoundaryAffineSubspace_map_iff`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_image_iff`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_map_iff`,
  `Papers.arxiv_2509_05480.isLinearBoundaryFace_image_iff`,
  `Papers.arxiv_2509_05480.isLinearBoundaryFace_map_iff`: invariance of boundary affine faces
  and linear boundary faces under continuous `ℝ`-linear equivalences.

## Source correspondence

- `\label{6}` (boundary face definitions and `ℝ`-linear invariance):
  `Papers.arxiv_2509_05480.IsLocalBoundaryAffineSubspace`,
  `Papers.arxiv_2509_05480.IsProperBoundaryAffineFace`,
  `Papers.arxiv_2509_05480.IsLinearBoundaryFace`,
  `Papers.arxiv_2509_05480.isLocalBoundaryAffineSubspace_image_iff`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_image_iff`,
  `Papers.arxiv_2509_05480.isLinearBoundaryFace_image_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05480

/-! ### Boundary affine faces and linear faces -/

section BoundaryFaces

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A proper real affine subspace `V` of `E` is a local boundary affine subspace of `D` at `p` if
`p ∈ V` and some relatively open neighborhood of `p` in `V` is contained in `frontier D`. -/
def IsLocalBoundaryAffineSubspace (D : Set E) (p : E) (V : AffineSubspace ℝ E) : Prop :=
  (V : Set E) ≠ Set.univ ∧
    ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ p ∈ V ∧ U ∩ (V : Set E) ⊆ frontier D

/-- Definitional expansion of `IsLocalBoundaryAffineSubspace`. -/
@[grind =]
theorem isLocalBoundaryAffineSubspace_def (D : Set E) (p : E) (V : AffineSubspace ℝ E) :
    IsLocalBoundaryAffineSubspace D p V ↔
      (V : Set E) ≠ Set.univ ∧
        ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ p ∈ V ∧ U ∩ (V : Set E) ⊆ frontier D :=
  Iff.rfl

/-- Subspace-topology equivalence for relative open neighborhoods in an affine subspace `V`. -/
theorem exists_isOpen_subspace_subset_preimage_iff {S : Set E} {p : E}
    {V : AffineSubspace ℝ E} (hp : p ∈ V) :
    (∃ O : Set V, IsOpen O ∧ (⟨p, hp⟩ : V) ∈ O ∧ O ⊆ ((↑) : V → E) ⁻¹' S) ↔
      ∃ U : Set E, IsOpen U ∧ p ∈ U ∧ U ∩ (V : Set E) ⊆ S := by
  refine ⟨fun ⟨O, hO_open, hpO, hOS⟩ ↦ ?_, fun ⟨U, hU_open, hpU, hUS⟩ ↦
    ⟨((↑) : V → E) ⁻¹' U, hU_open.preimage continuous_subtype_val, hpU,
      fun ⟨x, hxV⟩ hxU ↦ hUS ⟨hxU, hxV⟩⟩⟩
  obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hO_open
  exact ⟨U, hU_open, hpO, fun x ⟨hxU, hxV⟩ ↦
    hOS (show (⟨x, hxV⟩ : V) ∈ ((↑) : V → E) ⁻¹' U from hxU)⟩

/-- Subspace-topology characterization of `IsLocalBoundaryAffineSubspace`. -/
theorem isLocalBoundaryAffineSubspace_iff_subspace (D : Set E) (p : E) (V : AffineSubspace ℝ E) :
    IsLocalBoundaryAffineSubspace D p V ↔
      (V : Set E) ≠ Set.univ ∧
        ∃ hp : p ∈ V, ∃ O : Set V,
          IsOpen O ∧ (⟨p, hp⟩ : V) ∈ O ∧ O ⊆ ((↑) : V → E) ⁻¹' frontier D := by
  rw [isLocalBoundaryAffineSubspace_def]
  refine and_congr_right' ⟨fun ⟨U, hU, hpU, hpV, hUV⟩ ↦
    ⟨hpV, (exists_isOpen_subspace_subset_preimage_iff hpV).mpr ⟨U, hU, hpU, hUV⟩⟩,
    fun ⟨hpV, hO⟩ ↦ ?_⟩
  obtain ⟨U, hU, hpU, hUV⟩ := (exists_isOpen_subspace_subset_preimage_iff hpV).mp hO
  exact ⟨U, hU, hpU, hpV, hUV⟩

/-- Any local boundary affine subspace of `D` at `p` contains `p`. -/
theorem IsLocalBoundaryAffineSubspace.mem {D : Set E} {p : E} {V : AffineSubspace ℝ E}
    (h : IsLocalBoundaryAffineSubspace D p V) : p ∈ V := by
  obtain ⟨_, _, _, _, hpV, _⟩ := h; exact hpV

/-- The basepoint `p` of a local boundary affine subspace of `D` at `p` lies in `frontier D`. -/
theorem IsLocalBoundaryAffineSubspace.mem_frontier {D : Set E} {p : E} {V : AffineSubspace ℝ E}
    (h : IsLocalBoundaryAffineSubspace D p V) : p ∈ frontier D := by
  obtain ⟨_, _, _, hpU, hpV, hUV⟩ := h; exact hUV ⟨hpU, hpV⟩

/-- A proper real affine subspace `F` of `E` is the proper boundary affine face of `D` at `p`
if it is a local boundary affine subspace of `D` at `p` and contains every local boundary affine
subspace of `D` at `p`. -/
def IsProperBoundaryAffineFace (D : Set E) (p : E) (F : AffineSubspace ℝ E) : Prop :=
  IsLocalBoundaryAffineSubspace D p F ∧
    ∀ V : AffineSubspace ℝ E, IsLocalBoundaryAffineSubspace D p V → V ≤ F

/-- Definitional expansion of `IsProperBoundaryAffineFace`. -/
@[grind =]
theorem isProperBoundaryAffineFace_def (D : Set E) (p : E) (F : AffineSubspace ℝ E) :
    IsProperBoundaryAffineFace D p F ↔
      IsLocalBoundaryAffineSubspace D p F ∧
        ∀ V : AffineSubspace ℝ E, IsLocalBoundaryAffineSubspace D p V → V ≤ F :=
  Iff.rfl

/-- Uniqueness of the proper boundary affine face of `D` at `p`. -/
theorem IsProperBoundaryAffineFace.unique {D : Set E} {p : E} {F₁ F₂ : AffineSubspace ℝ E}
    (h₁ : IsProperBoundaryAffineFace D p F₁) (h₂ : IsProperBoundaryAffineFace D p F₂) :
    F₁ = F₂ :=
  le_antisymm (h₂.2 F₁ h₁.1) (h₁.2 F₂ h₂.1)

/-- Characterization of equality with a known proper boundary affine face. -/
theorem IsProperBoundaryAffineFace.eq_iff {D : Set E} {p : E} {F V : AffineSubspace ℝ E}
    (hF : IsProperBoundaryAffineFace D p F) :
    IsProperBoundaryAffineFace D p V ↔ V = F :=
  ⟨fun hV ↦ hV.unique hF, fun h ↦ h ▸ hF⟩

/-- A real linear subspace `L` of `E` is a linear boundary face of `D` if `L = F.direction` for
the proper boundary affine face `F` of `D` at some boundary point `p ∈ frontier D`. -/
def IsLinearBoundaryFace (D : Set E) (L : Submodule ℝ E) : Prop :=
  ∃ p ∈ frontier D, ∃ F : AffineSubspace ℝ E, IsProperBoundaryAffineFace D p F ∧ F.direction = L

/-- Definitional expansion of `IsLinearBoundaryFace`. -/
@[grind =]
theorem isLinearBoundaryFace_def (D : Set E) (L : Submodule ℝ E) :
    IsLinearBoundaryFace D L ↔
      ∃ p ∈ frontier D, ∃ F : AffineSubspace ℝ E,
        IsProperBoundaryAffineFace D p F ∧ F.direction = L :=
  Iff.rfl

end BoundaryFaces

section BoundaryFaceInvariance

variable {E₁ E₂ : Type*}
  [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]

/-- Transport of `IsLocalBoundaryAffineSubspace` along a continuous `ℝ`-linear equivalence. -/
theorem IsLocalBoundaryAffineSubspace.map {D₁ : Set E₁} {D₂ : Set E₂}
    (e : E₁ ≃L[ℝ] E₂) (hD : e '' D₁ = D₂) {p : E₁} {V : AffineSubspace ℝ E₁}
    (hV : IsLocalBoundaryAffineSubspace D₁ p V) :
    IsLocalBoundaryAffineSubspace D₂ (e p)
      (V.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂)) := by
  obtain ⟨hne, U, hU_open, hpU, hpV, hUV⟩ := hV
  have he_frontier : e '' frontier D₁ = frontier D₂ := by
    rw [← hD]
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using e.toHomeomorph.image_frontier D₁
  refine ⟨fun huniv ↦ hne ?_, e.toHomeomorph '' U, e.toHomeomorph.isOpenMap U hU_open,
    Set.mem_image_of_mem _ hpU, AffineSubspace.mem_map_of_mem _ hpV, ?_⟩
  · rw [AffineSubspace.coe_map] at huniv
    have hpre : e ⁻¹' ((e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂) '' (V : Set E₁)) =
        e ⁻¹' Set.univ := congrArg (e ⁻¹' ·) huniv
    have hfun : ((e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂) : E₁ → E₂) = e := rfl
    rwa [hfun, Set.preimage_image_eq _ e.injective, Set.preimage_univ] at hpre
  · rintro y ⟨⟨x₁, hx₁U, rfl⟩, ⟨x₂, hx₂V, hx₂eq⟩⟩
    obtain rfl : x₂ = x₁ := e.injective hx₂eq
    rw [← he_frontier]; exact Set.mem_image_of_mem e (hUV ⟨hx₁U, hx₂V⟩)

/-- Image invariance of `IsLocalBoundaryAffineSubspace` under a continuous `ℝ`-linear
equivalence. -/
@[simp, grind =]
theorem isLocalBoundaryAffineSubspace_image_iff
    (e : E₁ ≃L[ℝ] E₂) (D : Set E₁) (p : E₁) (V : AffineSubspace ℝ E₁) :
    IsLocalBoundaryAffineSubspace (e '' D) (e p)
        (V.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂)) ↔
      IsLocalBoundaryAffineSubspace D p V := by
  have hD_symm : e.symm '' (e '' D) = D := by rw [← Set.image_comp]; ext x; simp
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e rfl⟩
  have h' := h.map e.symm hD_symm
  have hmap : (V.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂)).map
      (e.symm.toLinearEquiv.toAffineEquiv : E₂ →ᵃ[ℝ] E₁) = V := by ext x; simp
  have hesymm : e.symm (e p) = p := e.symm_apply_apply p
  rwa [hesymm, hmap] at h'

/-- Invariance of `IsLocalBoundaryAffineSubspace` under `e : E₁ ≃L[ℝ] E₂` with `e '' D₁ = D₂`. -/
theorem isLocalBoundaryAffineSubspace_map_iff {D₁ : Set E₁} {D₂ : Set E₂}
    (e : E₁ ≃L[ℝ] E₂) (hD : e '' D₁ = D₂) (p : E₁) (V : AffineSubspace ℝ E₁) :
    IsLocalBoundaryAffineSubspace D₂ (e p)
        (V.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂)) ↔
      IsLocalBoundaryAffineSubspace D₁ p V :=
  hD ▸ isLocalBoundaryAffineSubspace_image_iff e D₁ p V

/-- Image invariance of `IsProperBoundaryAffineFace` under a continuous `ℝ`-linear equivalence. -/
@[simp, grind =]
theorem isProperBoundaryAffineFace_image_iff
    (e : E₁ ≃L[ℝ] E₂) (D : Set E₁) (p : E₁) (F : AffineSubspace ℝ E₁) :
    IsProperBoundaryAffineFace (e '' D) (e p)
        (F.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂)) ↔
      IsProperBoundaryAffineFace D p F := by
  have hD_symm : e.symm '' (e '' D) = D := by rw [← Set.image_comp]; ext x; simp
  refine ⟨fun ⟨hloc, hmax⟩ ↦ ⟨(isLocalBoundaryAffineSubspace_image_iff e D p F).mp hloc,
    fun V hV x hx ↦ ?_⟩, fun ⟨hloc, hmax⟩ ↦
      ⟨(isLocalBoundaryAffineSubspace_image_iff e D p F).mpr hloc, fun W hW ↦ ?_⟩⟩
  · simpa using hmax (V.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂))
      ((isLocalBoundaryAffineSubspace_image_iff e D p V).mpr hV)
      (AffineSubspace.mem_map_of_mem _ hx)
  · let V : AffineSubspace ℝ E₁ := W.map (e.symm.toLinearEquiv.toAffineEquiv : E₂ →ᵃ[ℝ] E₁)
    have hW_eq : V.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂) = W := by ext y; simp [V]
    have hV : IsLocalBoundaryAffineSubspace D p V := by
      have h' := hW.map e.symm hD_symm; rwa [e.symm_apply_apply] at h'
    rw [← hW_eq]; exact AffineSubspace.map_mono _ (hmax V hV)

/-- Invariance of `IsProperBoundaryAffineFace` under `e : E₁ ≃L[ℝ] E₂` with `e '' D₁ = D₂`. -/
theorem isProperBoundaryAffineFace_map_iff {D₁ : Set E₁} {D₂ : Set E₂}
    (e : E₁ ≃L[ℝ] E₂) (hD : e '' D₁ = D₂) (p : E₁) (F : AffineSubspace ℝ E₁) :
    IsProperBoundaryAffineFace D₂ (e p)
        (F.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂)) ↔
      IsProperBoundaryAffineFace D₁ p F :=
  hD ▸ isProperBoundaryAffineFace_image_iff e D₁ p F

/-- Image invariance of `IsLinearBoundaryFace` under a continuous `ℝ`-linear equivalence. -/
@[grind =]
theorem isLinearBoundaryFace_image_iff
    (e : E₁ ≃L[ℝ] E₂) (D : Set E₁) (L : Submodule ℝ E₁) :
    IsLinearBoundaryFace (e '' D) (L.map (e : E₁ →ₗ[ℝ] E₂)) ↔ IsLinearBoundaryFace D L := by
  have he_frontier : ∀ x : E₁, e x ∈ frontier (e '' D) ↔ x ∈ frontier D := fun x ↦ by
    have hf : frontier (e '' D) = e '' frontier D := by
      simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using
        (e.toHomeomorph.image_frontier D).symm
    rw [hf, e.injective.mem_set_image]
  constructor
  · rintro ⟨q, hq, G, hG, hdir⟩
    let p : E₁ := e.symm q
    have hpq : e p = q := e.apply_symm_apply q
    let F : AffineSubspace ℝ E₁ := G.map (e.symm.toLinearEquiv.toAffineEquiv : E₂ →ᵃ[ℝ] E₁)
    have hFG : F.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂) = G := by ext y; simp [F]
    refine ⟨p, (he_frontier p).mp (hpq ▸ hq), F,
      (isProperBoundaryAffineFace_image_iff e D p F).mp (by rwa [hpq, hFG]), ?_⟩
    have hdir' : (F.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂)).direction =
        L.map (e : E₁ →ₗ[ℝ] E₂) := by rw [hFG, hdir]
    rw [AffineSubspace.map_direction] at hdir'
    have hlin_eq : (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂).linear =
        (e : E₁ →ₗ[ℝ] E₂) := by ext x; rfl
    rw [hlin_eq] at hdir'
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases (hdir' ▸ Submodule.mem_map_of_mem hx) with ⟨x', hx'L, hx'eq⟩
      exact e.injective hx'eq ▸ hx'L
    · rcases (hdir'.symm ▸ Submodule.mem_map_of_mem hx) with ⟨x', hx'F, hx'eq⟩
      exact e.injective hx'eq ▸ hx'F
  · rintro ⟨p, hp, F, hF, rfl⟩
    refine ⟨e p, (he_frontier p).mpr hp,
      F.map (e.toLinearEquiv.toAffineEquiv : E₁ →ᵃ[ℝ] E₂),
      (isProperBoundaryAffineFace_image_iff e D p F).mpr hF, ?_⟩
    rw [AffineSubspace.map_direction]
    rfl

/-- Invariance of `IsLinearBoundaryFace` under `e : E₁ ≃L[ℝ] E₂` with `e '' D₁ = D₂`. -/
theorem isLinearBoundaryFace_map_iff {D₁ : Set E₁} {D₂ : Set E₂}
    (e : E₁ ≃L[ℝ] E₂) (hD : e '' D₁ = D₂) (L : Submodule ℝ E₁) :
    IsLinearBoundaryFace D₂ (L.map (e : E₁ →ₗ[ℝ] E₂)) ↔ IsLinearBoundaryFace D₁ L :=
  hD ▸ isLinearBoundaryFace_image_iff e D₁ L

end BoundaryFaceInvariance

end Papers.arxiv_2509_05480
