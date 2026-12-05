module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis, Hartonas, "Distribution-Free
   Modal Logics: Sahlqvist -- Van Benthem Correspondence", arXiv:2503.12523 (v1),
   https://arxiv.org/abs/2503.12523v1, DOI: https://doi.org/10.3390/logics3030010. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Concept
public import Papers.arxiv_2503_12523.ModalLattice

/-!
# Galois Polarities, Stable Sets, Smooth Sorted Operators, and Residuals

This module formalizes Section 2.2.2 and the general polarity/residual theory of Section 2.3
from *Distribution-Free Modal Logics:
Sahlqvist -- Van Benthem Correspondence* (`arXiv:2503.12523v1`), building directly on Mathlib's
`Mathlib.Order.Concept`.

## Main declarations

- `Papers.arxiv_2503_12523.galoisRel`, `lambdaI`, `rhoI`, `lambdaDualI`, `rhoDualI`,
  `polarOne`, `polarDual`, `closureOne`, `closureDual`, `IsGaloisOne`, `IsGaloisDual`,
  `GaloisOne`, `GaloisDual`, `galoisDualIso`: polarity operators, Galois stable/co-stable sets,
  complete lattices, and dual isomorphism.
- `Papers.arxiv_2503_12523.preceqOne`, `preceqDual`, `gammaOne`, `gammaDual`,
  `IsSeparatedPolarity`: preorder on sorts, principal Galois elements, and separation `(F1)`
  together with Lemma `\label{basic facts}`.
- `Papers.arxiv_2503_12523.relAt`, `galoisAt`, `closureAt`, `IsGaloisAt`, `sortedImageOp`,
  `galoisDualRel`, `IsSmoothRel`, `sortedClosureOp`, `sortedClosureOp_closureAt`,
  `sortedClosureOp_update_empty`, `sortedClosureOp_sSup`, `sortedPowersetResidual`,
  `isGaloisAt_sortedPowersetResidual`, `sortedPowersetResidual_eq_galois_formulas`: sorted image
  operators, smoothness, closure-projection square, normality, complete
  join distribution, and preservation of residuals.

## Source correspondence

- `main.tex`: Definition `\label{Galois set lattice}`, Lemma
  `\label{basic facts}`, Definition `\label{Galois dual relation}`, Definition
  `\label{smooth defn}`, the `\xymatrix` closure-projection diagram and normality of
  $\overline{F}_j$, Theorem `\label{dist from section stability}`, and Theorem
  `\label{preservation of residuals}`.

## Formalization Notes

Section 2.2.2 (`main.tex` line 309) asserts `λ(ρ V) = V''`, whereas `λ_I ∘ ρ_I` is an interior
operator (`λ_I(ρ_I V) ⊆ V`, `lambdaI_rhoI_subset`); the true dual closure `V''` equals
`rhoDualI I (lambdaDualI I V)` (`rhoDualI_lambdaDualI_eq_closureDual`).
-/

@[expose] public section

namespace Papers.arxiv_2503_12523

section PolarityAndGaloisSets

universe u v

variable {Z₁ : Type u} {Z₂ : Type v} (I : Z₁ → Z₂ → Prop)

/-- The Galois (orthogonality / incompatibility) relation `⫫` defined as the complement of `I`. -/
def galoisRel (x : Z₁) (y : Z₂) : Prop := ¬ I x y

/-- Definitional expansion of `galoisRel`. -/
lemma galoisRel_def (x : Z₁) (y : Z₂) : galoisRel I x y = ¬ I x y := rfl

/-- Membership equivalence for `galoisRel`. -/
@[simp, grind =] lemma galoisRel_iff {x : Z₁} {y : Z₂} : galoisRel I x y ↔ ¬ I x y := Iff.rfl

/-- Forward residuated image operator `λ_I(U) = {y ∈ Z_∂ | ∃ x ∈ U, x I y}` (`◇_I`). -/
def lambdaI (U : Set Z₁) : Set Z₂ := {y : Z₂ | ∃ x : Z₁, I x y ∧ x ∈ U}

/-- Backward residuated box operator `ρ_I(V) = {x ∈ Z₁ | ∀ y, x I y → y ∈ V}` (`■_I`). -/
def rhoI (V : Set Z₂) : Set Z₁ := {x : Z₁ | ∀ y : Z₂, I x y → y ∈ V}

/-- Opposite-direction existential image operator `{x ∈ Z₁ | ∃ y ∈ V, x I y}`. -/
def lambdaDualI (V : Set Z₂) : Set Z₁ := {x : Z₁ | ∃ y : Z₂, I x y ∧ y ∈ V}

/-- Opposite-direction universal box operator `{y ∈ Z_∂ | ∀ x, x I y → x ∈ U}`. -/
def rhoDualI (U : Set Z₁) : Set Z₂ := {y : Z₂ | ∀ x : Z₁, I x y → x ∈ U}

/-- Galois polar `U' = U^⫫` of `U ⊆ Z₁`, realized via `upperPolar`. -/
def polarOne (U : Set Z₁) : Set Z₂ := upperPolar (galoisRel I) U

/-- Galois polar `V' = {}^⫫ V` of `V ⊆ Z_∂`, realized via `lowerPolar`. -/
def polarDual (V : Set Z₂) : Set Z₁ := lowerPolar (galoisRel I) V

/-- Galois closure `U'' = (U')'` of `U ⊆ Z₁`, realized via `extentClosure`. -/
def closureOne (U : Set Z₁) : Set Z₁ := extentClosure (galoisRel I) U

/-- Galois closure `V'' = (V')'` of `V ⊆ Z_∂`, realized via `intentClosure`. -/
def closureDual (V : Set Z₂) : Set Z₂ := intentClosure (galoisRel I) V

/-- Predicate asserting `U ⊆ Z₁` is Galois stable (`U ∈ G(Z₁)`). -/
def IsGaloisOne (U : Set Z₁) : Prop := Order.IsExtent (galoisRel I) U

/-- Predicate asserting `V ⊆ Z_∂` is Galois co-stable (`V ∈ G(Z_∂)`). -/
def IsGaloisDual (V : Set Z₂) : Prop := Order.IsIntent (galoisRel I) V

/-- Complete lattice `G(Z₁)` of Galois stable sets, realized via `Mathlib.Order.Concept`. -/
abbrev GaloisOne : Type (max u v) := Concept Z₁ Z₂ (galoisRel I)

/-- Complete lattice `G(Z_∂)` of Galois co-stable sets, realized via `Mathlib.Order.Concept`. -/
abbrev GaloisDual : Type (max u v) := Concept Z₂ Z₁ (Function.swap (galoisRel I))

/-- Dual order isomorphism `(') : G(Z₁)^∂ ≃o G(Z_∂)` via `Concept.swapEquiv`. -/
def galoisDualIso : (GaloisOne I)ᵒᵈ ≃o GaloisDual I := Concept.swapEquiv

variable {I}

@[simp, grind =] lemma mem_lambdaI_iff {U : Set Z₁} {y : Z₂} :
    y ∈ lambdaI I U ↔ ∃ x : Z₁, I x y ∧ x ∈ U := Iff.rfl

@[simp, grind =] lemma mem_rhoI_iff {V : Set Z₂} {x : Z₁} :
    x ∈ rhoI I V ↔ ∀ y : Z₂, I x y → y ∈ V := Iff.rfl

@[simp, grind =] lemma mem_lambdaDualI_iff {V : Set Z₂} {x : Z₁} :
    x ∈ lambdaDualI I V ↔ ∃ y : Z₂, I x y ∧ y ∈ V := Iff.rfl

@[simp, grind =] lemma mem_rhoDualI_iff {U : Set Z₁} {y : Z₂} :
    y ∈ rhoDualI I U ↔ ∀ x : Z₁, I x y → x ∈ U := Iff.rfl

@[simp, grind =] lemma mem_polarOne_iff {U : Set Z₁} {y : Z₂} :
    y ∈ polarOne I U ↔ ∀ ⦃x : Z₁⦄, x ∈ U → ¬ I x y := Iff.rfl

@[simp, grind =] lemma mem_polarDual_iff {V : Set Z₂} {x : Z₁} :
    x ∈ polarDual I V ↔ ∀ ⦃y : Z₂⦄, y ∈ V → ¬ I x y := Iff.rfl

lemma closureOne_def (U : Set Z₁) : closureOne I U = polarDual I (polarOne I U) := rfl

lemma closureDual_def (V : Set Z₂) : closureDual I V = polarOne I (polarDual I V) := rfl

@[simp, grind =] lemma mem_closureOne_iff {U : Set Z₁} {x : Z₁} :
    x ∈ closureOne I U ↔ ∀ y : Z₂, (∀ u ∈ U, ¬ I u y) → ¬ I x y := Iff.rfl

@[simp, grind =] lemma mem_closureDual_iff {V : Set Z₂} {y : Z₂} :
    y ∈ closureDual I V ↔ ∀ x : Z₁, (∀ v ∈ V, ¬ I x v) → ¬ I x y := Iff.rfl

/-- Characterization of `IsGaloisOne` as `closureOne I U = U`. -/
theorem isGaloisOne_iff {U : Set Z₁} : IsGaloisOne I U ↔ closureOne I U = U :=
  Order.isExtent_iff

/-- Characterization of `IsGaloisDual` as `closureDual I V = V`. -/
theorem isGaloisDual_iff {V : Set Z₂} : IsGaloisDual I V ↔ closureDual I V = V :=
  Order.isIntent_iff

@[simp] theorem isGaloisOne_polarDual (V : Set Z₂) : IsGaloisOne I (polarDual I V) :=
  Order.isExtent_lowerPolar

@[simp] theorem isGaloisDual_polarOne (U : Set Z₁) : IsGaloisDual I (polarOne I U) :=
  Order.isIntent_upperPolar

@[simp] theorem isGaloisOne_closureOne (U : Set Z₁) : IsGaloisOne I (closureOne I U) :=
  Order.isExtent_lowerPolar

@[simp] theorem isGaloisDual_closureDual (V : Set Z₂) : IsGaloisDual I (closureDual I V) :=
  Order.isIntent_upperPolar

@[simp] theorem isGaloisOne_univ : IsGaloisOne I (Set.univ : Set Z₁) :=
  Order.IsExtent.univ

@[simp] theorem isGaloisDual_univ : IsGaloisDual I (Set.univ : Set Z₂) :=
  Order.IsIntent.univ

@[simp] theorem polarOne_closureOne (U : Set Z₁) :
    polarOne I (closureOne I U) = polarOne I U :=
  upperPolar_lowerPolar_upperPolar (galoisRel I) U

@[simp] theorem polarDual_closureDual (V : Set Z₂) :
    polarDual I (closureDual I V) = polarDual I V :=
  lowerPolar_upperPolar_lowerPolar (galoisRel I) V

@[simp] theorem polarOne_empty : polarOne I ∅ = Set.univ :=
  upperPolar_empty (galoisRel I)

@[simp] theorem polarDual_empty : polarDual I ∅ = Set.univ :=
  lowerPolar_empty (galoisRel I)

@[simp] theorem polarOne_union (U₁ U₂ : Set Z₁) :
    polarOne I (U₁ ∪ U₂) = polarOne I U₁ ∩ polarOne I U₂ :=
  upperPolar_union (galoisRel I) U₁ U₂

@[simp] theorem polarDual_union (V₁ V₂ : Set Z₂) :
    polarDual I (V₁ ∪ V₂) = polarDual I V₁ ∩ polarDual I V₂ :=
  lowerPolar_union (galoisRel I) V₁ V₂

theorem polarOne_univ_eq_closureDual_empty :
    polarOne I (Set.univ : Set Z₁) = closureDual I ∅ := by
  rw [closureDual_def, polarDual_empty]

theorem polarDual_univ_eq_closureOne_empty :
    polarDual I (Set.univ : Set Z₂) = closureOne I ∅ := by
  rw [closureOne_def, polarOne_empty]

theorem closureOne_union (U₁ U₂ : Set Z₁) :
    closureOne I (U₁ ∪ U₂) = polarDual I (polarOne I U₁ ∩ polarOne I U₂) := by
  rw [closureOne_def, polarOne_union]

theorem closureDual_union (V₁ V₂ : Set Z₂) :
    closureDual I (V₁ ∪ V₂) = polarOne I (polarDual I V₁ ∩ polarDual I V₂) := by
  rw [closureDual_def, polarDual_union]

theorem closureOne_union_closureOne (U₁ U₂ : Set Z₁) :
    closureOne I (closureOne I U₁ ∪ closureOne I U₂) = closureOne I (U₁ ∪ U₂) := by
  rw [closureOne_union, polarOne_closureOne, polarOne_closureOne,
    ← polarOne_union, ← closureOne_def]

theorem polarOne_inter_of_isGaloisOne {A C : Set Z₁} (hA : IsGaloisOne I A)
    (hC : IsGaloisOne I C) :
    polarOne I (A ∩ C) = closureDual I (polarOne I A ∪ polarOne I C) := by
  have h : A ∩ C = polarDual I (polarOne I A ∪ polarOne I C) := by
    rw [polarDual_union, ← closureOne_def, ← closureOne_def,
      isGaloisOne_iff.mp hA, isGaloisOne_iff.mp hC]
  rw [h]
  rfl

theorem polarDual_inter_of_isGaloisDual {B D : Set Z₂} (hB : IsGaloisDual I B)
    (hD : IsGaloisDual I D) :
    polarDual I (B ∩ D) = closureOne I (polarDual I B ∪ polarDual I D) := by
  have h : B ∩ D = polarOne I (polarDual I B ∪ polarDual I D) := by
    rw [polarOne_union, ← closureDual_def, ← closureDual_def,
      isGaloisDual_iff.mp hB, isGaloisDual_iff.mp hD]
  rw [h]
  rfl

theorem subset_closureOne (U : Set Z₁) : U ⊆ closureOne I U :=
  subset_lowerPolar_upperPolar (galoisRel I) U

theorem subset_closureDual (V : Set Z₂) : V ⊆ closureDual I V :=
  subset_upperPolar_lowerPolar (galoisRel I) V

theorem closureOne_mono : Monotone (closureOne I) :=
  lowerPolar_upperPolar_monotone (galoisRel I)

theorem closureDual_mono : Monotone (closureDual I) :=
  upperPolar_lowerPolar_monotone (galoisRel I)

theorem polarOne_anti : Antitone (polarOne I) :=
  upperPolar_anti (galoisRel I)

theorem polarDual_anti : Antitone (polarDual I) :=
  lowerPolar_anti (galoisRel I)

theorem subset_polarOne_iff {U : Set Z₁} {V : Set Z₂} :
    V ⊆ polarOne I U ↔ U ⊆ polarDual I V :=
  subset_upperPolar_iff_subset_lowerPolar

/-- `IsGaloisOne` is closed under intersections. -/
theorem IsGaloisOne.inter {U₁ U₂ : Set Z₁} (h₁ : IsGaloisOne I U₁) (h₂ : IsGaloisOne I U₂) :
    IsGaloisOne I (U₁ ∩ U₂) :=
  Order.IsExtent.inter h₁ h₂

/-- `IsGaloisDual` is closed under intersections. -/
theorem IsGaloisDual.inter {V₁ V₂ : Set Z₂} (h₁ : IsGaloisDual I V₁) (h₂ : IsGaloisDual I V₂) :
    IsGaloisDual I (V₁ ∩ V₂) :=
  Order.IsIntent.inter h₁ h₂

/-- `IsGaloisOne` is closed under arbitrary intersections. -/
theorem isGaloisOne_iInter {ι : Sort*} (f : ι → Set Z₁) (hf : ∀ i, IsGaloisOne I (f i)) :
    IsGaloisOne I (⋂ i, f i) :=
  Order.IsExtent.iInter f hf

/-- `IsGaloisDual` is closed under arbitrary intersections. -/
theorem isGaloisDual_iInter {ι : Sort*} (f : ι → Set Z₂) (hf : ∀ i, IsGaloisDual I (f i)) :
    IsGaloisDual I (⋂ i, f i) :=
  Order.IsIntent.iInter f hf

/-- Residuated pair property `λ_I(U) ⊆ V ↔ U ⊆ ρ_I(V)`. -/
theorem lambdaI_subset_iff (U : Set Z₁) (V : Set Z₂) :
    lambdaI I U ⊆ V ↔ U ⊆ rhoI I V := by
  constructor
  · intro h x hx y hI
    exact h ⟨x, hI, hx⟩
  · rintro h y ⟨x, hI, hx⟩
    exact h hx y hI

/-- Residuated pair property for opposite-side operators `λ^∂_I(V) ⊆ U ↔ V ⊆ ρ^∂_I(U)`. -/
theorem lambdaDualI_subset_iff (V : Set Z₂) (U : Set Z₁) :
    lambdaDualI I V ⊆ U ↔ V ⊆ rhoDualI I U := by
  constructor
  · intro h y hy x hI
    exact h ⟨y, hI, hy⟩
  · rintro h x ⟨y, hI, hy⟩
    exact h hy x hI

/-- Identity `U^⫫ = {y | ∀ x, x I y → x ∈ Uᶜ}`. -/
theorem polarOne_eq_rhoDualI_compl (U : Set Z₁) :
    polarOne I U = rhoDualI I Uᶜ := by
  ext y
  simp only [mem_polarOne_iff, mem_rhoDualI_iff, Set.mem_compl_iff]
  exact ⟨fun h x hI hu ↦ h hu hI, fun h x hu hI ↦ h x hI hu⟩

/-- Identity `{}^⫫ V = ρ_I(Vᶜ)`. -/
theorem polarDual_eq_rhoI_compl (V : Set Z₂) : polarDual I V = rhoI I Vᶜ := by
  ext x
  simp only [mem_polarDual_iff, mem_rhoI_iff, Set.mem_compl_iff]
  exact ⟨fun h y hI hv ↦ h hv hI, fun h y hv hI ↦ h y hI hv⟩

/-- Closure equality `ρ_I(λ_I(U)) = U''`. -/
theorem rhoI_lambdaI_eq_closureOne (U : Set Z₁) :
    rhoI I (lambdaI I U) = closureOne I U := by
  ext x
  simp only [mem_rhoI_iff, mem_lambdaI_iff, mem_closureOne_iff]
  constructor
  · intro h y hy hI
    obtain ⟨u, hIu, huU⟩ := h y hI
    exact hy u huU hIu
  · intro h y hI
    by_contra hne
    exact h y (fun u hu hIu ↦ hne ⟨u, hIu, hu⟩) hI

/-- Interior (kernel) property `λ_I(ρ_I(V)) ⊆ V` (showing `λ_I ∘ ρ_I` is not a closure
operator in general). -/
theorem lambdaI_rhoI_subset (V : Set Z₂) : lambdaI I (rhoI I V) ⊆ V :=
  (lambdaI_subset_iff (rhoI I V) V).mpr le_rfl

/-- True dual closure equality `ρ^∂_I(λ^∂_I(V)) = V''`. -/
theorem rhoDualI_lambdaDualI_eq_closureDual (V : Set Z₂) :
    rhoDualI I (lambdaDualI I V) = closureDual I V := by
  ext y
  simp only [mem_rhoDualI_iff, mem_lambdaDualI_iff, mem_closureDual_iff]
  constructor
  · intro h x hx hI
    obtain ⟨v, hIv, hvV⟩ := h x hI
    exact hx v hvV hIv
  · intro h x hI
    by_contra hne
    exact h x (fun v hv hIv ↦ hne ⟨v, hIv, hv⟩) hI

/-- Bottom of `GaloisOne I` has extent `closureOne I ∅ = polarDual I Set.univ`. -/
theorem galoisOne_bot_extent : (⊥ : GaloisOne I).extent = closureOne I ∅ := by
  change polarDual I Set.univ = polarDual I (polarOne I ∅)
  rw [polarOne_empty]

/-- Bottom of `GaloisOne I` is empty iff `I` is left-quasi-serial (`∀ x, ∃ y, I x y`). -/
theorem galoisOne_bot_extent_eq_empty_iff :
    (⊥ : GaloisOne I).extent = ∅ ↔ ∀ x : Z₁, ∃ y : Z₂, I x y := by
  rw [Set.eq_empty_iff_forall_notMem]
  change (∀ x : Z₁, x ∉ polarDual I Set.univ) ↔ ∀ x : Z₁, ∃ y : Z₂, I x y
  simp [mem_polarDual_iff]

/-- Bottom of `GaloisDual I` is empty iff `I` is right-quasi-serial (`∀ y, ∃ x, I x y`). -/
theorem galoisDual_bot_extent_eq_empty_iff :
    (⊥ : GaloisDual I).extent = ∅ ↔ ∀ y : Z₂, ∃ x : Z₁, I x y := by
  rw [Set.eq_empty_iff_forall_notMem]
  change (∀ y : Z₂, ¬ ∀ ⦃x : Z₁⦄, x ∈ (Set.univ : Set Z₁) → ¬ I x y) ↔ ∀ y : Z₂, ∃ x : Z₁, I x y
  simp

section BasicFacts

variable (I)

/-- Polarity preorder on `Z₁`: `x ⪯ z` iff `{x}' ⊆ {z}'`. -/
def preceqOne (x z : Z₁) : Prop := polarOne I {x} ⊆ polarOne I {z}

/-- Polarity preorder on `Z_∂`: `y ⪯ w` iff `{y}' ⊆ {w}'`. -/
def preceqDual (y w : Z₂) : Prop := polarDual I {y} ⊆ polarDual I {w}

/-- Principal closed (upset) element `Γ u = {w | u ⪯ w}` in `Z₁`. -/
def gammaOne (u : Z₁) : Set Z₁ := {w : Z₁ | preceqOne I u w}

/-- Principal closed (upset) element `Γ v = {w | v ⪯ w}` in `Z_∂`. -/
def gammaDual (v : Z₂) : Set Z₂ := {w : Z₂ | preceqDual I v w}

/-- Separation axiom `(F1)`: both preorders `preceqOne I` and `preceqDual I` are antisymmetric. -/
def IsSeparatedPolarity : Prop :=
  (∀ x z : Z₁, preceqOne I x z → preceqOne I z x → x = z) ∧
  (∀ y w : Z₂, preceqDual I y w → preceqDual I w y → y = w)

variable {I}

@[simp, grind =] lemma mem_gammaOne_iff {u w : Z₁} :
    w ∈ gammaOne I u ↔ preceqOne I u w := Iff.rfl

@[simp, grind =] lemma mem_gammaDual_iff {v w : Z₂} :
    w ∈ gammaDual I v ↔ preceqDual I v w := Iff.rfl

lemma preceqOne_refl (x : Z₁) : preceqOne I x x := le_rfl

lemma preceqDual_refl (y : Z₂) : preceqDual I y y := le_rfl

lemma preceqOne_trans {x z w : Z₁} (h₁ : preceqOne I x z) (h₂ : preceqOne I z w) :
    preceqOne I x w := h₁.trans h₂

lemma preceqDual_trans {y v w : Z₂} (h₁ : preceqDual I y v) (h₂ : preceqDual I v w) :
    preceqDual I y w := h₁.trans h₂

lemma preceqOne_iff_forall {x z : Z₁} :
    preceqOne I x z ↔ ∀ y : Z₂, I z y → I x y := by
  simp only [preceqOne, Set.subset_def, mem_polarOne_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h y hIz ↦ by_contra fun hIx ↦ h y hIx hIz,
    fun h y hIx hIz ↦ hIx (h y hIz)⟩

lemma preceqDual_iff_forall {y w : Z₂} :
    preceqDual I y w ↔ ∀ x : Z₁, I x w → I x y := by
  simp only [preceqDual, Set.subset_def, mem_polarDual_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h x hIw ↦ by_contra fun hIy ↦ h x hIy hIw,
    fun h x hIy hIw ↦ hIy (h x hIw)⟩

/-- Lemma `basic facts` (1): `⫫` is increasing wrt `preceqOne` and `preceqDual`. -/
theorem galoisRel_mono_of_preceq {x₁ x₂ : Z₁} {y₁ y₂ : Z₂}
    (hx : preceqOne I x₁ x₂) (hy : preceqDual I y₁ y₂) (hrel : galoisRel I x₁ y₁) :
    galoisRel I x₂ y₂ :=
  hy (fun u hu ↦ by cases hu; exact hx (fun v hv ↦ by cases hv; exact hrel) rfl) rfl

/-- Lemma `basic facts` (1, dual): `I` is decreasing in both arguments wrt `preceqOne` and
`preceqDual`. -/
theorem I_anti_of_preceq {x₁ x₂ : Z₁} {y₁ y₂ : Z₂}
    (hx : preceqOne I x₁ x₂) (hy : preceqDual I y₁ y₂) (hI : I x₂ y₂) : I x₁ y₁ :=
  by_contra fun hnot ↦ galoisRel_mono_of_preceq hx hy hnot hI

/-- Lemma `basic facts` (2a): `Γ u = {u}''` in `Z₁`. -/
theorem gammaOne_eq_closureOne_singleton (u : Z₁) :
    gammaOne I u = closureOne I {u} := by
  ext w
  simp only [mem_gammaOne_iff, preceqOne, Set.subset_def, mem_polarOne_iff, Set.mem_singleton_iff,
    forall_eq, mem_closureOne_iff]

/-- Lemma `basic facts` (2a, dual): `Γ v = {v}''` in `Z_∂`. -/
theorem gammaDual_eq_closureDual_singleton (v : Z₂) :
    gammaDual I v = closureDual I {v} := by
  ext w
  simp only [mem_gammaDual_iff, preceqDual, Set.subset_def, mem_polarDual_iff,
    Set.mem_singleton_iff, forall_eq, mem_closureDual_iff]

/-- Lemma `basic facts` (2b): `(Γ u)' = {u}'`. -/
theorem polarOne_gammaOne (u : Z₁) : polarOne I (gammaOne I u) = polarOne I {u} := by
  rw [gammaOne_eq_closureOne_singleton, polarOne_closureOne]

/-- `Γ u` is Galois stable (`∈ G(Z₁)`). -/
@[simp] theorem isGaloisOne_gammaOne (u : Z₁) : IsGaloisOne I (gammaOne I u) := by
  rw [gammaOne_eq_closureOne_singleton]
  exact isGaloisOne_closureOne {u}

/-- Lemma `basic facts` (2b, dual): `(Γ v)' = {v}'`. -/
theorem polarDual_gammaDual (v : Z₂) : polarDual I (gammaDual I v) = polarDual I {v} := by
  rw [gammaDual_eq_closureDual_singleton, polarDual_closureDual]

/-- `Γ v` is Galois co-stable (`∈ G(Z_∂)`). -/
@[simp] theorem isGaloisDual_gammaDual (v : Z₂) : IsGaloisDual I (gammaDual I v) := by
  rw [gammaDual_eq_closureDual_singleton]
  exact isGaloisDual_closureDual {v}

/-- Lemma `basic facts` (3): Galois stable sets are upsets wrt `preceqOne`. -/
theorem gammaOne_subset_of_mem {G : Set Z₁} (hG : IsGaloisOne I G) {u : Z₁} (hu : u ∈ G) :
    gammaOne I u ⊆ G := by
  rw [gammaOne_eq_closureOne_singleton, ← hG.eq]
  exact closureOne_mono (Set.singleton_subset_iff.mpr hu)

/-- Lemma `basic facts` (3, dual): Galois co-stable sets are upsets wrt `preceqDual`. -/
theorem gammaDual_subset_of_mem {G : Set Z₂} (hG : IsGaloisDual I G) {v : Z₂} (hv : v ∈ G) :
    gammaDual I v ⊆ G := by
  rw [gammaDual_eq_closureDual_singleton, ← hG.eq]
  exact closureDual_mono (Set.singleton_subset_iff.mpr hv)

/-- Lemma `basic facts` (4): `G = ⋃ u ∈ G, Γ u` for every Galois stable set `G`. -/
theorem eq_biUnion_gammaOne {G : Set Z₁} (hG : IsGaloisOne I G) :
    G = ⋃ u ∈ G, gammaOne I u :=
  Set.Subset.antisymm
    (fun u hu ↦ Set.mem_biUnion hu (preceqOne_refl u))
    (Set.iUnion₂_subset fun _ hu ↦ gammaOne_subset_of_mem hG hu)

/-- Lemma `basic facts` (4, dual): `G = ⋃ v ∈ G, Γ v` for every Galois co-stable set `G`. -/
theorem eq_biUnion_gammaDual {G : Set Z₂} (hG : IsGaloisDual I G) :
    G = ⋃ v ∈ G, gammaDual I v :=
  Set.Subset.antisymm
    (fun v hv ↦ Set.mem_biUnion hv (preceqDual_refl v))
    (Set.iUnion₂_subset fun _ hv ↦ gammaDual_subset_of_mem hG hv)

/-- Lemma `basic facts` (5a): in `G(Z₁)`, every concept equals the join `⨆ u ∈ c.extent, Γ u`. -/
theorem concept_eq_iSup_ofObject (c : GaloisOne I) :
    c = ⨆ u ∈ c.extent, Concept.ofObject (galoisRel I) u := by
  refine le_antisymm ?_ ?_
  · rw [← Concept.extent_subset_extent_iff]
    intro u hu
    have hle : Concept.ofObject (galoisRel I) u ≤
        ⨆ w ∈ c.extent, Concept.ofObject (galoisRel I) w :=
      le_biSup (fun w ↦ Concept.ofObject (galoisRel I) w) hu
    exact hle (subset_closureOne {u} (Set.mem_singleton u))
  · exact iSup₂_le fun u hu ↦ Concept.ofObjects_le_iff.mpr (Set.singleton_subset_iff.mpr hu)

/-- Lemma `basic facts` (5b): `G = ⋂ v ∈ G', {v}'` for every Galois stable set `G`. -/
theorem eq_biInter_polarDual {G : Set Z₁} (hG : IsGaloisOne I G) :
    G = ⋂ v ∈ polarOne I G, polarDual I {v} := by
  ext x
  simp only [Set.mem_iInter, mem_polarDual_iff, Set.mem_singleton_iff, forall_eq]
  conv_lhs => rw [← isGaloisOne_iff.mp hG]
  rfl

/-- Lemma `basic facts` (5b, dual): `G = ⋂ u ∈ G', {u}'` for every Galois co-stable set `G`. -/
theorem eq_biInter_polarOne {G : Set Z₂} (hG : IsGaloisDual I G) :
    G = ⋂ u ∈ polarDual I G, polarOne I {u} := by
  ext y
  simp only [Set.mem_iInter, mem_polarOne_iff, Set.mem_singleton_iff, forall_eq]
  conv_lhs => rw [← isGaloisDual_iff.mp hG]
  rfl

/-- Lemma `basic facts` (6): `W'' ⊆ G ↔ W ⊆ G` for any Galois stable set `G`. -/
theorem closureOne_subset_iff {G : Set Z₁} (hG : IsGaloisOne I G) (W : Set Z₁) :
    closureOne I W ⊆ G ↔ W ⊆ G :=
  ⟨(subset_closureOne W).trans, hG.lowerPolar_upperPolar_subset⟩

/-- Lemma `basic facts` (6, dual): `W'' ⊆ G ↔ W ⊆ G` for any Galois co-stable set `G`. -/
theorem closureDual_subset_iff {G : Set Z₂} (hG : IsGaloisDual I G) (W : Set Z₂) :
    closureDual I W ⊆ G ↔ W ⊆ G :=
  ⟨(subset_closureDual W).trans, hG.upperPolar_lowerPolar_subset⟩

end BasicFacts

end PolarityAndGaloisSets

section SortedRelationsAndResiduals

universe u

variable {Z : FrameSort → Type u} (I : Z .one → Z .dual → Prop)

/-- Sorted incidence relation viewed from sort `s`. -/
def relAt : ∀ s : FrameSort, Z s → Z s.flip → Prop
  | .one, x, y => I x y
  | .dual, y, x => I x y

/-- Polar operator `W'` viewed from sort `s`. -/
def galoisAt : ∀ s : FrameSort, Set (Z s) → Set (Z s.flip)
  | .one, U => polarOne I U
  | .dual, V => polarDual I V

/-- Closure operator `W''` viewed at sort `s`. -/
def closureAt : ∀ s : FrameSort, Set (Z s) → Set (Z s)
  | .one, U => closureOne I U
  | .dual, V => closureDual I V

/-- Galois stability / co-stability predicate at sort `s`. -/
def IsGaloisAt : ∀ s : FrameSort, Set (Z s) → Prop
  | .one, U => IsGaloisOne I U
  | .dual, V => IsGaloisDual I V

variable {I}

@[simp, grind =] lemma relAt_one {x : Z .one} {y : Z FrameSort.one.flip} :
    relAt I .one x y ↔ I x y := Iff.rfl

@[simp, grind =] lemma relAt_dual {y : Z .dual} {x : Z FrameSort.dual.flip} :
    relAt I .dual y x ↔ I x y := Iff.rfl

@[simp, grind =] lemma isGaloisAt_one {U : Set (Z .one)} :
    IsGaloisAt I .one U ↔ IsGaloisOne I U := Iff.rfl

@[simp, grind =] lemma isGaloisAt_dual {V : Set (Z .dual)} :
    IsGaloisAt I .dual V ↔ IsGaloisDual I V := Iff.rfl

lemma mem_galoisAt_iff {s : FrameSort} {W : Set (Z s)} {v : Z s.flip} :
    v ∈ galoisAt I s W ↔ ∀ u ∈ W, ¬ relAt I s u v := by
  cases s <;> rfl

lemma galoisAt_anti_closure {s : FrameSort} {W₁ W₂ : Set (Z s)}
    (h : galoisAt I s W₂ ⊆ galoisAt I s W₁) : closureAt I s W₁ ⊆ closureAt I s W₂ := by
  cases s
  · exact polarDual_anti h
  · exact polarOne_anti h

lemma isGaloisAt_iff {s : FrameSort} {W : Set (Z s)} :
    IsGaloisAt I s W ↔ closureAt I s W = W := by
  cases s <;> [exact isGaloisOne_iff; exact isGaloisDual_iff]

@[simp] lemma isGaloisAt_galoisAt {s : FrameSort} (W : Set (Z s)) :
    IsGaloisAt I s.flip (galoisAt I s W) := by
  cases s
  · exact isGaloisDual_polarOne W
  · exact isGaloisOne_polarDual W

@[simp] lemma isGaloisAt_closureAt {s : FrameSort} (W : Set (Z s)) :
    IsGaloisAt I s (closureAt I s W) := by
  cases s
  · exact isGaloisOne_closureOne W
  · exact isGaloisDual_closureDual W

lemma subset_closureAt {s : FrameSort} (W : Set (Z s)) : W ⊆ closureAt I s W := by
  cases s <;> [exact subset_closureOne W; exact subset_closureDual W]

lemma closureAt_subset_iff {s : FrameSort} {G W : Set (Z s)} (hG : IsGaloisAt I s G) :
    closureAt I s W ⊆ G ↔ W ⊆ G := by
  cases s
  · exact closureOne_subset_iff hG W
  · exact closureDual_subset_iff hG W

lemma isGaloisAt_iInter {s : FrameSort} {ι : Sort*} (f : ι → Set (Z s))
    (hf : ∀ i, IsGaloisAt I s (f i)) : IsGaloisAt I s (⋂ i, f i) := by
  cases s
  · exact isGaloisOne_iInter f hf
  · exact isGaloisDual_iInter f hf

lemma galoisAt_closureAt {s : FrameSort} (W : Set (Z s)) :
    galoisAt I s (closureAt I s W) = galoisAt I s W := by
  cases s
  · exact polarOne_closureOne W
  · exact polarDual_closureDual W

lemma closureAt_mono {s : FrameSort} : Monotone (closureAt I s) := by
  cases s <;> [exact closureOne_mono; exact closureDual_mono]

lemma galoisAt_anti {s : FrameSort} : Antitone (galoisAt I s) := by
  cases s <;> [exact polarOne_anti; exact polarDual_anti]

/-- `closureAt I s ∅ = ∅` iff every point of sort `s` is `I`-related to some opposite-sort
point. -/
theorem closureAt_empty_eq_empty_iff : ∀ {s : FrameSort},
    closureAt I s ∅ = ∅ ↔ ∀ x : Z s, ∃ y : Z s.flip, relAt I s x y
  | .one => by
    rw [closureAt, ← galoisOne_bot_extent]
    exact galoisOne_bot_extent_eq_empty_iff (I := I)
  | .dual => by
    change closureDual I ∅ = ∅ ↔ ∀ y : Z .dual, ∃ x : Z .one, I x y
    rw [closureDual_def, polarDual_empty, Set.eq_empty_iff_forall_notMem]
    simp [mem_polarOne_iff]

variable {n : ℕ} {outSort : FrameSort} {inSorts : Fin n → FrameSort}

/-- Sorted image operator `F_j(W) = {w | ∃ u, w R u ∧ ∀ k, u k ∈ W k}`. -/
def sortedImageOp (R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop)
    (W : ∀ k : Fin n, Set (Z (inSorts k))) : Set (Z outSort) :=
  {w : Z outSort | ∃ u : ∀ k : Fin n, Z (inSorts k), R w u ∧ ∀ k, u k ∈ W k}

/-- Galois dual relation `R'_j`. -/
def galoisDualRel (I : Z .one → Z .dual → Prop)
    (R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop)
    (w : Z outSort.flip) (u : ∀ k : Fin n, Z (inSorts k)) : Prop :=
  ∀ x : Z outSort, R x u → ¬ relAt I outSort x w

/-- Smoothness: every `k`-th input section of `galoisDualRel I R` is
Galois at `inSorts k`. -/
def IsSmoothRel (I : Z .one → Z .dual → Prop)
    (R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop) : Prop :=
  ∀ (k : Fin n) (w : Z outSort.flip) (u : ∀ i : Fin n, Z (inSorts i)),
    IsGaloisAt I (inSorts k) {v : Z (inSorts k) | galoisDualRel I R w (Function.update u k v)}

@[simp, grind =] lemma mem_sortedImageOp_iff
    {R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop}
    {W : ∀ k : Fin n, Set (Z (inSorts k))} {w : Z outSort} :
    w ∈ sortedImageOp R W ↔ ∃ u : ∀ k : Fin n, Z (inSorts k), R w u ∧ ∀ k, u k ∈ W k :=
  Iff.rfl

@[simp, grind =] lemma galoisDualRel_iff
    {R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop}
    {w : Z outSort.flip} {u : ∀ k : Fin n, Z (inSorts k)} :
    galoisDualRel I R w u ↔ ∀ x : Z outSort, R x u → ¬ relAt I outSort x w :=
  Iff.rfl

lemma isSmoothRel_iff (I : Z .one → Z .dual → Prop)
    (R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop) :
    IsSmoothRel I R ↔
      ∀ (k : Fin n) (w : Z outSort.flip) (u : ∀ i : Fin n, Z (inSorts i)),
        IsGaloisAt I (inSorts k)
          {v : Z (inSorts k) | galoisDualRel I R w (Function.update u k v)} :=
  Iff.rfl

/-- Closed sorted image operator `F̄_j(G) = (F_j(G))''`. -/
def sortedClosureOp (I : Z .one → Z .dual → Prop)
    (R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop)
    (W : ∀ k : Fin n, Set (Z (inSorts k))) : Set (Z outSort) :=
  closureAt I outSort (sortedImageOp R W)

/-- Commutation of sorted image closure with closure in argument `k` for smooth relations. -/
theorem galoisAt_sortedImageOp_update {R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop}
    (hR : IsSmoothRel I R) (k : Fin n) (W : ∀ i : Fin n, Set (Z (inSorts i)))
    (V : Set (Z (inSorts k))) :
    sortedClosureOp I R (Function.update W k (closureAt I (inSorts k) V)) =
      sortedClosureOp I R (Function.update W k V) := by
  classical
  have h1 : sortedClosureOp I R (Function.update W k V) ⊆
      sortedClosureOp I R (Function.update W k (closureAt I (inSorts k) V)) := by
    apply closureAt_mono
    rintro w ⟨u, hwu, hu⟩
    refine ⟨u, hwu, fun i ↦ ?_⟩
    by_cases hik : i = k
    · subst hik; simpa using subset_closureAt V (by simpa using hu i)
    · simpa [Function.update_of_ne hik] using hu i
  have h2 : galoisAt I outSort (sortedImageOp R (Function.update W k V)) ⊆
      galoisAt I outSort (sortedImageOp R (Function.update W k (closureAt I (inSorts k) V))) := by
    intro w hw
    rw [mem_galoisAt_iff] at hw ⊢
    rintro x ⟨u, hxu, hu⟩ hrel
    have hsec : V ⊆ {v : Z (inSorts k) | galoisDualRel I R w (Function.update u k v)} := by
      intro v hv x' hx' hrel'
      apply hw x' ⟨Function.update u k v, hx', fun i ↦ ?_⟩ hrel'
      by_cases hik : i = k
      · subst hik; simpa using hv
      · simpa [Function.update_of_ne hik] using hu i
    have hsecCl : closureAt I (inSorts k) V ⊆
        {v : Z (inSorts k) | galoisDualRel I R w (Function.update u k v)} :=
      (closureAt_subset_iff (hR k w u)).mpr hsec
    have hmem : u k ∈ closureAt I (inSorts k) V := by simpa using hu k
    have hdual := hsecCl hmem
    rw [Set.mem_ofPred_eq, Function.update_eq_self] at hdual
    exact hdual x hxu hrel
  exact Set.Subset.antisymm (galoisAt_anti_closure h2) h1

/-- Commutative closure-projection diagram (`\xymatrix`, `main.tex:487--490`): for every smooth
relation `R`, `F̄_j(W₁'', ..., Wₙ'') = (F_j(W₁, ..., Wₙ))'' = F̄_j(W)`. -/
theorem sortedClosureOp_closureAt {R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop}
    (hR : IsSmoothRel I R) (W : ∀ k : Fin n, Set (Z (inSorts k))) :
    sortedClosureOp I R (fun k ↦ closureAt I (inSorts k) (W k)) = sortedClosureOp I R W := by
  let prefixCl : ℕ → ∀ k : Fin n, Set (Z (inSorts k)) :=
    fun m k ↦ if k.val < m then closureAt I (inSorts k) (W k) else W k
  have hprefix : ∀ m ≤ n, sortedClosureOp I R (prefixCl m) = sortedClosureOp I R W := by
    intro m hm
    induction m with
    | zero =>
      have h0 : prefixCl 0 = W := funext fun k ↦ by
        simp only [prefixCl, Nat.not_lt_zero, ↓reduceIte]
      rw [h0]
    | succ m ih =>
      let k₀ : Fin n := ⟨m, hm⟩
      have hupd₁ : prefixCl (m + 1) =
          Function.update (prefixCl m) k₀ (closureAt I (inSorts k₀) (W k₀)) := by
        funext i
        by_cases hik : i = k₀
        · subst hik; simp [prefixCl, k₀]
        · have hne : i.val ≠ m := fun h ↦ hik (Fin.ext h)
          simp [prefixCl, Function.update_of_ne hik, Nat.lt_succ_iff_lt_or_eq, hne]
      have hupd₂ : prefixCl m = Function.update (prefixCl m) k₀ (W k₀) := by
        funext i
        by_cases hik : i = k₀
        · subst hik; simp [prefixCl, k₀]
        · simp [Function.update_of_ne hik]
      rw [hupd₁, galoisAt_sortedImageOp_update hR k₀ (prefixCl m) (W k₀), ← hupd₂,
        ih (Nat.le_of_succ_le hm)]
  have hn : prefixCl n = fun k ↦ closureAt I (inSorts k) (W k) := funext fun k ↦ by
    simp only [prefixCl, k.isLt, ↓reduceIte]
  rw [← hn]
  exact hprefix n le_rfl

/-- Normality of `F̄_j` in `G` (`main.tex:503`): evaluating `F̄_j` with `∅` at argument `k` yields
`closureAt I outSort ∅` (the bottom element `⊥` of the Galois lattice, which equals `∅` iff
`closureAt I outSort ∅ = ∅`). -/
theorem sortedClosureOp_update_empty
    (R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop)
    (k : Fin n) (W : ∀ i : Fin n, Set (Z (inSorts i))) :
    sortedClosureOp I R (Function.update W k ∅) = closureAt I outSort ∅ := by
  have himg : sortedImageOp R (Function.update W k ∅) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨u, _, hu⟩
    simpa using hu k
  rw [sortedClosureOp, himg]

/-- Theorem `dist from section stability`: for a smooth
relation `R`, `F̄_j` distributes over arbitrary Galois joins in each argument place `k`. -/
theorem sortedClosureOp_sSup {R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop}
    (hR : IsSmoothRel I R) (k : Fin n) (G : ∀ i : Fin n, Set (Z (inSorts i)))
    {ι : Sort*} (f : ι → Set (Z (inSorts k))) :
    sortedClosureOp I R (Function.update G k (closureAt I (inSorts k) (⋃ i, f i))) =
      closureAt I outSort (⋃ i, sortedClosureOp I R (Function.update G k (f i))) := by
  rw [galoisAt_sortedImageOp_update hR]
  refine Set.Subset.antisymm ?_ ?_
  · apply closureAt_mono
    rintro w ⟨u, hwu, hu⟩
    have huk : u k ∈ ⋃ i, f i := by simpa using hu k
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp huk
    refine Set.mem_iUnion.mpr ⟨i, subset_closureAt _ ⟨u, hwu, fun m ↦ ?_⟩⟩
    by_cases hmk : m = k
    · subst hmk; simpa using hi
    · simpa [Function.update_of_ne hmk] using hu m
  · rw [sortedClosureOp, closureAt_subset_iff (isGaloisAt_closureAt _)]
    refine Set.iUnion_subset fun i ↦ ?_
    rw [sortedClosureOp, closureAt_subset_iff (isGaloisAt_closureAt _)]
    rintro w ⟨u, hwu, hu⟩
    refine subset_closureAt _ ⟨u, hwu, fun m ↦ ?_⟩
    by_cases hmk : m = k
    · subst hmk; simpa using Set.mem_iUnion.mpr ⟨i, by simpa using hu m⟩
    · simpa [Function.update_of_ne hmk] using hu m

/-- Powerset right `k`-residual `G_{j,k}(W[U]_k)`. -/
def sortedPowersetResidual (R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop)
    (k : Fin n) (W : ∀ i : Fin n, Set (Z (inSorts i))) (U : Set (Z outSort)) :
    Set (Z (inSorts k)) :=
  ⋃₀ {V : Set (Z (inSorts k)) | sortedImageOp R (Function.update W k V) ⊆ U}

/-- Residuation law `F_j(W[V]_k) ⊆ U ↔ V ⊆ G_{j,k}(W[U]_k)`. -/
theorem sortedImageOp_subset_iff_subset_residual
    (R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop) (k : Fin n)
    (W : ∀ i : Fin n, Set (Z (inSorts i))) (V : Set (Z (inSorts k))) (U : Set (Z outSort)) :
    sortedImageOp R (Function.update W k V) ⊆ U ↔ V ⊆ sortedPowersetResidual R k W U := by
  constructor
  · intro h
    exact Set.subset_sUnion_of_mem h
  · intro h w ⟨u, hwu, hu⟩
    have huk : u k ∈ sortedPowersetResidual R k W U := h (by simpa using hu k)
    obtain ⟨V', hV', huv⟩ := Set.mem_sUnion.mp huk
    apply hV'
    refine ⟨u, hwu, fun m ↦ ?_⟩
    by_cases hmk : m = k
    · subst hmk; simpa using huv
    · simpa [Function.update_of_ne hmk] using hu m

/-- Pointwise characterization `u ∈ G_{j,k}(W[U]_k) ↔ F_j(W[{u}]_k) ⊆ U`. -/
theorem mem_sortedPowersetResidual_iff
    (R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop) (k : Fin n)
    (W : ∀ i : Fin n, Set (Z (inSorts i))) (U : Set (Z outSort)) (u : Z (inSorts k)) :
    u ∈ sortedPowersetResidual R k W U ↔
      sortedImageOp R (Function.update W k {u}) ⊆ U := by
  rw [← Set.singleton_subset_iff, ← sortedImageOp_subset_iff_subset_residual]

/-- Theorem `preservation of residuals` (`\label{preservation of residuals}`, first part):
restricting `G_{j,k}` to Galois sets returns a Galois set. -/
theorem isGaloisAt_sortedPowersetResidual
    {R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop} (hR : IsSmoothRel I R)
    (k : Fin n) (P : ∀ i : Fin n, Set (Z (inSorts i))) {Q : Set (Z outSort)}
    (hQ : IsGaloisAt I outSort Q) :
    IsGaloisAt I (inSorts k) (sortedPowersetResidual R k P Q) := by
  rw [isGaloisAt_iff]
  refine Set.Subset.antisymm ?_ (subset_closureAt _)
  rw [← sortedImageOp_subset_iff_subset_residual]
  rw [← closureAt_subset_iff hQ]
  change sortedClosureOp I R (Function.update P k (closureAt I (inSorts k) _)) ⊆ Q
  rw [galoisAt_sortedImageOp_update hR]
  rw [sortedClosureOp, closureAt_subset_iff hQ, sortedImageOp_subset_iff_subset_residual]

/-- Theorem `preservation of residuals`: three equivalent formulas in `\label{residuals def}`
and Galois adjunction for `F̄_j`. -/
theorem sortedPowersetResidual_eq_galois_formulas
    {R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop} (hR : IsSmoothRel I R)
    (k : Fin n) (P : ∀ i : Fin n, Set (Z (inSorts i))) {Q : Set (Z outSort)}
    (hQ : IsGaloisAt I outSort Q) :
    (sortedPowersetResidual R k P Q =
      ⋃₀ {E : Set (Z (inSorts k)) |
        IsGaloisAt I (inSorts k) E ∧ sortedImageOp R (Function.update P k E) ⊆ Q}) ∧
    (sortedPowersetResidual R k P Q =
      ⋃ u ∈ {u : Z (inSorts k) |
          sortedImageOp R (Function.update P k (closureAt I (inSorts k) {u})) ⊆ Q},
        closureAt I (inSorts k) {u}) ∧
    (sortedPowersetResidual R k P Q =
      {u : Z (inSorts k) |
        sortedImageOp R (Function.update P k (closureAt I (inSorts k) {u})) ⊆ Q}) := by
  have hgal : IsGaloisAt I (inSorts k) (sortedPowersetResidual R k P Q) :=
    isGaloisAt_sortedPowersetResidual hR k P hQ
  have h1 : sortedPowersetResidual R k P Q =
      ⋃₀ {E : Set (Z (inSorts k)) |
        IsGaloisAt I (inSorts k) E ∧ sortedImageOp R (Function.update P k E) ⊆ Q} := by
    refine Set.Subset.antisymm ?_ ?_
    · exact Set.subset_sUnion_of_mem
        ⟨hgal, (sortedImageOp_subset_iff_subset_residual R k P _ Q).mpr le_rfl⟩
    · exact Set.sUnion_subset fun E hE ↦
        (sortedImageOp_subset_iff_subset_residual R k P E Q).mp hE.2
  have hcl : ∀ W : ∀ i : Fin n, Set (Z (inSorts i)),
      sortedClosureOp I R W ⊆ Q ↔ sortedImageOp R W ⊆ Q := fun W ↦ closureAt_subset_iff hQ
  have h3 : sortedPowersetResidual R k P Q =
      {u : Z (inSorts k) |
        sortedImageOp R (Function.update P k (closureAt I (inSorts k) {u})) ⊆ Q} := by
    ext u
    rw [mem_sortedPowersetResidual_iff, Set.mem_ofPred_eq, ← hcl (Function.update P k {u}),
      ← hcl (Function.update P k (closureAt I (inSorts k) {u})),
      galoisAt_sortedImageOp_update hR]
  have h2 : sortedPowersetResidual R k P Q =
      ⋃ u ∈ {u : Z (inSorts k) |
          sortedImageOp R (Function.update P k (closureAt I (inSorts k) {u})) ⊆ Q},
        closureAt I (inSorts k) {u} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu
      have hu' : u ∈ {u | sortedImageOp R
          (Function.update P k (closureAt I (inSorts k) {u})) ⊆ Q} := h3 ▸ hu
      exact Set.mem_biUnion hu' (subset_closureAt {u} (Set.mem_singleton u))
    · refine Set.iUnion₂_subset fun u hu ↦ ?_
      rw [closureAt_subset_iff hgal]
      exact Set.singleton_subset_iff.mpr (h3.symm ▸ hu)
  exact ⟨h1, h2, h3⟩

/-- Corollary: `sortedClosureOp` and `sortedPowersetResidual`
form a Galois adjunction on Galois sets. -/
theorem sortedClosureOp_subset_iff_subset_residual
    {R : Z outSort → (∀ k : Fin n, Z (inSorts k)) → Prop} (k : Fin n)
    (P : ∀ i : Fin n, Set (Z (inSorts i))) (E : Set (Z (inSorts k))) {Q : Set (Z outSort)}
    (hQ : IsGaloisAt I outSort Q) :
    sortedClosureOp I R (Function.update P k E) ⊆ Q ↔
      E ⊆ sortedPowersetResidual R k P Q := by
  rw [sortedClosureOp, closureAt_subset_iff hQ, sortedImageOp_subset_iff_subset_residual]

end SortedRelationsAndResiduals

end Papers.arxiv_2503_12523
