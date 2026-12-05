module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Tent, "On universal-homogeneous
   hyperbolic graphs and spaces and their isometry groups", arXiv:2502.14813,
   https://arxiv.org/abs/2502.14813, DOI: https://doi.org/10.1112/blms.70307. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.GromovHyperbolic
public import Mathlib.CategoryTheory.ConcreteCategory.Bundled

/-!
# Metric Amalgamation, Universality, Homogeneity, and Hyperbolic Classes

Formalizes the Section 1 amalgamation `(AP)`, joint-embedding `(JEP)`, hereditary `(HP)`,
universality, and homogeneity definitions on `CategoryTheory.Bundled MetricSpace`, proves
`\label{lem:homogenous implies amalgamation}` (`hasMetricAP_of_universal_homogeneous`), and
defines the Gromov $\delta$-hyperbolic finite and rational-distance
metric classes for Katrin Tent, *On universal-homogeneous hyperbolic graphs and spaces and their
isometry groups* (`arXiv:2502.14813`).

## Main declarations

- `instMetricSpaceBundled`, `IsMetricIsoClosed`, `HasMetricAP`, `HasMetricJEP`, `HasMetricHP`,
  `IsMetricUniversal`, `IsMetricHomogeneous`
- `exists_amalgam_in_ambient_of_universal_homogeneous`,
  `hasMetricAP_of_universal_homogeneous`, `hasMetricAP_of_universal_homogeneous_finite`
- `HasRatDist`, `finiteDeltaHyperbolicClass`, `finiteRatDistDeltaHyperbolicClass`

## Source correspondence

- `hyperbolicUrysohn.tex`:
  `\label{lem:homogenous implies amalgamation}`, `\label{def:hyperbolic}`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Set

namespace Papers.arxiv_2502_14813

universe u v

/-! ### Metric Amalgamation, Universality, and Homogeneity -/

section MetricAmalgamation

/-- Canonical `MetricSpace` instance on a bundled metric space
`X : CategoryTheory.Bundled.{u} MetricSpace`. -/
scoped instance instMetricSpaceBundled (X : Bundled.{u} MetricSpace) : MetricSpace X :=
  X.str

/-- A class `C` of bundled metric spaces is *closed under isometries* if whenever `X ∈ C` and
`Y` is isometric to `X`, we have `Y ∈ C`. -/
def IsMetricIsoClosed (C : Set (Bundled.{u} MetricSpace)) : Prop :=
  ∀ ⦃X Y : Bundled.{u} MetricSpace⦄, X ∈ C → Nonempty (X ≃ᵢ Y) → Y ∈ C

/-- Explicit equational unfolding of `IsMetricIsoClosed`. -/
lemma isMetricIsoClosed_def (C : Set (Bundled.{u} MetricSpace)) :
    IsMetricIsoClosed C =
      (∀ ⦃X Y : Bundled.{u} MetricSpace⦄, X ∈ C → Nonempty (X ≃ᵢ Y) → Y ∈ C) :=
  rfl

@[simp, grind =]
lemma isMetricIsoClosed_iff {C : Set (Bundled.{u} MetricSpace)} :
    IsMetricIsoClosed C ↔
      ∀ ⦃X Y : Bundled.{u} MetricSpace⦄, X ∈ C → Nonempty (X ≃ᵢ Y) → Y ∈ C :=
  Iff.rfl

/-- A class `C` of metric spaces has the *amalgamation property* `(AP)` if every span of isometries
`i₁ : A → B₁` and `i₂ : A → B₂` with `A, B₁, B₂ ∈ C` completes to a commuting square of isometries
`k₁ : B₁ → D` and `k₂ : B₂ → D` into some `D ∈ C`. -/
def HasMetricAP (C : Set (Bundled.{u} MetricSpace)) : Prop :=
  ∀ ⦃A B₁ B₂ : Bundled.{u} MetricSpace⦄, A ∈ C → B₁ ∈ C → B₂ ∈ C →
    ∀ ⦃i₁ : A → B₁⦄ ⦃i₂ : A → B₂⦄, Isometry i₁ → Isometry i₂ →
      ∃ (D : Bundled.{u} MetricSpace) (k₁ : B₁ → D) (k₂ : B₂ → D),
        D ∈ C ∧ Isometry k₁ ∧ Isometry k₂ ∧ k₁ ∘ i₁ = k₂ ∘ i₂

/-- Explicit equational unfolding of `HasMetricAP`. -/
lemma hasMetricAP_def (C : Set (Bundled.{u} MetricSpace)) :
    HasMetricAP C =
      (∀ ⦃A B₁ B₂ : Bundled.{u} MetricSpace⦄, A ∈ C → B₁ ∈ C → B₂ ∈ C →
        ∀ ⦃i₁ : A → B₁⦄ ⦃i₂ : A → B₂⦄, Isometry i₁ → Isometry i₂ →
          ∃ (D : Bundled.{u} MetricSpace) (k₁ : B₁ → D) (k₂ : B₂ → D),
            D ∈ C ∧ Isometry k₁ ∧ Isometry k₂ ∧ k₁ ∘ i₁ = k₂ ∘ i₂) :=
  rfl

@[simp, grind =]
lemma hasMetricAP_iff {C : Set (Bundled.{u} MetricSpace)} :
    HasMetricAP C ↔
      ∀ ⦃A B₁ B₂ : Bundled.{u} MetricSpace⦄, A ∈ C → B₁ ∈ C → B₂ ∈ C →
        ∀ ⦃i₁ : A → B₁⦄ ⦃i₂ : A → B₂⦄, Isometry i₁ → Isometry i₂ →
          ∃ (D : Bundled.{u} MetricSpace) (k₁ : B₁ → D) (k₂ : B₂ → D),
            D ∈ C ∧ Isometry k₁ ∧ Isometry k₂ ∧ k₁ ∘ i₁ = k₂ ∘ i₂ :=
  Iff.rfl

/-- A class `C` of metric spaces has the *joint embedding property* `(JEP)` if any two spaces
`B₁, B₂ ∈ C` both admit isometries into a common space `D ∈ C`. -/
def HasMetricJEP (C : Set (Bundled.{u} MetricSpace)) : Prop :=
  ∀ ⦃B₁ B₂ : Bundled.{u} MetricSpace⦄, B₁ ∈ C → B₂ ∈ C →
    ∃ (D : Bundled.{u} MetricSpace) (k₁ : B₁ → D) (k₂ : B₂ → D),
      D ∈ C ∧ Isometry k₁ ∧ Isometry k₂

/-- Explicit equational unfolding of `HasMetricJEP`. -/
lemma hasMetricJEP_def (C : Set (Bundled.{u} MetricSpace)) :
    HasMetricJEP C =
      (∀ ⦃B₁ B₂ : Bundled.{u} MetricSpace⦄, B₁ ∈ C → B₂ ∈ C →
        ∃ (D : Bundled.{u} MetricSpace) (k₁ : B₁ → D) (k₂ : B₂ → D),
          D ∈ C ∧ Isometry k₁ ∧ Isometry k₂) :=
  rfl

@[simp, grind =]
lemma hasMetricJEP_iff {C : Set (Bundled.{u} MetricSpace)} :
    HasMetricJEP C ↔
      ∀ ⦃B₁ B₂ : Bundled.{u} MetricSpace⦄, B₁ ∈ C → B₂ ∈ C →
        ∃ (D : Bundled.{u} MetricSpace) (k₁ : B₁ → D) (k₂ : B₂ → D),
          D ∈ C ∧ Isometry k₁ ∧ Isometry k₂ :=
  Iff.rfl

/-- A class `C` of metric spaces has the *hereditary property* `(HP)` if every metric space `A`
admitting an isometry into some `B ∈ C` belongs to `C`. -/
def HasMetricHP (C : Set (Bundled.{u} MetricSpace)) : Prop :=
  ∀ ⦃A B : Bundled.{u} MetricSpace⦄, B ∈ C → (∃ f : A → B, Isometry f) → A ∈ C

/-- Explicit equational unfolding of `HasMetricHP`. -/
lemma hasMetricHP_def (C : Set (Bundled.{u} MetricSpace)) :
    HasMetricHP C =
      (∀ ⦃A B : Bundled.{u} MetricSpace⦄, B ∈ C → (∃ f : A → B, Isometry f) → A ∈ C) :=
  rfl

@[simp, grind =]
lemma hasMetricHP_iff {C : Set (Bundled.{u} MetricSpace)} :
    HasMetricHP C ↔
      ∀ ⦃A B : Bundled.{u} MetricSpace⦄, B ∈ C → (∃ f : A → B, Isometry f) → A ∈ C :=
  Iff.rfl

/-- Every hereditary class of metric spaces is closed under isometric equivalences. -/
lemma HasMetricHP.isMetricIsoClosed {C : Set (Bundled.{u} MetricSpace)} (h : HasMetricHP C) :
    IsMetricIsoClosed C :=
  fun _ _ hX ⟨e⟩ ↦ h hX ⟨e.symm, e.symm.isometry⟩

/-- Every hereditary class of metric spaces is closed under passing to subspaces. -/
lemma HasMetricHP.subtype {C : Set (Bundled.{u} MetricSpace)} (h : HasMetricHP C)
    {B : Bundled.{u} MetricSpace} (hB : B ∈ C) (S : Set B) :
    Bundled.of (c := MetricSpace) (↥S) ∈ C :=
  h hB ⟨Subtype.val, isometry_subtype_coe⟩

/-- A metric space `M` is *universal* for a class `C` if every `A ∈ C` admits an isometry into
`M`. -/
def IsMetricUniversal (M : Type u) [MetricSpace M] (C : Set (Bundled.{u} MetricSpace)) : Prop :=
  ∀ ⦃A : Bundled.{u} MetricSpace⦄, A ∈ C → ∃ f : A → M, Isometry f

/-- Explicit equational unfolding of `IsMetricUniversal`. -/
lemma isMetricUniversal_def (M : Type u) [MetricSpace M] (C : Set (Bundled.{u} MetricSpace)) :
    IsMetricUniversal M C =
      (∀ ⦃A : Bundled.{u} MetricSpace⦄, A ∈ C → ∃ f : A → M, Isometry f) :=
  rfl

@[simp, grind =]
lemma isMetricUniversal_iff {M : Type u} [MetricSpace M] {C : Set (Bundled.{u} MetricSpace)} :
    IsMetricUniversal M C ↔
      ∀ ⦃A : Bundled.{u} MetricSpace⦄, A ∈ C → ∃ f : A → M, Isometry f :=
  Iff.rfl

/-- Universality for a larger class implies universality for any subclass. -/
lemma IsMetricUniversal.mono {M : Type u} [MetricSpace M]
    {C₁ C₂ : Set (Bundled.{u} MetricSpace)} (hsub : C₁ ⊆ C₂)
    (h : IsMetricUniversal M C₂) : IsMetricUniversal M C₁ :=
  fun _ hA ↦ h (hsub hA)

/-- Universality is invariant under isometric equivalence of the ambient space. -/
lemma IsMetricUniversal.congr {M N : Type u} [MetricSpace M] [MetricSpace N]
    {C : Set (Bundled.{u} MetricSpace)} (e : M ≃ᵢ N) :
    IsMetricUniversal M C ↔ IsMetricUniversal N C := by
  refine ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h hA
    exact ⟨e ∘ f, e.isometry.comp hf⟩
  · obtain ⟨f, hf⟩ := h hA
    exact ⟨e.symm ∘ f, e.symm.isometry.comp hf⟩

/-- A metric space `M` is *homogeneous* for a class `C` if every isometric equivalence between two
subspaces `S, T : Set M` whose subtype spaces belong to `C` extends to an isometry `M ≃ᵢ M`. -/
def IsMetricHomogeneous (M : Type u) [MetricSpace M] (C : Set (Bundled.{u} MetricSpace)) : Prop :=
  ∀ ⦃S T : Set M⦄,
    Bundled.of (c := MetricSpace) (↥S) ∈ C → Bundled.of (c := MetricSpace) (↥T) ∈ C →
    ∀ φ : S ≃ᵢ T, ∃ α : M ≃ᵢ M, ∀ x : S, α x.1 = (φ x).1

/-- Explicit equational unfolding of `IsMetricHomogeneous`. -/
lemma isMetricHomogeneous_def (M : Type u) [MetricSpace M] (C : Set (Bundled.{u} MetricSpace)) :
    IsMetricHomogeneous M C =
      (∀ ⦃S T : Set M⦄,
        Bundled.of (c := MetricSpace) (↥S) ∈ C → Bundled.of (c := MetricSpace) (↥T) ∈ C →
        ∀ φ : S ≃ᵢ T, ∃ α : M ≃ᵢ M, ∀ x : S, α x.1 = (φ x).1) :=
  rfl

@[simp, grind =]
lemma isMetricHomogeneous_iff {M : Type u} [MetricSpace M] {C : Set (Bundled.{u} MetricSpace)} :
    IsMetricHomogeneous M C ↔
      ∀ ⦃S T : Set M⦄,
        Bundled.of (c := MetricSpace) (↥S) ∈ C → Bundled.of (c := MetricSpace) (↥T) ∈ C →
        ∀ φ : S ≃ᵢ T, ∃ α : M ≃ᵢ M, ∀ x : S, α x.1 = (φ x).1 :=
  Iff.rfl

/-- Homogeneity for a larger class implies homogeneity for any subclass. -/
lemma IsMetricHomogeneous.mono {M : Type u} [MetricSpace M]
    {C₁ C₂ : Set (Bundled.{u} MetricSpace)} (hsub : C₁ ⊆ C₂)
    (h : IsMetricHomogeneous M C₂) : IsMetricHomogeneous M C₁ :=
  fun _ _ hS hT φ ↦ h (hsub hS) (hsub hT) φ

/-- Homogeneity for an isometry-closed class is invariant under isometric equivalence of the
ambient space. -/
lemma IsMetricHomogeneous.congr {M N : Type u} [MetricSpace M] [MetricSpace N]
    {C : Set (Bundled.{u} MetricSpace)} (hiso : IsMetricIsoClosed C) (e : M ≃ᵢ N) :
    IsMetricHomogeneous M C ↔ IsMetricHomogeneous N C := by
  have forward : ∀ {P Q : Type u} [MetricSpace P] [MetricSpace Q],
      (P ≃ᵢ Q) → IsMetricHomogeneous P C → IsMetricHomogeneous Q C := by
    intro P Q _ _ f hP S T hS hT φ
    let eS : (↥(f ⁻¹' S)) ≃ᵢ ↥S :=
      { toFun := fun x ↦ ⟨f x.1, x.2⟩
        invFun := fun y ↦ ⟨f.symm y.1, by simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1)
        isometry_toFun := Isometry.of_dist_eq fun x y ↦ f.dist_eq x.1 y.1 }
    let eT : (↥(f ⁻¹' T)) ≃ᵢ ↥T :=
      { toFun := fun x ↦ ⟨f x.1, x.2⟩
        invFun := fun y ↦ ⟨f.symm y.1, by simp [y.2]⟩
        left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1)
        isometry_toFun := Isometry.of_dist_eq fun x y ↦ f.dist_eq x.1 y.1 }
    have hS' : Bundled.of (c := MetricSpace) (↥(f ⁻¹' S)) ∈ C := hiso hS ⟨eS.symm⟩
    have hT' : Bundled.of (c := MetricSpace) (↥(f ⁻¹' T)) ∈ C := hiso hT ⟨eT.symm⟩
    obtain ⟨α, hα⟩ := hP hS' hT' ((eS.trans φ).trans eT.symm)
    refine ⟨(f.symm.trans α).trans f, fun y ↦ ?_⟩
    have h1 := hα ⟨f.symm y.1, by simp [y.2]⟩
    have h2 : f (α (f.symm y.1)) = f (f.symm (φ ⟨f (f.symm y.1), by simp [y.2]⟩).1) :=
      congrArg f h1
    simpa only [IsometryEquiv.trans_apply, IsometryEquiv.apply_symm_apply, Subtype.coe_eta] using h2
  exact ⟨forward e, forward e.symm⟩

/-- For an isometry-closed class `C`, homogeneity of `M` for `C` is equivalent to the condition
that any two isometric embeddings of a member `A ∈ C` into `M` differ by an ambient isometry of
`M`. -/
theorem isMetricHomogeneous_iff_embedding_extend {M : Type u} [MetricSpace M]
    {C : Set (Bundled.{u} MetricSpace)} (hiso : IsMetricIsoClosed C) :
    IsMetricHomogeneous M C ↔
      ∀ ⦃A : Bundled.{u} MetricSpace⦄, A ∈ C →
        ∀ ⦃g₁ g₂ : A → M⦄, Isometry g₁ → Isometry g₂ →
          ∃ α : M ≃ᵢ M, ∀ x : A, α (g₁ x) = g₂ x := by
  constructor
  · intro hhom A hA g₁ g₂ hg₁ hg₂
    let e₁ : A ≃ᵢ Set.range g₁ := hg₁.isometryEquivOnRange
    let e₂ : A ≃ᵢ Set.range g₂ := hg₂.isometryEquivOnRange
    have hS : Bundled.of (c := MetricSpace) (↥(Set.range g₁)) ∈ C := hiso hA ⟨e₁⟩
    have hT : Bundled.of (c := MetricSpace) (↥(Set.range g₂)) ∈ C := hiso hA ⟨e₂⟩
    obtain ⟨α, hα⟩ := hhom hS hT (e₁.symm.trans e₂)
    refine ⟨α, fun x ↦ ?_⟩
    have hx := hα (e₁ x)
    rw [IsometryEquiv.trans_apply, e₁.symm_apply_apply] at hx
    exact hx
  · intro hext S T hS _ φ
    obtain ⟨α, hα⟩ := hext hS (isometry_subtype_coe (s := S))
      (isometry_subtype_coe.comp φ.isometry)
    exact ⟨α, fun x ↦ hα x⟩

/-- If `M` is universal and homogeneous for an isometry-closed class `C` of metric spaces, then
every span of isometries `i₁ : A → B₁` and `i₂ : A → B₂` in `C` can be amalgamated inside `M`. -/
theorem exists_amalgam_in_ambient_of_universal_homogeneous
    {M : Type u} [MetricSpace M] {C : Set (Bundled.{u} MetricSpace)}
    (hiso : IsMetricIsoClosed C)
    (huniv : IsMetricUniversal M C)
    (hhom : IsMetricHomogeneous M C)
    {A B₁ B₂ : Bundled.{u} MetricSpace}
    (hA : A ∈ C) (hB₁ : B₁ ∈ C) (hB₂ : B₂ ∈ C)
    {i₁ : A → B₁} {i₂ : A → B₂} (hi₁ : Isometry i₁) (hi₂ : Isometry i₂) :
    ∃ (k₁ : B₁ → M) (k₂ : B₂ → M),
      Isometry k₁ ∧ Isometry k₂ ∧ k₁ ∘ i₁ = k₂ ∘ i₂ := by
  obtain ⟨f₁, hf₁⟩ := huniv hB₁
  obtain ⟨f₂, hf₂⟩ := huniv hB₂
  obtain ⟨α, hα⟩ := (isMetricHomogeneous_iff_embedding_extend hiso).mp hhom
    hA (hf₁.comp hi₁) (hf₂.comp hi₂)
  refine ⟨α ∘ f₁, f₂, α.isometry.comp hf₁, hf₂, ?_⟩
  funext a
  exact hα a

/-- If `M` is universal and homogeneous for an isometry-closed class `C` of metric spaces, and
every union of two subspaces of `M` belonging to `C` is contained in a subspace of `M` belonging
to `C`, then `C` has the amalgamation property `(AP)`. -/
theorem hasMetricAP_of_universal_homogeneous
    {M : Type u} [MetricSpace M] {C : Set (Bundled.{u} MetricSpace)}
    (hiso : IsMetricIsoClosed C)
    (huniv : IsMetricUniversal M C)
    (hhom : IsMetricHomogeneous M C)
    (hunion : ∀ S₁ S₂ : Set M,
      Bundled.of (c := MetricSpace) (↥S₁) ∈ C → Bundled.of (c := MetricSpace) (↥S₂) ∈ C →
      ∃ U : Set M, S₁ ∪ S₂ ⊆ U ∧ Bundled.of (c := MetricSpace) (↥U) ∈ C) :
    HasMetricAP C := by
  intro A B₁ B₂ hA hB₁ hB₂ i₁ i₂ hi₁ hi₂
  obtain ⟨k₁, k₂, hk₁, hk₂, hcomm⟩ :=
    exists_amalgam_in_ambient_of_universal_homogeneous hiso huniv hhom hA hB₁ hB₂ hi₁ hi₂
  have hS₁ : Bundled.of (c := MetricSpace) (↥(Set.range k₁)) ∈ C :=
    hiso hB₁ ⟨hk₁.isometryEquivOnRange⟩
  have hS₂ : Bundled.of (c := MetricSpace) (↥(Set.range k₂)) ∈ C :=
    hiso hB₂ ⟨hk₂.isometryEquivOnRange⟩
  obtain ⟨U, hUsub, hUmem⟩ := hunion (Set.range k₁) (Set.range k₂) hS₁ hS₂
  let j₁ : B₁ → ↥U := fun b ↦ ⟨k₁ b, hUsub (Or.inl ⟨b, rfl⟩)⟩
  let j₂ : B₂ → ↥U := fun b ↦ ⟨k₂ b, hUsub (Or.inr ⟨b, rfl⟩)⟩
  refine ⟨Bundled.of (c := MetricSpace) (↥U), j₁, j₂, hUmem,
    Isometry.of_dist_eq fun x y ↦ hk₁.dist_eq x y,
    Isometry.of_dist_eq fun x y ↦ hk₂.dist_eq x y, ?_⟩
  funext a
  apply Subtype.ext
  exact congrFun hcomm a

/-- Finite-subspace version of `hasMetricAP_of_universal_homogeneous`: if `M` is universal and
homogeneous for an isometry-closed class `C` of finite metric spaces, and every finite subspace of
`M` is contained in a subspace belonging to `C`, then `C` has `(AP)`. -/
theorem hasMetricAP_of_universal_homogeneous_finite
    {M : Type u} [MetricSpace M] {C : Set (Bundled.{u} MetricSpace)}
    (hiso : IsMetricIsoClosed C)
    (huniv : IsMetricUniversal M C)
    (hhom : IsMetricHomogeneous M C)
    (hfin : ∀ X : Bundled.{u} MetricSpace, X ∈ C → Finite X)
    (hcontain : ∀ S : Set M, S.Finite →
      ∃ U : Set M, S ⊆ U ∧ Bundled.of (c := MetricSpace) (↥U) ∈ C) :
    HasMetricAP C := by
  refine hasMetricAP_of_universal_homogeneous hiso huniv hhom fun S₁ S₂ hS₁ hS₂ ↦ ?_
  have hfin₁ : S₁.Finite := Set.finite_coe_iff.mp (hfin _ hS₁)
  have hfin₂ : S₂.Finite := Set.finite_coe_iff.mp (hfin _ hS₂)
  exact hcontain (S₁ ∪ S₂) (hfin₁.union hfin₂)

end MetricAmalgamation

/-! ### Classes of Finite $\delta$-Hyperbolic Metric Spaces -/

section HyperbolicClasses

/-- A pseudometric space `X` has *rational distances* if every pairwise distance lies in the range
of the canonical inclusion `ℚ → ℝ`. -/
def HasRatDist (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ x y : X, ∃ q : ℚ, dist x y = (q : ℝ)

/-- Explicit equational unfolding of `HasRatDist`. -/
lemma hasRatDist_def (X : Type*) [PseudoMetricSpace X] :
    HasRatDist X = (∀ x y : X, ∃ q : ℚ, dist x y = (q : ℝ)) :=
  rfl

@[simp, grind =]
lemma hasRatDist_iff {X : Type*} [PseudoMetricSpace X] :
    HasRatDist X ↔ ∀ x y : X, ∃ q : ℚ, dist x y = (q : ℝ) :=
  Iff.rfl

/-- Having rational distances pulls back along any isometry. -/
lemma hasRatDist_of_isometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hY : HasRatDist Y) : HasRatDist X := by
  intro x y
  obtain ⟨q, hq⟩ := hY (f x) (f y)
  exact ⟨q, (hf.dist_eq x y).symm.trans hq⟩

/-- Every subspace of a pseudometric space with rational distances has rational distances. -/
lemma HasRatDist.subtype {X : Type*} [PseudoMetricSpace X] (hX : HasRatDist X) (S : Set X) :
    HasRatDist (↥S) :=
  hasRatDist_of_isometry isometry_subtype_coe hX

/-- The class of all finite Gromov $\delta$-hyperbolic metric spaces in universe `u`. -/
def finiteDeltaHyperbolicClass (δ : ℝ) : Set (Bundled.{u} MetricSpace) :=
  {X : Bundled.{u} MetricSpace | Finite X ∧ Metric.IsDeltaHyperbolic X δ}

/-- Explicit equational unfolding of `finiteDeltaHyperbolicClass`. -/
lemma finiteDeltaHyperbolicClass_def (δ : ℝ) :
    finiteDeltaHyperbolicClass.{u} δ =
      {X : Bundled.{u} MetricSpace | Finite X ∧ Metric.IsDeltaHyperbolic X δ} :=
  rfl

@[simp, grind =]
lemma mem_finiteDeltaHyperbolicClass_iff {δ : ℝ} {X : Bundled.{u} MetricSpace} :
    X ∈ finiteDeltaHyperbolicClass.{u} δ ↔ Finite X ∧ Metric.IsDeltaHyperbolic X δ :=
  Iff.rfl

/-- The class of finite $\delta$-hyperbolic metric spaces is hereditary. -/
lemma hasMetricHP_finiteDeltaHyperbolicClass (δ : ℝ) :
    HasMetricHP (finiteDeltaHyperbolicClass.{u} δ) := by
  rintro A B ⟨hfin, hhyp⟩ ⟨f, hf⟩
  have := hfin
  exact ⟨Finite.of_injective f hf.injective, hf.isDeltaHyperbolic hhyp⟩

/-- The class of finite $\delta$-hyperbolic metric spaces is closed under isometries. -/
lemma isMetricIsoClosed_finiteDeltaHyperbolicClass (δ : ℝ) :
    IsMetricIsoClosed (finiteDeltaHyperbolicClass.{u} δ) :=
  (hasMetricHP_finiteDeltaHyperbolicClass δ).isMetricIsoClosed

/-- The class of all finite Gromov $\delta$-hyperbolic metric spaces with rational distances in
universe `u`. -/
def finiteRatDistDeltaHyperbolicClass (δ : ℝ) : Set (Bundled.{u} MetricSpace) :=
  {X : Bundled.{u} MetricSpace | Finite X ∧ HasRatDist X ∧ Metric.IsDeltaHyperbolic X δ}

/-- Explicit equational unfolding of `finiteRatDistDeltaHyperbolicClass`. -/
lemma finiteRatDistDeltaHyperbolicClass_def (δ : ℝ) :
    finiteRatDistDeltaHyperbolicClass.{u} δ =
      {X : Bundled.{u} MetricSpace | Finite X ∧ HasRatDist X ∧ Metric.IsDeltaHyperbolic X δ} :=
  rfl

@[simp, grind =]
lemma mem_finiteRatDistDeltaHyperbolicClass_iff {δ : ℝ} {X : Bundled.{u} MetricSpace} :
    X ∈ finiteRatDistDeltaHyperbolicClass.{u} δ ↔
      Finite X ∧ HasRatDist X ∧ Metric.IsDeltaHyperbolic X δ :=
  Iff.rfl

/-- Every finite $\delta$-hyperbolic space with rational distances belongs to the class of all
finite $\delta$-hyperbolic spaces. -/
lemma finiteRatDistDeltaHyperbolicClass_subset (δ : ℝ) :
    finiteRatDistDeltaHyperbolicClass.{u} δ ⊆ finiteDeltaHyperbolicClass.{u} δ :=
  fun _ ⟨hfin, _, hhyp⟩ ↦ ⟨hfin, hhyp⟩

/-- The class of finite $\delta$-hyperbolic metric spaces with rational distances is hereditary. -/
lemma hasMetricHP_finiteRatDistDeltaHyperbolicClass (δ : ℝ) :
    HasMetricHP (finiteRatDistDeltaHyperbolicClass.{u} δ) := by
  rintro A B ⟨hfin, hrat, hhyp⟩ ⟨f, hf⟩
  have := hfin
  exact ⟨Finite.of_injective f hf.injective,
    hasRatDist_of_isometry hf hrat, hf.isDeltaHyperbolic hhyp⟩

/-- The class of finite $\delta$-hyperbolic metric spaces with rational distances is closed under
isometries. -/
lemma isMetricIsoClosed_finiteRatDistDeltaHyperbolicClass (δ : ℝ) :
    IsMetricIsoClosed (finiteRatDistDeltaHyperbolicClass.{u} δ) :=
  (hasMetricHP_finiteRatDistDeltaHyperbolicClass δ).isMetricIsoClosed

end HyperbolicClasses

end Papers.arxiv_2502_14813
