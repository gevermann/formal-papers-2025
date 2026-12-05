module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibtsam A. R. Alroily and Brahim Chaourar,
   "A super-multiplicative inequality for the number of finite unlabeled arbitrary and T_0
   topologies", arXiv:2511.17263 (v1), https://arxiv.org/abs/2511.17263v1. Original paper copyright
   (c) 2025 Ibtsam A. R. Alroily and Brahim Chaourar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Separation.Basic

/-!
# Finite Ground-Set Topologies and Homeomorphisms

Foundational ground-set topology definitions, canonical `TopologicalSpace` and `Homeomorph`
bridges, and cardinality/Boolean-algebra preservation under homeomorphisms for Ibtsam A. R. Alroily
and Brahim Chaourar, *A super-multiplicative inequality for the number of finite unlabeled
arbitrary and $T_0$ topologies* (`arXiv:2511.17263v1`).

## Main declarations

* **Ground-set finite topologies and `TopologicalSpace` bridge**:
  - `Papers.arxiv_2511_17263.IsFiniteTopologyOn`,
    `Papers.arxiv_2511_17263.groundTopologySize`: finite topologies on a ground subset
    `E : Set α` and their ground-set cardinality `E.ncard`.
  - `Papers.arxiv_2511_17263.IsFiniteTopologyOn.toTopologicalSpace`,
    `Papers.arxiv_2511_17263.opensOnGround`,
    `Papers.arxiv_2511_17263.finiteTopologyOnEquiv`: canonical equivalence between finite
    topologies on `E` and `TopologicalSpace ↥E`.
* **Homeomorphisms of finite topologies and set-operation preservation**:
  - `Papers.arxiv_2511_17263.imageSub`, `Papers.arxiv_2511_17263.IsTopologyHomeomorph`,
    `Papers.arxiv_2511_17263.AreHomeomorphicOpens`,
    `Papers.arxiv_2511_17263.AreHomeomorphicTopologies`: subtype-map subset images, ground-set
    topology homeomorphisms, homeomorphic open sets, and homeomorphic topologies.
  - `Papers.arxiv_2511_17263.topologyHomeomorphEquiv`,
    `Papers.arxiv_2511_17263.areHomeomorphicTopologies_iff_nonempty_homeomorph`: canonical bridge
    to `Homeomorph`.
  - `Papers.arxiv_2511_17263.AreHomeomorphicOpens.ncard_eq`,
    `Papers.arxiv_2511_17263.IsTopologyHomeomorph.ncard_imageSub_eq`,
    `Papers.arxiv_2511_17263.IsTopologyHomeomorph.imageSub_subset_imageSub_iff`,
    `Papers.arxiv_2511_17263.IsTopologyHomeomorph.imageSub_inter`,
    `Papers.arxiv_2511_17263.imageSub_union`,
    `Papers.arxiv_2511_17263.IsTopologyHomeomorph.imageSub_sdiff_ground`: cardinality and
    Boolean-algebra preservation under homeomorphisms.

## Source correspondence

- `Axioms_TmnInequality.tex` (`arXiv:2511.17263v1`), Section 2
  (lines 63–88):
  - `\label{Topo}` (Definition 2.1, lines 65–71): `Papers.arxiv_2511_17263.IsFiniteTopologyOn`,
    `Papers.arxiv_2511_17263.groundTopologySize`,
    `Papers.arxiv_2511_17263.finiteTopologyOnEquiv`.
  - `\label{TopoIso}` (Definition 2.2, lines 75–82):
    `Papers.arxiv_2511_17263.IsTopologyHomeomorph`,
    `Papers.arxiv_2511_17263.AreHomeomorphicOpens`,
    `Papers.arxiv_2511_17263.AreHomeomorphicTopologies`,
    `Papers.arxiv_2511_17263.areHomeomorphicTopologies_iff_nonempty_homeomorph`.
  - `\label{cardHomeo}` (Proposition 2.3, lines 86–88):
    `Papers.arxiv_2511_17263.AreHomeomorphicOpens.ncard_eq`,
    `Papers.arxiv_2511_17263.IsTopologyHomeomorph.imageSub_subset_imageSub_iff`,
    `Papers.arxiv_2511_17263.IsTopologyHomeomorph.imageSub_inter`,
    `Papers.arxiv_2511_17263.imageSub_union`,
    `Papers.arxiv_2511_17263.IsTopologyHomeomorph.imageSub_sdiff_ground`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_17263

/-! ### 1. Finite topologies on a ground set and `TopologicalSpace` bridge -/

section FiniteTopologyOn

variable {α : Type*}

/-- A collection `τ` of subsets of `E` is a finite topology on ground set `E` if `E` is finite,
every member of `τ` is contained in `E`, both `∅` and `E` belong to `τ`, and `τ` is closed under
binary unions and binary intersections. -/
def IsFiniteTopologyOn (E : Set α) (τ : Set (Set α)) : Prop :=
  E.Finite ∧ (∀ ⦃A⦄, A ∈ τ → A ⊆ E) ∧ ∅ ∈ τ ∧ E ∈ τ ∧
    (∀ ⦃A B⦄, A ∈ τ → B ∈ τ → A ∪ B ∈ τ) ∧ (∀ ⦃A B⦄, A ∈ τ → B ∈ τ → A ∩ B ∈ τ)

theorem isFiniteTopologyOn_def (E : Set α) (τ : Set (Set α)) :
    IsFiniteTopologyOn E τ =
      (E.Finite ∧ (∀ ⦃A⦄, A ∈ τ → A ⊆ E) ∧ ∅ ∈ τ ∧ E ∈ τ ∧
        (∀ ⦃A B⦄, A ∈ τ → B ∈ τ → A ∪ B ∈ τ) ∧ (∀ ⦃A B⦄, A ∈ τ → B ∈ τ → A ∩ B ∈ τ)) := by rfl

@[simp, grind =] theorem isFiniteTopologyOn_iff {E : Set α} {τ : Set (Set α)} :
    IsFiniteTopologyOn E τ ↔
      E.Finite ∧ (∀ ⦃A⦄, A ∈ τ → A ⊆ E) ∧ ∅ ∈ τ ∧ E ∈ τ ∧
        (∀ ⦃A B⦄, A ∈ τ → B ∈ τ → A ∪ B ∈ τ) ∧ (∀ ⦃A B⦄, A ∈ τ → B ∈ τ → A ∩ B ∈ τ) := Iff.rfl

/-- The ground set `E` of a finite topology `τ` is finite. -/
theorem IsFiniteTopologyOn.finite_ground {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) : E.Finite := hτ.1

/-- Every open set `A ∈ τ` is a subset of the ground set `E`. -/
theorem IsFiniteTopologyOn.subset_ground {E A : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hA : A ∈ τ) : A ⊆ E := hτ.2.1 hA

/-- Every open set `A ∈ τ` of a finite topology on `E` is finite. -/
theorem IsFiniteTopologyOn.finite_of_mem {E A : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hA : A ∈ τ) : A.Finite :=
  hτ.finite_ground.subset (hτ.subset_ground hA)

/-- The empty set belongs to any finite topology `τ` on `E`. -/
theorem IsFiniteTopologyOn.empty_mem {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) : ∅ ∈ τ := hτ.2.2.1

/-- The ground set `E` belongs to any finite topology `τ` on `E`. -/
theorem IsFiniteTopologyOn.ground_mem {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) : E ∈ τ := hτ.2.2.2.1

/-- A finite topology `τ` on `E` is closed under binary unions. -/
theorem IsFiniteTopologyOn.union_mem {E A B : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hA : A ∈ τ) (hB : B ∈ τ) : A ∪ B ∈ τ := hτ.2.2.2.2.1 hA hB

/-- A finite topology `τ` on `E` is closed under binary intersections. -/
theorem IsFiniteTopologyOn.inter_mem {E A B : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hA : A ∈ τ) (hB : B ∈ τ) : A ∩ B ∈ τ := hτ.2.2.2.2.2 hA hB

/-- Because `E` is finite, a finite topology `τ` on `E` is closed under arbitrary `sUnion`. -/
theorem IsFiniteTopologyOn.sUnion_mem {E : Set α} {τ S : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hS : S ⊆ τ) : ⋃₀ S ∈ τ := by
  have hS_fin : S.Finite :=
    hτ.finite_ground.powerset.subset fun A hA ↦ hτ.subset_ground (hS hA)
  revert hS
  refine Set.Finite.induction_on S hS_fin (fun _ ↦ ?_) fun _ _ ih hAT ↦ ?_
  · simpa using hτ.empty_mem
  · rw [Set.sUnion_insert]
    exact hτ.union_mem (hAT (Set.mem_insert _ _)) (ih ((Set.subset_insert _ _).trans hAT))

/-- The size (ground-set cardinality) of a finite topology on `E` is `E.ncard`. -/
noncomputable def groundTopologySize (E : Set α) : ℕ := E.ncard

theorem groundTopologySize_def (E : Set α) : groundTopologySize E = E.ncard := by rfl

@[simp, grind =] theorem groundTopologySize_apply (E : Set α) :
    groundTopologySize E = E.ncard := by rfl

/-- Additivity of `groundTopologySize` across disjoint finite ground sets. -/
theorem groundTopologySize_union_of_disjoint {E₁ E₂ : Set α} (h₁ : E₁.Finite) (h₂ : E₂.Finite)
    (hd : Disjoint E₁ E₂) :
    groundTopologySize (E₁ ∪ E₂) = groundTopologySize E₁ + groundTopologySize E₂ :=
  Set.ncard_union_eq hd h₁ h₂

/-- Canonical `TopologicalSpace ↥E` structure induced by a finite topology `τ` on `E`, whose open
sets `U : Set ↥E` are those with `(↑) '' U ∈ τ`. -/
@[instance_reducible]
def IsFiniteTopologyOn.toTopologicalSpace {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) : TopologicalSpace ↥E where
  IsOpen U := Subtype.val '' U ∈ τ
  isOpen_univ := by simpa [Subtype.coe_image_univ] using hτ.ground_mem
  isOpen_inter U V hU hV := by
    rw [Set.image_inter Subtype.val_injective]
    exact hτ.inter_mem hU hV
  isOpen_sUnion S hS := by
    have : Finite ↥E := hτ.finite_ground.to_subtype
    revert hS
    refine Set.Finite.induction_on S (Set.toFinite S) (fun _ ↦ ?_) fun _ _ ih hUT ↦ ?_
    · simpa using hτ.empty_mem
    · rw [Set.sUnion_insert, Set.image_union]
      exact hτ.union_mem (hUT _ (Set.mem_insert _ _))
        (ih fun V hV ↦ hUT V (Set.mem_insert_of_mem _ hV))

@[simp] theorem isOpen_toTopologicalSpace_iff {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (U : Set ↥E) :
    @IsOpen ↥E hτ.toTopologicalSpace U ↔ Subtype.val '' U ∈ τ := Iff.rfl

/-- Preimage openness criterion in `hτ.toTopologicalSpace` for subsets `A ⊆ E`. -/
theorem isOpen_preimage_toTopologicalSpace_iff {E A : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) (hAE : A ⊆ E) :
    @IsOpen ↥E hτ.toTopologicalSpace ((↑) ⁻¹' A) ↔ A ∈ τ := by
  rw [isOpen_toTopologicalSpace_iff, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hAE]

/-- Ground-set family of open subsets of `E` extracted from `t : TopologicalSpace ↥E`. -/
def opensOnGround (E : Set α) (t : TopologicalSpace ↥E) : Set (Set α) :=
  {A | A ⊆ E ∧ @IsOpen ↥E t ((↑) ⁻¹' A)}

theorem opensOnGround_def (E : Set α) (t : TopologicalSpace ↥E) :
    opensOnGround E t = {A | A ⊆ E ∧ @IsOpen ↥E t ((↑) ⁻¹' A)} := by rfl

@[simp, grind =] theorem mem_opensOnGround_iff {E A : Set α} {t : TopologicalSpace ↥E} :
    A ∈ opensOnGround E t ↔ A ⊆ E ∧ @IsOpen ↥E t ((↑) ⁻¹' A) := Iff.rfl

/-- For any finite ground set `E`, `opensOnGround E t` is a finite topology on `E`. -/
theorem isFiniteTopologyOn_opensOnGround {E : Set α} (hE : E.Finite)
    (t : TopologicalSpace ↥E) : IsFiniteTopologyOn E (opensOnGround E t) := by
  refine ⟨hE, fun A hA ↦ hA.1, ⟨Set.empty_subset E, @isOpen_empty ↥E t⟩,
    ⟨Set.Subset.rfl, ?_⟩, fun A B hA hB ↦ ⟨Set.union_subset hA.1 hB.1, hA.2.union hB.2⟩,
    fun A B hA hB ↦ ⟨Set.inter_subset_left.trans hA.1, hA.2.inter hB.2⟩⟩
  have hpre : ((↑) ⁻¹' E : Set ↥E) = Set.univ := Set.ext fun x ↦ iff_of_true x.2 trivial
  rw [hpre]
  exact @isOpen_univ ↥E t

@[simp] theorem opensOnGround_toTopologicalSpace {E : Set α} {τ : Set (Set α)}
    (hτ : IsFiniteTopologyOn E τ) : opensOnGround E hτ.toTopologicalSpace = τ := by
  ext A
  rw [mem_opensOnGround_iff]
  exact ⟨fun ⟨hAE, hOpen⟩ ↦ (isOpen_preimage_toTopologicalSpace_iff hτ hAE).mp hOpen,
    fun hA ↦ ⟨hτ.subset_ground hA,
      (isOpen_preimage_toTopologicalSpace_iff hτ (hτ.subset_ground hA)).mpr hA⟩⟩

@[simp] theorem toTopologicalSpace_opensOnGround {E : Set α} (hE : E.Finite)
    (t : TopologicalSpace ↥E) : (isFiniteTopologyOn_opensOnGround hE t).toTopologicalSpace = t := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  rw [isOpen_toTopologicalSpace_iff, mem_opensOnGround_iff,
    Set.preimage_image_eq U Subtype.val_injective]
  exact ⟨And.right, fun hU ↦ ⟨Subtype.coe_image_subset E U, hU⟩⟩

/-- Bundled equivalence between finite ground-set topologies on `E` and `TopologicalSpace ↥E`. -/
def finiteTopologyOnEquiv {E : Set α} (hE : E.Finite) :
    {τ : Set (Set α) // IsFiniteTopologyOn E τ} ≃ TopologicalSpace ↥E where
  toFun τ := τ.2.toTopologicalSpace
  invFun t := ⟨opensOnGround E t, isFiniteTopologyOn_opensOnGround hE t⟩
  left_inv τ := Subtype.ext (opensOnGround_toTopologicalSpace τ.2)
  right_inv t := toTopologicalSpace_opensOnGround hE t

@[simp] theorem finiteTopologyOnEquiv_apply {E : Set α} (hE : E.Finite)
    (τ : {τ : Set (Set α) // IsFiniteTopologyOn E τ}) :
    finiteTopologyOnEquiv hE τ = τ.2.toTopologicalSpace := by rfl

@[simp] theorem finiteTopologyOnEquiv_symm_apply {E : Set α} (hE : E.Finite)
    (t : TopologicalSpace ↥E) :
    (finiteTopologyOnEquiv hE).symm t =
      ⟨opensOnGround E t, isFiniteTopologyOn_opensOnGround hE t⟩ := by rfl

theorem coe_finiteTopologyOnEquiv_symm_apply {E : Set α} (hE : E.Finite)
    (t : TopologicalSpace ↥E) :
    ((finiteTopologyOnEquiv hE).symm t : Set (Set α)) = opensOnGround E t := by rfl

end FiniteTopologyOn

/-! ### 2. Homeomorphisms of ground-set topologies and preservation properties -/

section HomeomorphOnGround

variable {α β γ : Type*}

/-- Image of a subset `X : Set α` along a ground-set map `φ : ↥E₁ → ↥E₂`. -/
def imageSub {E₁ : Set α} {E₂ : Set β} (φ : ↥E₁ → ↥E₂) (X : Set α) : Set β :=
  Subtype.val '' (φ '' ((↑) ⁻¹' X))

theorem imageSub_def {E₁ : Set α} {E₂ : Set β} (φ : ↥E₁ → ↥E₂) (X : Set α) :
    imageSub φ X = Subtype.val '' (φ '' ((↑) ⁻¹' X)) := by rfl

@[simp, grind =] theorem mem_imageSub_iff {E₁ : Set α} {E₂ : Set β} {φ : ↥E₁ → ↥E₂} {X : Set α}
    {y : β} : y ∈ imageSub φ X ↔ ∃ x : ↥E₁, (x : α) ∈ X ∧ (φ x : β) = y := by
  simp only [imageSub_def, Set.mem_image, Set.mem_preimage, exists_exists_and_eq_and]

/-- `imageSub φ X` is always contained in the target ground set `E₂`. -/
theorem imageSub_subset_ground {E₁ : Set α} {E₂ : Set β} (φ : ↥E₁ → ↥E₂) (X : Set α) :
    imageSub φ X ⊆ E₂ :=
  Subtype.coe_image_subset E₂ _

/-- Monotonicity of `imageSub φ` with respect to set inclusion. -/
theorem imageSub_mono {E₁ : Set α} {E₂ : Set β} (φ : ↥E₁ → ↥E₂) {A B : Set α} (h : A ⊆ B) :
    imageSub φ A ⊆ imageSub φ B :=
  Set.image_mono (Set.image_mono (Set.preimage_mono h))

@[simp] theorem imageSub_empty {E₁ : Set α} {E₂ : Set β} (φ : ↥E₁ → ↥E₂) :
    imageSub φ ∅ = ∅ := by simp [imageSub_def]

@[simp] theorem imageSub_id {E₁ : Set α} {X : Set α} (hX : X ⊆ E₁) :
    imageSub (id : ↥E₁ → ↥E₁) X = X := by
  rw [imageSub_def, Set.image_id, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hX]

/-- Functoriality of `imageSub` under composition of ground-set maps. -/
theorem imageSub_comp {E₁ : Set α} {E₂ : Set β} {E₃ : Set γ}
    (ψ : ↥E₂ → ↥E₃) (φ : ↥E₁ → ↥E₂) (X : Set α) :
    imageSub (ψ ∘ φ) X = imageSub ψ (imageSub φ X) := by
  rw [imageSub_def, imageSub_def, imageSub_def,
    Set.preimage_image_eq _ Subtype.val_injective, Set.image_comp]

/-- `imageSub φ` commutes with binary unions. -/
@[simp] theorem imageSub_union {E₁ : Set α} {E₂ : Set β} (φ : ↥E₁ → ↥E₂) (A B : Set α) :
    imageSub φ (A ∪ B) = imageSub φ A ∪ imageSub φ B := by
  rw [imageSub_def, Set.preimage_union, Set.image_union, Set.image_union]
  rfl

/-- A map `φ : ↥E₁ → ↥E₂` is a homeomorphism from `(E₁, τ₁)` to `(E₂, τ₂)` if `φ` is bijective and
for every subset `X ⊆ E₁`, `imageSub φ X ∈ τ₂` holds if and only if `X ∈ τ₁`. -/
def IsTopologyHomeomorph {E₁ : Set α} (τ₁ : Set (Set α)) {E₂ : Set β} (τ₂ : Set (Set β))
    (φ : ↥E₁ → ↥E₂) : Prop :=
  Function.Bijective φ ∧ ∀ ⦃X⦄, X ⊆ E₁ → (imageSub φ X ∈ τ₂ ↔ X ∈ τ₁)

theorem isTopologyHomeomorph_def {E₁ : Set α} (τ₁ : Set (Set α)) {E₂ : Set β} (τ₂ : Set (Set β))
    (φ : ↥E₁ → ↥E₂) :
    IsTopologyHomeomorph τ₁ τ₂ φ =
      (Function.Bijective φ ∧ ∀ ⦃X⦄, X ⊆ E₁ → (imageSub φ X ∈ τ₂ ↔ X ∈ τ₁)) := by rfl

@[simp, grind =] theorem isTopologyHomeomorph_iff {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} :
    IsTopologyHomeomorph τ₁ τ₂ φ ↔
      Function.Bijective φ ∧ ∀ ⦃X⦄, X ⊆ E₁ → (imageSub φ X ∈ τ₂ ↔ X ∈ τ₁) := Iff.rfl

/-- A ground-set topology homeomorphism is bijective between the ground sets. -/
theorem IsTopologyHomeomorph.bijective {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ) :
    Function.Bijective φ := hφ.1

/-- Open-set reflection and preservation along `IsTopologyHomeomorph` for `X ⊆ E₁`. -/
theorem IsTopologyHomeomorph.imageSub_mem_iff {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ)
    {X : Set α} (hX : X ⊆ E₁) : imageSub φ X ∈ τ₂ ↔ X ∈ τ₁ := hφ.2 hX

/-- The identity map on `↥E` is a homeomorphism from `τ` to itself. -/
theorem IsTopologyHomeomorph.id (E : Set α) (τ : Set (Set α)) :
    IsTopologyHomeomorph τ τ (id : ↥E → ↥E) :=
  ⟨Function.bijective_id, fun _ hX ↦ by rw [imageSub_id hX]⟩

/-- Composition of ground-set topology homeomorphisms is a ground-set topology homeomorphism. -/
theorem IsTopologyHomeomorph.comp {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {E₃ : Set γ} {τ₃ : Set (Set γ)}
    {ψ : ↥E₂ → ↥E₃} {φ : ↥E₁ → ↥E₂}
    (hψ : IsTopologyHomeomorph τ₂ τ₃ ψ) (hφ : IsTopologyHomeomorph τ₁ τ₂ φ) :
    IsTopologyHomeomorph τ₁ τ₃ (ψ ∘ φ) :=
  ⟨hψ.bijective.comp hφ.bijective, fun X hX ↦ by
    rw [imageSub_comp, hψ.imageSub_mem_iff (imageSub_subset_ground φ X), hφ.imageSub_mem_iff hX]⟩

/-- Underlying bijection `↥E₁ ≃ ↥E₂` associated with `hφ : IsTopologyHomeomorph τ₁ τ₂ φ`. -/
noncomputable def IsTopologyHomeomorph.equiv {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ) :
    ↥E₁ ≃ ↥E₂ :=
  Equiv.ofBijective φ hφ.bijective

@[simp] theorem IsTopologyHomeomorph.equiv_apply {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ)
    (x : ↥E₁) : hφ.equiv x = φ x := by rfl

@[simp] theorem IsTopologyHomeomorph.imageSub_symm_imageSub {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ)
    {X : Set α} (hX : X ⊆ E₁) : imageSub hφ.equiv.symm (imageSub φ X) = X := by
  rw [← imageSub_comp]
  have hcomp : (hφ.equiv.symm : ↥E₂ → ↥E₁) ∘ φ = _root_.id :=
    funext fun x ↦ hφ.equiv.symm_apply_apply x
  rw [hcomp, imageSub_id hX]

@[simp] theorem IsTopologyHomeomorph.imageSub_imageSub_symm {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ)
    {Y : Set β} (hY : Y ⊆ E₂) : imageSub φ (imageSub hφ.equiv.symm Y) = Y := by
  rw [← imageSub_comp]
  have hcomp : φ ∘ (hφ.equiv.symm : ↥E₂ → ↥E₁) = _root_.id :=
    funext fun y ↦ hφ.equiv.apply_symm_apply y
  rw [hcomp, imageSub_id hY]

/-- The inverse bijection `hφ.equiv.symm` of a ground-set topology homeomorphism is again a
ground-set topology homeomorphism. -/
theorem IsTopologyHomeomorph.symm {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ) :
    IsTopologyHomeomorph τ₂ τ₁ hφ.equiv.symm :=
  ⟨hφ.equiv.symm.bijective, fun Y hY ↦ by
    rw [← hφ.imageSub_mem_iff (imageSub_subset_ground _ Y), hφ.imageSub_imageSub_symm hY]⟩

/-- Two open sets `X ∈ τ₁` and `Y ∈ τ₂` are homeomorphic if some homeomorphism `φ` from `τ₁` to
`τ₂` maps `X` to `Y`. -/
def AreHomeomorphicOpens (E₁ : Set α) (τ₁ : Set (Set α)) (X : Set α)
    (E₂ : Set β) (τ₂ : Set (Set β)) (Y : Set β) : Prop :=
  X ∈ τ₁ ∧ Y ∈ τ₂ ∧ ∃ φ : ↥E₁ → ↥E₂, IsTopologyHomeomorph τ₁ τ₂ φ ∧ imageSub φ X = Y

theorem areHomeomorphicOpens_def (E₁ : Set α) (τ₁ : Set (Set α)) (X : Set α)
    (E₂ : Set β) (τ₂ : Set (Set β)) (Y : Set β) :
    AreHomeomorphicOpens E₁ τ₁ X E₂ τ₂ Y =
      (X ∈ τ₁ ∧ Y ∈ τ₂ ∧ ∃ φ : ↥E₁ → ↥E₂, IsTopologyHomeomorph τ₁ τ₂ φ ∧ imageSub φ X = Y) := by
  rfl

@[simp, grind =] theorem areHomeomorphicOpens_iff {E₁ : Set α} {τ₁ : Set (Set α)} {X : Set α}
    {E₂ : Set β} {τ₂ : Set (Set β)} {Y : Set β} :
    AreHomeomorphicOpens E₁ τ₁ X E₂ τ₂ Y ↔
      X ∈ τ₁ ∧ Y ∈ τ₂ ∧ ∃ φ : ↥E₁ → ↥E₂, IsTopologyHomeomorph τ₁ τ₂ φ ∧ imageSub φ X = Y := Iff.rfl

/-- Reflexivity of `AreHomeomorphicOpens` for any `X ∈ τ` with `X ⊆ E`. -/
theorem AreHomeomorphicOpens.refl_of_subset {E : Set α} {τ : Set (Set α)} {X : Set α}
    (hX : X ∈ τ) (hXE : X ⊆ E) : AreHomeomorphicOpens E τ X E τ X :=
  ⟨hX, hX, _root_.id, IsTopologyHomeomorph.id E τ, imageSub_id hXE⟩

/-- Reflexivity of `AreHomeomorphicOpens` on a finite ground-set topology. -/
theorem AreHomeomorphicOpens.refl {E : Set α} {τ : Set (Set α)} {X : Set α}
    (hτ : IsFiniteTopologyOn E τ) (hX : X ∈ τ) : AreHomeomorphicOpens E τ X E τ X :=
  AreHomeomorphicOpens.refl_of_subset hX (hτ.subset_ground hX)

/-- Symmetry of `AreHomeomorphicOpens` when `X ⊆ E₁`. -/
theorem AreHomeomorphicOpens.symm_of_subset {E₁ : Set α} {τ₁ : Set (Set α)} {X : Set α}
    {E₂ : Set β} {τ₂ : Set (Set β)} {Y : Set β} (hXE : X ⊆ E₁)
    (h : AreHomeomorphicOpens E₁ τ₁ X E₂ τ₂ Y) :
    AreHomeomorphicOpens E₂ τ₂ Y E₁ τ₁ X := by
  rcases h with ⟨hX, hY, φ, hφ, rfl⟩
  exact ⟨hY, hX, hφ.equiv.symm, hφ.symm, hφ.imageSub_symm_imageSub hXE⟩

/-- Symmetry of `AreHomeomorphicOpens` for a finite topology `τ₁` on `E₁`. -/
theorem AreHomeomorphicOpens.symm {E₁ : Set α} {τ₁ : Set (Set α)} {X : Set α}
    {E₂ : Set β} {τ₂ : Set (Set β)} {Y : Set β} (hτ₁ : IsFiniteTopologyOn E₁ τ₁)
    (h : AreHomeomorphicOpens E₁ τ₁ X E₂ τ₂ Y) :
    AreHomeomorphicOpens E₂ τ₂ Y E₁ τ₁ X :=
  h.symm_of_subset (hτ₁.subset_ground h.1)

/-- Transitivity of `AreHomeomorphicOpens`. -/
theorem AreHomeomorphicOpens.trans {E₁ : Set α} {τ₁ : Set (Set α)} {X : Set α}
    {E₂ : Set β} {τ₂ : Set (Set β)} {Y : Set β} {E₃ : Set γ} {τ₃ : Set (Set γ)} {Z : Set γ}
    (h₁ : AreHomeomorphicOpens E₁ τ₁ X E₂ τ₂ Y)
    (h₂ : AreHomeomorphicOpens E₂ τ₂ Y E₃ τ₃ Z) :
    AreHomeomorphicOpens E₁ τ₁ X E₃ τ₃ Z := by
  rcases h₁ with ⟨hX, _, φ, hφ, rfl⟩
  rcases h₂ with ⟨_, hZ, ψ, hψ, rfl⟩
  exact ⟨hX, hZ, ψ ∘ φ, hψ.comp hφ, imageSub_comp ψ φ X⟩

/-- Two ground-set topologies `(E₁, τ₁)` and `(E₂, τ₂)` are homeomorphic if there exists a
ground-set topology homeomorphism `φ : ↥E₁ → ↥E₂`. -/
def AreHomeomorphicTopologies (E₁ : Set α) (τ₁ : Set (Set α))
    (E₂ : Set β) (τ₂ : Set (Set β)) : Prop :=
  ∃ φ : ↥E₁ → ↥E₂, IsTopologyHomeomorph τ₁ τ₂ φ

theorem areHomeomorphicTopologies_def (E₁ : Set α) (τ₁ : Set (Set α))
    (E₂ : Set β) (τ₂ : Set (Set β)) :
    AreHomeomorphicTopologies E₁ τ₁ E₂ τ₂ = ∃ φ : ↥E₁ → ↥E₂, IsTopologyHomeomorph τ₁ τ₂ φ := by rfl

@[grind =] theorem areHomeomorphicTopologies_iff {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} :
    AreHomeomorphicTopologies E₁ τ₁ E₂ τ₂ ↔
      ∃ φ : ↥E₁ → ↥E₂, IsTopologyHomeomorph τ₁ τ₂ φ := Iff.rfl

/-- Reflexivity of `AreHomeomorphicTopologies`. -/
theorem AreHomeomorphicTopologies.refl (E : Set α) (τ : Set (Set α)) :
    AreHomeomorphicTopologies E τ E τ :=
  ⟨_root_.id, IsTopologyHomeomorph.id E τ⟩

/-- Symmetry of `AreHomeomorphicTopologies`. -/
theorem AreHomeomorphicTopologies.symm {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} (h : AreHomeomorphicTopologies E₁ τ₁ E₂ τ₂) :
    AreHomeomorphicTopologies E₂ τ₂ E₁ τ₁ :=
  let ⟨_, hφ⟩ := h; ⟨hφ.equiv.symm, hφ.symm⟩

/-- Transitivity of `AreHomeomorphicTopologies`. -/
theorem AreHomeomorphicTopologies.trans {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {E₃ : Set γ} {τ₃ : Set (Set γ)}
    (h₁ : AreHomeomorphicTopologies E₁ τ₁ E₂ τ₂)
    (h₂ : AreHomeomorphicTopologies E₂ τ₂ E₃ τ₃) :
    AreHomeomorphicTopologies E₁ τ₁ E₃ τ₃ :=
  let ⟨_, hφ⟩ := h₁; let ⟨_, hψ⟩ := h₂; ⟨_, hψ.comp hφ⟩

/-- Convert a ground-set topology homeomorphism `φ` into a Mathlib `Homeomorph` between the
associated `TopologicalSpace` structures on `↥E₁` and `↥E₂`. -/
noncomputable def IsTopologyHomeomorph.toHomeomorph {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (hφ : IsTopologyHomeomorph τ₁ τ₂ φ) :
    @Homeomorph ↥E₁ ↥E₂ hτ₁.toTopologicalSpace hτ₂.toTopologicalSpace := by
  let _ := hτ₁.toTopologicalSpace
  let _ := hτ₂.toTopologicalSpace
  refine
    { toEquiv := hφ.equiv
      continuous_toFun := continuous_def.mpr fun V hV ↦ ?_
      continuous_invFun := continuous_def.mpr fun U hU ↦ ?_ }
  · rw [isOpen_toTopologicalSpace_iff] at hV ⊢
    change Subtype.val '' (φ ⁻¹' V) ∈ τ₁
    have hsub : Subtype.val '' (φ ⁻¹' V) ⊆ E₁ := Subtype.coe_image_subset E₁ _
    rw [← hφ.imageSub_mem_iff hsub, imageSub_def,
      Set.preimage_image_eq _ Subtype.val_injective,
      Set.image_preimage_eq V hφ.bijective.2]
    exact hV
  · rw [isOpen_toTopologicalSpace_iff] at hU ⊢
    change Subtype.val '' (⇑hφ.equiv.symm ⁻¹' U) ∈ τ₂
    rw [← hφ.equiv.image_eq_preimage_symm]
    have hsub : Subtype.val '' U ⊆ E₁ := Subtype.coe_image_subset E₁ U
    have himg : imageSub φ (Subtype.val '' U) = Subtype.val '' (⇑hφ.equiv '' U) := by
      rw [imageSub_def, Set.preimage_image_eq U Subtype.val_injective]
      rfl
    rw [← himg, hφ.imageSub_mem_iff hsub]
    exact hU

/-- Every Mathlib `Homeomorph` between `hτ₁.toTopologicalSpace` and `hτ₂.toTopologicalSpace`
satisfies `IsTopologyHomeomorph τ₁ τ₂`. -/
theorem IsTopologyHomeomorph.ofHomeomorph {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (e : @Homeomorph ↥E₁ ↥E₂ hτ₁.toTopologicalSpace hτ₂.toTopologicalSpace) :
    IsTopologyHomeomorph τ₁ τ₂ e := by
  let _ := hτ₁.toTopologicalSpace
  let _ := hτ₂.toTopologicalSpace
  refine ⟨e.bijective, fun X hX ↦ ?_⟩
  rw [imageSub_def, ← isOpen_toTopologicalSpace_iff hτ₂, e.isOpen_image,
    isOpen_preimage_toTopologicalSpace_iff hτ₁ hX]

/-- Bundled equivalence between ground-set topology homeomorphisms `{φ // IsTopologyHomeomorph ...}`
and Mathlib's `Homeomorph` between `(↥E₁, hτ₁.toTopologicalSpace)` and
`(↥E₂, hτ₂.toTopologicalSpace)`. -/
noncomputable def topologyHomeomorphEquiv {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂) :
    {φ : ↥E₁ → ↥E₂ // IsTopologyHomeomorph τ₁ τ₂ φ} ≃
      @Homeomorph ↥E₁ ↥E₂ hτ₁.toTopologicalSpace hτ₂.toTopologicalSpace where
  toFun φ := φ.2.toHomeomorph hτ₁ hτ₂
  invFun e := ⟨e, IsTopologyHomeomorph.ofHomeomorph hτ₁ hτ₂ e⟩
  left_inv _ := Subtype.ext rfl
  right_inv e := by
    let _ := hτ₁.toTopologicalSpace
    let _ := hτ₂.toTopologicalSpace
    exact Homeomorph.ext fun _ ↦ rfl

@[simp] theorem topologyHomeomorphEquiv_apply {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (φ : {φ : ↥E₁ → ↥E₂ // IsTopologyHomeomorph τ₁ τ₂ φ}) :
    topologyHomeomorphEquiv hτ₁ hτ₂ φ = φ.2.toHomeomorph hτ₁ hτ₂ := by rfl

@[simp] theorem topologyHomeomorphEquiv_symm_apply {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂)
    (e : @Homeomorph ↥E₁ ↥E₂ hτ₁.toTopologicalSpace hτ₂.toTopologicalSpace) :
    (topologyHomeomorphEquiv hτ₁ hτ₂).symm e =
      ⟨e, IsTopologyHomeomorph.ofHomeomorph hτ₁ hτ₂ e⟩ := by rfl

/-- Two finite ground-set topologies `(E₁, τ₁)` and `(E₂, τ₂)` are homeomorphic if and only if
the corresponding `TopologicalSpace` structures on `↥E₁` and `↥E₂` are homeomorphic. -/
theorem areHomeomorphicTopologies_iff_nonempty_homeomorph {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (hτ₂ : IsFiniteTopologyOn E₂ τ₂) :
    AreHomeomorphicTopologies E₁ τ₁ E₂ τ₂ ↔
      Nonempty (@Homeomorph ↥E₁ ↥E₂ hτ₁.toTopologicalSpace hτ₂.toTopologicalSpace) := by
  rw [areHomeomorphicTopologies_iff, ← nonempty_subtype]
  exact Equiv.nonempty_congr (topologyHomeomorphEquiv hτ₁ hτ₂)

/-- A ground-set topology homeomorphism preserves the cardinality of every subset `X ⊆ E₁`. -/
theorem IsTopologyHomeomorph.ncard_imageSub_eq {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ)
    {X : Set α} (hX : X ⊆ E₁) : (imageSub φ X).ncard = X.ncard := by
  rw [imageSub_def, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ hφ.bijective.1]
  conv_rhs => rw [← Set.inter_eq_right.mpr hX, ← Subtype.image_preimage_coe]
  rw [Set.ncard_image_of_injective _ Subtype.val_injective]

/-- Two homeomorphic open sets of finite topologies have the same cardinality. -/
theorem AreHomeomorphicOpens.ncard_eq {E₁ : Set α} {τ₁ : Set (Set α)} {X : Set α}
    {E₂ : Set β} {τ₂ : Set (Set β)} {Y : Set β}
    (hτ₁ : IsFiniteTopologyOn E₁ τ₁) (h : AreHomeomorphicOpens E₁ τ₁ X E₂ τ₂ Y) :
    X.ncard = Y.ncard := by
  rcases h with ⟨hX, _, φ, hφ, rfl⟩
  exact (hφ.ncard_imageSub_eq (hτ₁.subset_ground hX)).symm

/-- Ground-set topology homeomorphisms preserve and reflect set inclusion for `A ⊆ E₁`. -/
theorem IsTopologyHomeomorph.imageSub_subset_imageSub_iff {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ)
    {A B : Set α} (hA : A ⊆ E₁) : imageSub φ A ⊆ imageSub φ B ↔ A ⊆ B := by
  refine ⟨fun h a ha ↦ ?_, imageSub_mono φ⟩
  have hmem : (φ ⟨a, hA ha⟩ : β) ∈ imageSub φ B :=
    h (mem_imageSub_iff.mpr ⟨⟨a, hA ha⟩, ha, rfl⟩)
  rcases mem_imageSub_iff.mp hmem with ⟨x, hxB, hxeq⟩
  have hx : (x : α) = a := congrArg Subtype.val (hφ.bijective.1 (Subtype.ext hxeq))
  exact hx ▸ hxB

/-- Ground-set topology homeomorphisms preserve binary intersections. -/
theorem IsTopologyHomeomorph.imageSub_inter {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ)
    (A B : Set α) : imageSub φ (A ∩ B) = imageSub φ A ∩ imageSub φ B := by
  rw [imageSub_def, imageSub_def, imageSub_def, Set.preimage_inter,
    Set.image_inter hφ.bijective.1, Set.image_inter Subtype.val_injective]

/-- Ground-set topology homeomorphisms preserve relative complements in the ground set. -/
theorem IsTopologyHomeomorph.imageSub_sdiff_ground {E₁ : Set α} {τ₁ : Set (Set α)}
    {E₂ : Set β} {τ₂ : Set (Set β)} {φ : ↥E₁ → ↥E₂} (hφ : IsTopologyHomeomorph τ₁ τ₂ φ)
    (A : Set α) : imageSub φ (E₁ \ A) = E₂ \ imageSub φ A := by
  ext y
  simp only [mem_imageSub_iff, Set.mem_sdiff, not_exists, not_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨_, hxA⟩, rfl⟩
    exact ⟨(φ x).2, fun x' hx' hφeq ↦ hxA (hφ.bijective.1 (Subtype.ext hφeq) ▸ hx')⟩
  · rintro ⟨hyE₂, hyA⟩
    obtain ⟨x, hx⟩ := hφ.bijective.2 ⟨y, hyE₂⟩
    have hxy : (φ x : β) = y := congrArg Subtype.val hx
    exact ⟨x, ⟨x.2, fun hxA ↦ hyA x hxA hxy⟩, hxy⟩

end HomeomorphOnGround

end Papers.arxiv_2511_17263
