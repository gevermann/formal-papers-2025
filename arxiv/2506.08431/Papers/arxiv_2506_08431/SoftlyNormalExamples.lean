module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeraj Kumar Tomar, Fahed Zulfeqarr,
   M. C. Sharma, "Softly $\pi g\widehat{D}$-Normal Spaces", arXiv:2506.08431 (v1),
   https://arxiv.org/abs/2506.08431 (DOI: 10.5281/zenodo.15551191). Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08431.SoftlyNormal
public import Papers.arxiv_2506_08431.FiniteTopologies

/-!
# Clopen Subspace Heredity, Finite Examples, and Real-Line Witness (`arXiv:2506.08431v1`, Section 3)

Formalizes clopen subspace preimage preservation for $\pi g\widehat{D}$-closed and
$\pi g\widehat{D}$-open sets, clopen heredity of soft $\pi g\widehat{D}$-normality
(`Corollary 3.19`), the Section 3 finite topological examples (`Examples 3.7`, `3.8`, `3.9`,
`3.10`, and `3.11` repaired), and the non-degenerate Euclidean real-line witness (`ℝ`) from
Neeraj Kumar Tomar, Fahed Zulfeqarr, and M. C. Sharma, *Softly $\pi g\widehat{D}$-Normal Spaces*
(`arXiv:2506.08431v1`).

## Main declarations

- `isPiGDHatClosed_preimage_of_isClopen`, `isPiGDHatOpen_preimage_of_isClopen`: clopen subspace
  preimage preservation for $\pi g\widehat{D}$-closed and $\pi g\widehat{D}$-open sets.
- `isSoftlyPiGDHatNormal_clopen_subtype`: clopen subspace heredity (`Corollary 3.19`).
- `relEx37`, `relEx38`, `relEx39`, `relEx311r`: preorder relations for Section 3 finite spaces.
- `ex3_7_quasi_and_softly`, `ex3_8_almost_and_softly`, `ex3_9_almost_not_normal`,
  `ex3_11_repaired_piGDHatNormal`: `Examples 3.7`, `3.8` / `3.10`, `3.9`, and repaired `3.11`.
- `isSoftlyPiGDHatNormal_real`: non-degenerate witness on `ℝ`.

All declarations live strictly in `namespace Papers.«arxiv-2506.08431»` and rely only on standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2506_08431

open Set TopologicalSpace

/-! ### Clopen subspace preimages and heredity (`Corollary 3.19`) -/

section ClopenHeredity

private lemma closure_subtype_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) (S : Set M) :
    (Subtype.val : M → X) '' closure S = closure ((Subtype.val : M → X) '' S) :=
  (hM.isClosed.isClosedEmbedding_subtypeVal.closure_image_eq S).symm

private lemma interior_subtype_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) (S : Set M) :
    (Subtype.val : M → X) '' interior S = interior ((Subtype.val : M → X) '' S) := by
  refine Subset.antisymm
    (interior_maximal (Set.image_mono interior_subset)
      (hM.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_interior))
    fun x hx ↦ ?_
  rcases interior_subset hx with ⟨m, _, rfl⟩
  refine ⟨m, mem_interior.mpr ⟨(Subtype.val : M → X) ⁻¹' interior ((Subtype.val : M → X) '' S),
    fun y hy ↦ ?_, isOpen_interior.preimage continuous_subtype_val, hx⟩, rfl⟩
  rcases interior_subset hy with ⟨z, hzS, hzm⟩
  exact Subtype.val_injective hzm ▸ hzS

private lemma closure_inter_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) (A : Set X) :
    closure (A ∩ M) = closure A ∩ M := by
  refine Subset.antisymm
    (closure_minimal (inter_subset_inter_left M subset_closure)
      (isClosed_closure.inter hM.isClosed))
    fun x ⟨hxA, hxM⟩ ↦ mem_closure_iff.mpr fun U hUo hxU ↦ ?_
  obtain ⟨y, hyUM, hyA⟩ := mem_closure_iff.mp hxA (U ∩ M) (hUo.inter hM.isOpen) ⟨hxU, hxM⟩
  exact ⟨y, hyUM.1, hyA, hyUM.2⟩

private lemma interior_inter_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) (A : Set X) :
    interior (A ∩ M) = interior A ∩ M := by
  rw [interior_inter, hM.isOpen.interior_eq]

private lemma closure_union_compl_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) (A : Set X) :
    closure (A ∪ Mᶜ) = closure A ∪ Mᶜ := by
  rw [closure_union, hM.isOpen.isClosed_compl.closure_eq]

private lemma interior_union_compl_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) (A : Set X) :
    interior (A ∪ Mᶜ) = interior A ∪ Mᶜ := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (union_subset (interior_mono subset_union_left)
      (interior_maximal subset_union_right hM.isClosed.isOpen_compl))
  by_cases hxM : x ∈ M
  · left
    refine mem_interior.mpr ⟨interior (A ∪ Mᶜ) ∩ M, fun y ⟨hy1, hy2⟩ ↦ ?_,
      isOpen_interior.inter hM.isOpen, hx, hxM⟩
    exact (interior_subset hy1).resolve_right (fun hn ↦ hn hy2)
  · exact Or.inr hxM

private lemma preimage_interior_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) (A : Set X) :
    (Subtype.val : M → X) ⁻¹' interior (A ∩ M) = interior ((Subtype.val : M → X) ⁻¹' A) := by
  have heq : A ∩ M = (Subtype.val : M → X) '' ((Subtype.val : M → X) ⁻¹' A) := by
    ext x
    simp [and_comm]
  rw [heq, ← interior_subtype_clopen hM, Set.preimage_image_eq _ Subtype.val_injective]

private lemma isRegularOpen_subtype_iff_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) (S : Set M) :
    IsRegularOpen S ↔ IsRegularOpen ((Subtype.val : M → X) '' S) := by
  rw [isRegularOpen_iff, isRegularOpen_iff, ← closure_subtype_clopen hM,
    ← interior_subtype_clopen hM]
  exact (Subtype.val_injective.image_injective.eq_iff).symm

private lemma isRegularClosed_subtype_iff_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) (S : Set M) :
    IsRegularClosed S ↔ IsRegularClosed ((Subtype.val : M → X) '' S) := by
  rw [isRegularClosed_iff, isRegularClosed_iff, ← interior_subtype_clopen hM,
    ← closure_subtype_clopen hM]
  exact (Subtype.val_injective.image_injective.eq_iff).symm

private lemma isPiOpen_image_union_compl_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {S : Set M} (hS : IsPiOpen S) :
    IsPiOpen ((Subtype.val : M → X) '' S ∪ Mᶜ) := by
  classical
  obtain ⟨F, hF, rfl⟩ := isPiOpen_iff.mp hS
  have himg : IsPiOpen ((Subtype.val : M → X) '' ⋃ U ∈ F, U) := by
    refine isPiOpen_iff.mpr
      ⟨F.image (fun U : Set M ↦ (Subtype.val : M → X) '' U), fun V hV ↦ ?_, ?_⟩
    · obtain ⟨U, hUF, rfl⟩ := Finset.mem_image.mp hV
      exact (isRegularOpen_subtype_iff_clopen hM U).mp (hF U hUF)
    · ext x
      simp only [mem_iUnion, Finset.mem_image, mem_image, exists_prop]
      constructor
      · rintro ⟨_, ⟨U, hUF, rfl⟩, a, haU, rfl⟩
        exact ⟨a, ⟨U, hUF, haU⟩, rfl⟩
      · rintro ⟨a, ⟨U, hUF, haU⟩, rfl⟩
        exact ⟨(Subtype.val : M → X) '' U, ⟨U, hUF, rfl⟩, a, haU, rfl⟩
  exact himg.union (isPiOpen_of_isRegularOpen hM.compl.isRegularOpen)

private lemma isSemiOpen_image_union_compl_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {S : Set M} (hS : IsSemiOpen S) :
    IsSemiOpen ((Subtype.val : M → X) '' S ∪ Mᶜ) := by
  rw [isSemiOpen_iff, interior_union_compl_clopen hM, ← interior_subtype_clopen hM,
    closure_union_compl_clopen hM, ← closure_subtype_clopen hM]
  rintro x (⟨a, haS, rfl⟩ | hxMc)
  · exact Or.inl ⟨a, isSemiOpen_iff.mp hS haS, rfl⟩
  · exact Or.inr hxMc

private lemma isBetaOpen_preimage_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {A : Set X} (hA : IsBetaOpen A) :
    IsBetaOpen ((Subtype.val : M → X) ⁻¹' A) := by
  rw [isBetaOpen_iff]
  intro x hx
  have hx1 : (x : X) ∈ closure (interior (closure A)) ∩ M := ⟨isBetaOpen_iff.mp hA hx, x.2⟩
  rw [← closure_inter_clopen hM, ← interior_inter_clopen hM, ← closure_inter_clopen hM] at hx1
  have heq : A ∩ M = (Subtype.val : M → X) '' ((Subtype.val : M → X) ⁻¹' A) := by
    ext y
    simp [and_comm]
  rw [heq, ← closure_subtype_clopen hM, ← interior_subtype_clopen hM,
    ← closure_subtype_clopen hM] at hx1
  rcases hx1 with ⟨a, ha, hax⟩
  have hax' : a = x := Subtype.val_injective hax
  simpa [hax'] using ha

private lemma isBetaClosed_preimage_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {F : Set X} (hF : IsBetaClosed F) :
    IsBetaClosed ((Subtype.val : M → X) ⁻¹' F) := by
  rw [isBetaClosed_iff, ← preimage_compl]
  exact isBetaOpen_preimage_clopen hM (isBetaClosed_iff.mp hF)

private lemma image_betaClosure_preimage_subset_clopen {X : Type*} [TopologicalSpace X]
    {M : Set X} (hM : IsClopen M) (A : Set X) :
    (Subtype.val : M → X) '' betaClosure ((Subtype.val : M → X) ⁻¹' A) ⊆ betaClosure A := by
  rintro _ ⟨a, ha, rfl⟩
  rw [betaClosure_def, mem_sInter]
  intro F ⟨hF, hAF⟩
  exact mem_sInter.mp ha ((Subtype.val : M → X) ⁻¹' F)
    ⟨isBetaClosed_preimage_clopen hM hF, preimage_mono hAF⟩

private lemma isWClosed_preimage_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {F : Set X} (hF : IsWClosed F) :
    IsWClosed ((Subtype.val : M → X) ⁻¹' F) := by
  rw [isWClosed_iff] at hF ⊢
  intro U hFU hU
  have hUc : IsSemiOpen ((Subtype.val : M → X) '' U ∪ Mᶜ) :=
    isSemiOpen_image_union_compl_clopen hM (isSemiOpen_iff.mpr hU)
  have hFsub : F ⊆ (Subtype.val : M → X) '' U ∪ Mᶜ := fun x hx ↦ by
    by_cases hxM : x ∈ M
    · exact Or.inl ⟨⟨x, hxM⟩, hFU hx, rfl⟩
    · exact Or.inr hxM
  have hcl := hF _ hFsub (isSemiOpen_iff.mp hUc)
  intro a ha
  have haX : (a : X) ∈ closure ((Subtype.val : M → X) '' ((Subtype.val : M → X) ⁻¹' F)) := by
    rw [← closure_subtype_clopen hM]
    exact ⟨a, ha, rfl⟩
  have haF : (a : X) ∈ closure F :=
    closure_mono (image_preimage_subset (Subtype.val : M → X) F) haX
  rcases hcl haF with ⟨b, hbU, hba⟩ | haMc
  · exact Subtype.val_injective hba ▸ hbU
  · exact False.elim (haMc a.2)

private lemma isWOpen_preimage_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {U : Set X} (hU : IsWOpen U) :
    IsWOpen ((Subtype.val : M → X) ⁻¹' U) := by
  rw [isWOpen_iff, ← preimage_compl]
  exact isWClosed_preimage_clopen hM (isWOpen_iff.mp hU)

private lemma isDClosed_image_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {F : Set M} (hF : IsDClosed F) :
    IsDClosed ((Subtype.val : M → X) '' F) := by
  rw [isDClosed_iff] at hF ⊢
  intro U hU hFU
  have hUw : IsWOpen ((Subtype.val : M → X) ⁻¹' U) := isWOpen_preimage_clopen hM hU
  have hFsub : F ⊆ (Subtype.val : M → X) ⁻¹' U := fun a ha ↦ hFU ⟨a, ha, rfl⟩
  have hpcl := hF _ hUw hFsub
  have hpclX : preClosure ((Subtype.val : M → X) '' F) ⊆
      (Subtype.val : M → X) '' preClosure F := by
    rw [preClosure_def]
    refine sInter_subset_of_mem ⟨?_, Set.image_mono subset_preClosure⟩
    rw [isPreclosed_iff_closure_interior_subset, ← interior_subtype_clopen hM,
      ← closure_subtype_clopen hM]
    exact Set.image_mono (isPreclosed_iff_closure_interior_subset.mp isPreclosed_preClosure)
  intro x hx
  rcases hpclX hx with ⟨a, ha, rfl⟩
  have hain : a ∈ interior ((Subtype.val : M → X) ⁻¹' U) := hpcl ha
  have hxint : (a : X) ∈ interior (U ∩ M) := by
    rw [← preimage_interior_clopen hM] at hain
    exact hain
  exact interior_mono inter_subset_left hxint

private lemma isDOpen_image_union_compl_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {U : Set M} (hU : IsDOpen U) :
    IsDOpen ((Subtype.val : M → X) '' U ∪ Mᶜ) := by
  rw [isDOpen_iff]
  have heq : ((Subtype.val : M → X) '' U ∪ Mᶜ)ᶜ = (Subtype.val : M → X) '' Uᶜ := by
    ext x
    simp only [mem_compl_iff, mem_union, not_or, not_not, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, fun hxU ↦ h1 ⟨⟨x, h2⟩, hxU, rfl⟩, rfl⟩
    · rintro ⟨b, hbUc, rfl⟩
      exact ⟨fun ⟨a, haU, hba⟩ ↦ hbUc (Subtype.val_injective hba ▸ haU), b.2⟩
  rw [heq]
  exact isDClosed_image_clopen hM (isDOpen_iff.mp hU)

private lemma isDHatClosed_preimage_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {K : Set X} (hK : IsDHatClosed K) :
    IsDHatClosed ((Subtype.val : M → X) ⁻¹' K) := by
  rw [isDHatClosed_iff] at hK ⊢
  intro U hU hKU
  have hUo : IsDOpen ((Subtype.val : M → X) '' U ∪ Mᶜ) := isDOpen_image_union_compl_clopen hM hU
  have hKsub : K ⊆ (Subtype.val : M → X) '' U ∪ Mᶜ := fun x hx ↦ by
    by_cases hxM : x ∈ M
    · exact Or.inl ⟨⟨x, hxM⟩, hKU hx, rfl⟩
    · exact Or.inr hxM
  have hsp := hK _ hUo hKsub
  intro a ha
  have haX : (a : X) ∈ betaClosure K :=
    image_betaClosure_preimage_subset_clopen hM K ⟨a, ha, rfl⟩
  rcases hsp haX with ⟨b, hbU, hba⟩ | haMc
  · exact Subtype.val_injective hba ▸ hbU
  · exact False.elim (haMc a.2)

private lemma image_dHatClosure_preimage_subset_clopen {X : Type*} [TopologicalSpace X]
    {M : Set X} (hM : IsClopen M) (B : Set X) :
    (Subtype.val : M → X) '' dHatClosure ((Subtype.val : M → X) ⁻¹' B) ⊆ dHatClosure B := by
  rintro _ ⟨a, ha, rfl⟩
  rw [dHatClosure_def] at ha
  rw [dHatClosure_def, mem_sInter]
  intro K ⟨hK, hBK⟩
  exact mem_sInter.mp ha ((Subtype.val : M → X) ⁻¹' K)
    ⟨isDHatClosed_preimage_clopen hM hK, preimage_mono hBK⟩

/-- Preimages of $\pi g\widehat{D}$-closed sets in clopen subspaces are
$\pi g\widehat{D}$-closed. -/
theorem isPiGDHatClosed_preimage_of_isClopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {B : Set X} (hB : IsPiGDHatClosed B) :
    IsPiGDHatClosed ((Subtype.val : M → X) ⁻¹' B) := by
  rw [isPiGDHatClosed_iff] at hB ⊢
  intro U hU hBU
  have hUo : IsPiOpen ((Subtype.val : M → X) '' U ∪ Mᶜ) := isPiOpen_image_union_compl_clopen hM hU
  have hBsub : B ⊆ (Subtype.val : M → X) '' U ∪ Mᶜ := fun x hx ↦ by
    by_cases hxM : x ∈ M
    · exact Or.inl ⟨⟨x, hxM⟩, hBU hx, rfl⟩
    · exact Or.inr hxM
  have hd := hB _ hUo hBsub
  intro a ha
  have haX : (a : X) ∈ dHatClosure B :=
    image_dHatClosure_preimage_subset_clopen hM B ⟨a, ha, rfl⟩
  rcases hd haX with ⟨b, hbU, hba⟩ | haMc
  · exact Subtype.val_injective hba ▸ hbU
  · exact False.elim (haMc a.2)

/-- Preimages of $\pi g\widehat{D}$-open sets in clopen subspaces are
$\pi g\widehat{D}$-open. -/
theorem isPiGDHatOpen_preimage_of_isClopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {A : Set X} (hA : IsPiGDHatOpen A) :
    IsPiGDHatOpen ((Subtype.val : M → X) ⁻¹' A) := by
  rw [isPiGDHatOpen_iff, ← preimage_compl]
  exact isPiGDHatClosed_preimage_of_isClopen hM (isPiGDHatOpen_iff.mp hA)

private lemma isPiClosed_image_clopen {X : Type*} [TopologicalSpace X] {M : Set X}
    (hM : IsClopen M) {A : Set M} (hA : IsPiClosed A) :
    IsPiClosed ((Subtype.val : M → X) '' A) := by
  rw [isPiClosed_iff]
  have heq : ((Subtype.val : M → X) '' A)ᶜ = (Subtype.val : M → X) '' Aᶜ ∪ Mᶜ := by
    ext x
    simp only [mem_compl_iff, mem_image, mem_union]
    constructor
    · intro hx
      by_cases hxM : x ∈ M
      · left
        exact ⟨⟨x, hxM⟩, fun hxA ↦ hx ⟨⟨x, hxM⟩, hxA, rfl⟩, rfl⟩
      · exact Or.inr hxM
    · rintro (⟨b, hbA, rfl⟩ | hxM) ⟨a, haA, hba⟩
      · exact hbA (Subtype.val_injective hba ▸ haA)
      · exact hxM (hba ▸ a.2)
  rw [heq]
  exact isPiOpen_image_union_compl_clopen hM (isPiClosed_iff.mp hA)

/-- Soft $\pi g\widehat{D}$-normality is hereditary for clopen subspaces (`Corollary 3.19`). -/
theorem isSoftlyPiGDHatNormal_clopen_subtype {X : Type*} [TopologicalSpace X]
    (hX : IsSoftlyPiGDHatNormal X) {M : Set X} (hM : IsClopen M) :
    IsSoftlyPiGDHatNormal M where
  separated A B hA hB hAB := by
    obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ :=
      hX.separated (isPiClosed_image_clopen hM hA)
        ((isRegularClosed_subtype_iff_clopen hM B).mp hB)
        ((Set.disjoint_image_iff Subtype.val_injective).mpr hAB)
    refine ⟨(Subtype.val : M → X) ⁻¹' U, (Subtype.val : M → X) ⁻¹' V,
      isPiGDHatOpen_preimage_of_isClopen hM hUo, isPiGDHatOpen_preimage_of_isClopen hM hVo,
      fun a ha ↦ hAU ⟨a, ha, rfl⟩, fun b hb ↦ hBV ⟨b, hb, rfl⟩, hUV.preimage Subtype.val⟩

end ClopenHeredity

/-! ### Section 3 finite topological examples and real-line witness -/

section ExamplesAndWitnesses

/-- Preorder on `Fin 4` with clopen partition `{0}, {2}, {1, 3}`. -/
@[expose]
def relEx37 : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1))

/-- Preorder on `Fin 4` with clopen partition `{0}, {1}, {2, 3}`. -/
@[expose]
def relEx38 : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2))

/-- Preorder on `Fin 3` with opens `{∅, {0}, {0, 1}, {0, 2}, univ}`. -/
@[expose]
def relEx39 : Fin 3 → Fin 3 → Bool :=
  fun x y ↦ decide (x = y ∨ (y = 0 ∧ (x = 1 ∨ x = 2)))

/-- Preorder on `Fin 4` with opens generated by `{0}, {1}, {3}, {0, 1, 2}`. -/
@[expose]
def relEx311r : Fin 4 → Fin 4 → Bool :=
  fun x y ↦ decide (x = y ∨ (x = 2 ∧ (y = 0 ∨ y = 1)))

private lemma isOpen_partition_of_closed {X : Type*} (R : X → X → Bool)
    (hsym : ∀ x y, R x y = R y x) {F : Set X}
    (hF : @IsClosed X (topologyOfPreorder (fun x y ↦ R x y = true)) F) :
    @IsOpen X (topologyOfPreorder (fun x y ↦ R x y = true)) F := by
  let _ := topologyOfPreorder (fun x y ↦ R x y = true)
  rw [isClosed_topologyOfPreorder_iff] at hF
  rw [isOpen_topologyOfPreorder_iff]
  intro x y hx hR
  exact hF y x hx (by rwa [hsym])

/-- `Fin 4` with partition topology `{0}, {2}, {1, 3}` is quasi-normal, quasi
$\pi g\widehat{D}$-normal, and softly $\pi g\widehat{D}$-normal (`Example 3.7`). -/
theorem ex3_7_quasi_and_softly :
    let _ := topologyOfPreorder (fun x y ↦ relEx37 x y = true)
    IsQuasiNormal (Fin 4) ∧ IsQuasiPiGDHatNormal (Fin 4) ∧
      IsSoftlyPiGDHatNormal (Fin 4) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relEx37 x y = true)
  have hsym : ∀ x y, relEx37 x y = relEx37 y x := by decide
  have hq : IsQuasiNormal (Fin 4) := ⟨fun _ _ hA hB hAB ↦
    ⟨_, _, isOpen_partition_of_closed relEx37 hsym hA.isClosed,
      isOpen_partition_of_closed relEx37 hsym hB.isClosed, subset_rfl, subset_rfl, hAB⟩⟩
  exact ⟨hq, hq.isQuasiPiGDHatNormal,
    isSoftlyPiGDHatNormal_of_topologicalSpace⟩

/-- `Fin 4` with partition topology `{0}, {1}, {2, 3}` is almost normal, almost
$\pi g\widehat{D}$-normal, and softly $\pi g\widehat{D}$-normal (`Examples 3.8` and `3.10`). -/
theorem ex3_8_almost_and_softly :
    let _ := topologyOfPreorder (fun x y ↦ relEx38 x y = true)
    IsAlmostNormal (Fin 4) ∧ IsAlmostPiGDHatNormal (Fin 4) ∧
      IsSoftlyPiGDHatNormal (Fin 4) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relEx38 x y = true)
  have hsym : ∀ x y, relEx38 x y = relEx38 y x := by decide
  have ha : IsAlmostNormal (Fin 4) := ⟨fun _ _ hA hB hAB ↦
    ⟨_, _, isOpen_partition_of_closed relEx38 hsym hA,
      isOpen_partition_of_closed relEx38 hsym hB.isClosed, subset_rfl, subset_rfl, hAB⟩⟩
  exact ⟨ha, isAlmostPiGDHatNormal_of_topologicalSpace, isSoftlyPiGDHatNormal_of_topologicalSpace⟩

/-- On `Fin 3` with opens `{∅, {0}, {0, 1}, {0, 2}, univ}`, the space is almost normal (and almost
$\pi g\widehat{D}$-normal) but not normal (`Example 3.9`). -/
theorem ex3_9_almost_not_normal :
    let _ := topologyOfPreorder (fun x y ↦ relEx39 x y = true)
    IsAlmostNormal (Fin 3) ∧ IsAlmostPiGDHatNormal (Fin 3) ∧ ¬ NormalSpace (Fin 3) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relEx39 x y = true)
  have hreg : ∀ B : Set (Fin 3), IsRegularClosed B → B = ∅ ∨ B = Set.univ := by
    intro B hB
    have hBc : IsRegularOpen Bᶜ := isRegularClosed_iff_isRegularOpen_compl.mp hB
    by_cases hne : Bᶜ.Nonempty
    · left
      have h0 : (0 : Fin 3) ∈ Bᶜ := by
        rcases hne with ⟨x, hx⟩
        exact hBc.isOpen x 0 hx (by fin_cases x <;> decide)
      have hcl : closure Bᶜ = Set.univ := by
        refine eq_univ_of_forall fun z ↦ mem_closure_iff.mpr fun U hUo hzU ↦ ?_
        exact ⟨0, hUo z 0 hzU (by fin_cases z <;> decide), h0⟩
      have hBu : Bᶜ = Set.univ := by rw [← hBc.interior_closure, hcl, interior_univ]
      exact compl_univ_iff.mp hBu
    · right
      exact compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hne)
  have ha : IsAlmostNormal (Fin 3) := ⟨fun A B _ hB hAB ↦ by
    rcases hreg B hB with rfl | rfl
    · exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, subset_rfl, disjoint_empty _⟩
    · have hA0 : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.disjoint_left.mp hAB hx trivial
      subst hA0
      exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, subset_rfl, subset_univ _, empty_disjoint _⟩⟩
  refine ⟨ha, isAlmostPiGDHatNormal_of_topologicalSpace, fun hn ↦ ?_⟩
  have h1c : IsClosed ({1} : Set (Fin 3)) := by
    rw [isClosed_topologyOfPreorder_iff]
    intro x y hy hR
    have hy1 : y = 1 := hy
    subst hy1
    fin_cases x <;> simp_all [relEx39]
  have h2c : IsClosed ({2} : Set (Fin 3)) := by
    rw [isClosed_topologyOfPreorder_iff]
    intro x y hy hR
    have hy2 : y = 2 := hy
    subst hy2
    fin_cases x <;> simp_all [relEx39]
  obtain ⟨U, V, hUo, hVo, h1U, h2V, hUV⟩ :=
    @normal_separation (Fin 3) _ hn {1} {2} h1c h2c (by simp)
  have h0U : (0 : Fin 3) ∈ U := hUo 1 0 (h1U rfl) (by decide)
  have h0V : (0 : Fin 3) ∈ V := hVo 2 0 (h2V rfl) (by decide)
  exact Set.disjoint_left.mp hUV h0U h0V

/-- Completing the `Fin 4` family by `{0, 3}` yields the topology generated by `relEx311r`, which
is normal and hence $\pi g\widehat{D}$-normal (`Example 3.11` repaired). -/
theorem ex3_11_repaired_piGDHatNormal :
    let _ := topologyOfPreorder (fun x y ↦ relEx311r x y = true)
    IsPiGDHatNormal (Fin 4) := by
  dsimp only
  let _ := topologyOfPreorder (fun x y ↦ relEx311r x y = true)
  have h3 : IsClopen ({3} : Set (Fin 4)) := by
    refine ⟨?_, ?_⟩
    · rw [isClosed_topologyOfPreorder_iff]
      intro x y hy hR
      have hy3 : y = 3 := hy
      subst hy3
      fin_cases x <;> simp_all [relEx311r]
    · rw [isOpen_topologyOfPreorder_iff]
      intro x y hx hR
      have hx3 : x = 3 := hx
      subst hx3
      fin_cases y <;> simp_all [relEx311r]
  have hn : NormalSpace (Fin 4) := ⟨fun A B hA hB hAB ↦ by
    rw [isClosed_topologyOfPreorder_iff] at hA hB
    by_cases hA0 : A = ∅
    · subst hA0
      exact ⟨∅, Set.univ, isOpen_empty, isOpen_univ, subset_rfl, subset_univ _, empty_disjoint _⟩
    · by_cases hB0 : B = ∅
      · subst hB0
        exact ⟨Set.univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, subset_rfl, disjoint_empty _⟩
      · have hsub3 : ∀ {S : Set (Fin 4)},
            (∀ x y, y ∈ S → relEx311r x y = true → x ∈ S) → (2 : Fin 4) ∉ S →
            S ⊆ ({3} : Set (Fin 4)) := by
          intro S hSc h2S x hx
          by_contra hx3
          fin_cases x
          · exact h2S (hSc 2 0 hx (by decide))
          · exact h2S (hSc 2 1 hx (by decide))
          · exact h2S hx
          · exact hx3 rfl
        by_cases h2inA : (2 : Fin 4) ∈ A
        · have hBsub : B ⊆ ({3} : Set (Fin 4)) :=
            hsub3 hB fun h2B ↦ Set.disjoint_left.mp hAB h2inA h2B
          refine ⟨({3} : Set (Fin 4))ᶜ, {3}, h3.isClosed.isOpen_compl, h3.isOpen,
            fun a ha ha3 ↦ ?_, hBsub, disjoint_compl_left⟩
          rcases nonempty_iff_ne_empty.mpr hB0 with ⟨b, hbB⟩
          exact Set.disjoint_left.mp hAB ha (by rwa [ha3, ← hBsub hbB])
        · have hAsub : A ⊆ ({3} : Set (Fin 4)) := hsub3 hA h2inA
          rcases nonempty_iff_ne_empty.mpr hA0 with ⟨a, haA⟩
          by_cases h2inB : (2 : Fin 4) ∈ B
          · refine ⟨{3}, ({3} : Set (Fin 4))ᶜ, h3.isOpen, h3.isClosed.isOpen_compl,
              hAsub, fun b hb hb3 ↦ ?_, disjoint_compl_right⟩
            exact Set.disjoint_left.mp hAB (by rwa [hAsub haA] at haA) (by rwa [hb3] at hb)
          · rcases nonempty_iff_ne_empty.mpr hB0 with ⟨b, hbB⟩
            exact False.elim (Set.disjoint_left.mp hAB haA (by rwa [hAsub haA,
              ← hsub3 hB h2inB hbB]))⟩
  have hpi : IsPiNormal (Fin 4) := isPiNormal_of_normalSpace
  exact hpi.isPiGDHatNormal

/-- Non-degenerate real-line witness (`ℝ`): the Euclidean line satisfies
`IsSoftlyNormal ℝ`, `IsSoftlyPiGDHatNormal ℝ`, `IsPiGDHatT1 ℝ`, `IsPiGDHatT3 ℝ`, and
`IsPiGDHatT2 ℝ`. -/
theorem isSoftlyPiGDHatNormal_real :
    IsSoftlyNormal ℝ ∧ IsSoftlyPiGDHatNormal ℝ ∧ IsPiGDHatT3 ℝ ∧ IsPiGDHatT2 ℝ := by
  have hs : IsSoftlyNormal ℝ :=
    isSoftlyNormal_of_continuousUrysohnPiRegular continuousUrysohnPiRegular_of_normalSpace
  have ht1 : IsPiGDHatT1 ℝ := ⟨fun x ↦ isPiGDHatClosed_of_isClosed isClosed_singleton⟩
  have ht3 : IsPiGDHatT3 ℝ := ⟨⟩
  exact ⟨hs, isSoftlyPiGDHatNormal_of_topologicalSpace, ht3, isPiGDHatT2_of_isPiGDHatT3 ht3⟩

/-- Non-degenerate real-line witness (`ℝ`): the Euclidean line satisfies all ten normality
classes (`Definitions 3.1–3.5`) and all three separation classes (`Definition 3.20`). -/
theorem real_normality_and_separation_witness :
    IsPiNormal ℝ ∧ IsQuasiNormal ℝ ∧ IsAlmostNormal ℝ ∧ IsSoftlyNormal ℝ ∧ IsMildlyNormal ℝ ∧
      IsPiGDHatNormal ℝ ∧ IsQuasiPiGDHatNormal ℝ ∧ IsAlmostPiGDHatNormal ℝ ∧
      IsSoftlyPiGDHatNormal ℝ ∧ IsMildlyPiGDHatNormal ℝ ∧
      IsPiGDHatT1 ℝ ∧ IsPiGDHatT2 ℝ ∧ IsPiGDHatT3 ℝ := by
  have hpi : IsPiNormal ℝ := isPiNormal_of_normalSpace
  have hquasi : IsQuasiNormal ℝ := isQuasiNormal_of_normalSpace
  have halmost : IsAlmostNormal ℝ := hpi.isAlmostNormal
  have hsoft : IsSoftlyNormal ℝ := halmost.isSoftlyNormal
  have hmild : IsMildlyNormal ℝ := hsoft.isMildlyNormal
  have hpiGD : IsPiGDHatNormal ℝ := hpi.isPiGDHatNormal
  have hquasiGD : IsQuasiPiGDHatNormal ℝ := hquasi.isQuasiPiGDHatNormal
  have halmostGD : IsAlmostPiGDHatNormal ℝ := halmost.isAlmostPiGDHatNormal
  have hsoftGD : IsSoftlyPiGDHatNormal ℝ := isSoftlyPiGDHatNormal_of_topologicalSpace
  have hmildGD : IsMildlyPiGDHatNormal ℝ := isMildlyPiGDHatNormal_of_topologicalSpace
  have ht1 : IsPiGDHatT1 ℝ := ⟨fun x ↦ isPiGDHatClosed_of_isClosed isClosed_singleton⟩
  have ht3 : IsPiGDHatT3 ℝ := ⟨⟩
  have ht2 : IsPiGDHatT2 ℝ := isPiGDHatT2_of_isPiGDHatT3 ht3
  exact ⟨hpi, hquasi, halmost, hsoft, hmild,
    hpiGD, hquasiGD, halmostGD, hsoftGD, hmildGD,
    ht1, ht2, ht3⟩

end ExamplesAndWitnesses

end Papers.arxiv_2506_08431
