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

public import Papers.arxiv_2506_08431.GeneralizedSets

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UrysohnsLemma

/-!
# Softly $\pi g\widehat{D}$-Normal Spaces (`arXiv:2506.08431v1`, Section 3)

Formalizes the Section 3 normality and separation characterizations (`Definitions 3.1–3.5`, `3.20`),
hierarchy implications (`Remark 3.6`), unconditional collapse of weak $\pi g\widehat{D}$-normality,
equivalent characterizations (`Theorems 3.12`, `3.13`), Urysohn-type sufficiency and continuous
open preimage lemmas (`Theorem 3.14` repaired), topological invariance (`Theorem 3.15`,
`Corollary 3.16`), closed-domain heredity (`Theorem 3.18`), and separation axiom implications
(`Theorem 3.21`) from Neeraj Kumar Tomar, Fahed Zulfeqarr, and M. C. Sharma,
*Softly $\pi g\widehat{D}$-Normal Spaces* (`arXiv:2506.08431v1`), built on
`Papers.«arxiv-2506.08431».Defs` and `Papers.«arxiv-2506.08431».GeneralizedSets`.

All declarations live strictly in `namespace Papers.«arxiv-2506.08431»` and rely only on standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2506_08431

open Set TopologicalSpace

/-! ### Characterization `_iff` lemmas (`Definitions 3.1–3.5`, `3.20`) -/

section ClassIffs

variable {X : Type*} [TopologicalSpace X]

/-- Characterization of `IsSoftlyNormal`. -/
lemma isSoftlyNormal_iff :
    IsSoftlyNormal X ↔
      ∀ ⦃A B : Set X⦄, IsPiClosed A → IsRegularClosed B → Disjoint A B →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsSoftlyPiGDHatNormal`. -/
lemma isSoftlyPiGDHatNormal_iff :
    IsSoftlyPiGDHatNormal X ↔
      ∀ ⦃A B : Set X⦄, IsPiClosed A → IsRegularClosed B → Disjoint A B →
        ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsAlmostNormal`. -/
lemma isAlmostNormal_iff :
    IsAlmostNormal X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsRegularClosed B → Disjoint A B →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsAlmostPiGDHatNormal`. -/
lemma isAlmostPiGDHatNormal_iff :
    IsAlmostPiGDHatNormal X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsRegularClosed B → Disjoint A B →
        ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsPiNormal`. -/
lemma isPiNormal_iff :
    IsPiNormal X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsPiClosed B → Disjoint A B →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsPiGDHatNormal`. -/
lemma isPiGDHatNormal_iff :
    IsPiGDHatNormal X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsPiClosed B → Disjoint A B →
        ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsQuasiNormal`. -/
lemma isQuasiNormal_iff :
    IsQuasiNormal X ↔
      ∀ ⦃A B : Set X⦄, IsPiClosed A → IsPiClosed B → Disjoint A B →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsQuasiPiGDHatNormal`. -/
lemma isQuasiPiGDHatNormal_iff :
    IsQuasiPiGDHatNormal X ↔
      ∀ ⦃A B : Set X⦄, IsPiClosed A → IsPiClosed B → Disjoint A B →
        ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsMildlyNormal`. -/
lemma isMildlyNormal_iff :
    IsMildlyNormal X ↔
      ∀ ⦃A B : Set X⦄, IsRegularClosed A → IsRegularClosed B → Disjoint A B →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsMildlyPiGDHatNormal`. -/
lemma isMildlyPiGDHatNormal_iff :
    IsMildlyPiGDHatNormal X ↔
      ∀ ⦃A B : Set X⦄, IsRegularClosed A → IsRegularClosed B → Disjoint A B →
        ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsPiGDHatT1`. -/
lemma isPiGDHatT1_iff :
    IsPiGDHatT1 X ↔ ∀ x : X, IsPiGDHatClosed ({x} : Set X) :=
  ⟨fun h ↦ h.piGDHatClosed_singleton, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsPiGDHatT2`. -/
lemma isPiGDHatT2_iff :
    IsPiGDHatT2 X ↔
      ∀ ⦃x y : X⦄, x ≠ y →
        ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V :=
  ⟨fun h ↦ h.separated, fun h ↦ ⟨h⟩⟩

/-- Characterization of `IsPiGDHatT3`. -/
lemma isPiGDHatT3_iff :
    IsPiGDHatT3 X ↔ IsSoftlyPiGDHatNormal X ∧ IsPiGDHatT1 X :=
  ⟨fun h ↦ ⟨h.toIsSoftlyPiGDHatNormal, h.toIsPiGDHatT1⟩,
    fun ⟨h₁, h₂⟩ ↦ @IsPiGDHatT3.mk X _ h₁ h₂⟩

end ClassIffs

/-! ### Hierarchy implications (`Remark 3.6`) and unconditional weak separation -/

section Hierarchy

variable {X : Type*} [TopologicalSpace X]

/-- Every normal space is $\pi$-normal. -/
theorem isPiNormal_of_normalSpace [NormalSpace X] : IsPiNormal X where
  separated _ _ hA hB hAB :=
    let ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := normal_separation hA hB.isClosed hAB
    ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩

/-- Every normal space is quasi-normal. -/
theorem isQuasiNormal_of_normalSpace [NormalSpace X] : IsQuasiNormal X where
  separated _ _ hA hB hAB :=
    let ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := normal_separation hA.isClosed hB.isClosed hAB
    ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩

/-- Every $\pi$-normal space is almost normal. -/
theorem IsPiNormal.isAlmostNormal (hX : IsPiNormal X) : IsAlmostNormal X where
  separated _ _ hA hB hAB := hX.separated hA (isPiClosed_of_isRegularClosed hB) hAB

/-- Every quasi-normal space is softly normal. -/
theorem IsQuasiNormal.isSoftlyNormal (hX : IsQuasiNormal X) : IsSoftlyNormal X where
  separated _ _ hA hB hAB := hX.separated hA (isPiClosed_of_isRegularClosed hB) hAB

/-- Every almost normal space is softly normal. -/
theorem IsAlmostNormal.isSoftlyNormal (hX : IsAlmostNormal X) : IsSoftlyNormal X where
  separated _ _ hA hB hAB := hX.separated hA.isClosed hB hAB

/-- Every softly normal space is mildly normal. -/
theorem IsSoftlyNormal.isMildlyNormal (hX : IsSoftlyNormal X) : IsMildlyNormal X where
  separated _ _ hA hB hAB := hX.separated (isPiClosed_of_isRegularClosed hA) hB hAB

/-- Every $\pi$-normal space is $\pi g\widehat{D}$-normal. -/
theorem IsPiNormal.isPiGDHatNormal (hX : IsPiNormal X) : IsPiGDHatNormal X where
  separated _ _ hA hB hAB :=
    let ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := hX.separated hA hB hAB
    ⟨U, V, isPiGDHatOpen_of_isOpen hUo, isPiGDHatOpen_of_isOpen hVo, hAU, hBV, hUV⟩

/-- Every quasi-normal space is quasi $\pi g\widehat{D}$-normal. -/
theorem IsQuasiNormal.isQuasiPiGDHatNormal (hX : IsQuasiNormal X) : IsQuasiPiGDHatNormal X where
  separated _ _ hA hB hAB :=
    let ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := hX.separated hA hB hAB
    ⟨U, V, isPiGDHatOpen_of_isOpen hUo, isPiGDHatOpen_of_isOpen hVo, hAU, hBV, hUV⟩

/-- Every almost normal space is almost $\pi g\widehat{D}$-normal. -/
theorem IsAlmostNormal.isAlmostPiGDHatNormal (hX : IsAlmostNormal X) :
    IsAlmostPiGDHatNormal X where
  separated _ _ hA hB hAB :=
    let ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := hX.separated hA hB hAB
    ⟨U, V, isPiGDHatOpen_of_isOpen hUo, isPiGDHatOpen_of_isOpen hVo, hAU, hBV, hUV⟩

/-- Every softly normal space is softly $\pi g\widehat{D}$-normal. -/
theorem IsSoftlyNormal.isSoftlyPiGDHatNormal (hX : IsSoftlyNormal X) :
    IsSoftlyPiGDHatNormal X where
  separated _ _ hA hB hAB :=
    let ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := hX.separated hA hB hAB
    ⟨U, V, isPiGDHatOpen_of_isOpen hUo, isPiGDHatOpen_of_isOpen hVo, hAU, hBV, hUV⟩

/-- Every mildly normal space is mildly $\pi g\widehat{D}$-normal. -/
theorem IsMildlyNormal.isMildlyPiGDHatNormal (hX : IsMildlyNormal X) :
    IsMildlyPiGDHatNormal X where
  separated _ _ hA hB hAB :=
    let ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := hX.separated hA hB hAB
    ⟨U, V, isPiGDHatOpen_of_isOpen hUo, isPiGDHatOpen_of_isOpen hVo, hAU, hBV, hUV⟩

/-- Every $\pi g\widehat{D}$-normal space is almost $\pi g\widehat{D}$-normal. -/
theorem IsPiGDHatNormal.isAlmostPiGDHatNormal (hX : IsPiGDHatNormal X) :
    IsAlmostPiGDHatNormal X where
  separated _ _ hA hB hAB := hX.separated hA (isPiClosed_of_isRegularClosed hB) hAB

/-- Every quasi $\pi g\widehat{D}$-normal space is softly $\pi g\widehat{D}$-normal. -/
theorem IsQuasiPiGDHatNormal.isSoftlyPiGDHatNormal (hX : IsQuasiPiGDHatNormal X) :
    IsSoftlyPiGDHatNormal X where
  separated _ _ hA hB hAB := hX.separated hA (isPiClosed_of_isRegularClosed hB) hAB

/-- Every almost $\pi g\widehat{D}$-normal space is softly $\pi g\widehat{D}$-normal. -/
theorem IsAlmostPiGDHatNormal.isSoftlyPiGDHatNormal (hX : IsAlmostPiGDHatNormal X) :
    IsSoftlyPiGDHatNormal X where
  separated _ _ hA hB hAB := hX.separated hA.isClosed hB hAB

/-- Every softly $\pi g\widehat{D}$-normal space is mildly $\pi g\widehat{D}$-normal. -/
theorem IsSoftlyPiGDHatNormal.isMildlyPiGDHatNormal (hX : IsSoftlyPiGDHatNormal X) :
    IsMildlyPiGDHatNormal X where
  separated _ _ hA hB hAB := hX.separated (isPiClosed_of_isRegularClosed hA) hB hAB

/-- Unconditional separation by complement of a regular closed set: every topological space is
almost $\pi g\widehat{D}$-normal. -/
scoped instance instIsAlmostPiGDHatNormal : IsAlmostPiGDHatNormal X where
  separated _ B _ hB hAB :=
    ⟨Bᶜ, B, isPiGDHatOpen_of_isOpen hB.isClosed.isOpen_compl, isPiGDHatOpen_of_isRegularClosed hB,
      hAB.subset_compl_right, subset_rfl, disjoint_compl_left⟩

/-- Every topological space is unconditionally almost $\pi g\widehat{D}$-normal. -/
theorem isAlmostPiGDHatNormal_of_topologicalSpace : IsAlmostPiGDHatNormal X :=
  inferInstance

/-- Unconditional weak separation: every topological space is softly $\pi g\widehat{D}$-normal. -/
scoped instance instIsSoftlyPiGDHatNormal : IsSoftlyPiGDHatNormal X :=
  IsAlmostPiGDHatNormal.isSoftlyPiGDHatNormal inferInstance

/-- Every topological space is unconditionally softly $\pi g\widehat{D}$-normal. -/
theorem isSoftlyPiGDHatNormal_of_topologicalSpace : IsSoftlyPiGDHatNormal X :=
  inferInstance

/-- Unconditional weak separation: every topological space is mildly $\pi g\widehat{D}$-normal. -/
scoped instance instIsMildlyPiGDHatNormal : IsMildlyPiGDHatNormal X :=
  IsSoftlyPiGDHatNormal.isMildlyPiGDHatNormal inferInstance

/-- Every topological space is unconditionally mildly $\pi g\widehat{D}$-normal. -/
theorem isMildlyPiGDHatNormal_of_topologicalSpace : IsMildlyPiGDHatNormal X :=
  inferInstance

/-- Because every topological space is almost-, softly-, and mildly-$\pi g\widehat{D}$-normal,
all three notions are mutually equivalent on every space. -/
theorem weak_piGDHatNormal_tfae :
    List.TFAE [IsAlmostPiGDHatNormal X, IsSoftlyPiGDHatNormal X, IsMildlyPiGDHatNormal X] := by
  tfae_have 1 → 2 := fun _ ↦ inferInstance
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 3 → 1 := fun _ ↦ inferInstance
  tfae_finish

end Hierarchy

/-! ### Equivalence characterizations (`Theorems 3.12`, `3.13`) -/

section Characterizations

variable (X : Type*) [TopologicalSpace X]

/-- Four-way equivalence for soft $\pi g\widehat{D}$-normality (`Theorem 3.12`). -/
theorem isSoftlyPiGDHatNormal_tfae :
    List.TFAE [IsSoftlyPiGDHatNormal X,
      ∀ ⦃A B : Set X⦄, IsPiClosed A → IsRegularOpen B → A ⊆ B →
        ∃ U : Set X, IsPiGDHatOpen U ∧ A ⊆ U ∧ piGDHatClosure U ⊆ B,
      ∀ ⦃A B : Set X⦄, IsRegularClosed A → IsPiOpen B → A ⊆ B →
        ∃ U : Set X, IsPiGDHatOpen U ∧ A ⊆ U ∧ piGDHatClosure U ⊆ B,
      ∀ ⦃A B : Set X⦄, IsPiClosed A → IsRegularClosed B → Disjoint A B →
        ∃ U V : Set X, IsPiGDHatOpen U ∧ IsPiGDHatOpen V ∧ A ⊆ U ∧ B ⊆ V ∧
          Disjoint (piGDHatClosure U) (piGDHatClosure V)] := by
  tfae_have 1 → 2 := by
    intro _ A B _ hB hAB
    have hB_both := isPiGDHatOpen_and_isPiGDHatClosed_of_isRegularOpen hB
    exact ⟨B, hB_both.1, hAB, hB_both.2.piGDHatClosure_eq.subset⟩
  tfae_have 2 → 3 := by
    intro _ A B hA _ hAB
    exact ⟨A, isPiGDHatOpen_of_isRegularClosed hA, subset_rfl,
      (isPiGDHatClosed_of_isRegularClosed hA).piGDHatClosure_eq.subset.trans hAB⟩
  tfae_have 3 → 4 := by
    intro _ A B _ hB hAB
    have hBc_ro : IsRegularOpen Bᶜ := isRegularClosed_iff_isRegularOpen_compl.mp hB
    have hBc_both := isPiGDHatOpen_and_isPiGDHatClosed_of_isRegularOpen hBc_ro
    refine ⟨Bᶜ, B, hBc_both.1, isPiGDHatOpen_of_isRegularClosed hB,
      hAB.subset_compl_right, subset_rfl, ?_⟩
    rw [hBc_both.2.piGDHatClosure_eq, (isPiGDHatClosed_of_isRegularClosed hB).piGDHatClosure_eq]
    exact disjoint_compl_left
  tfae_have 4 → 1 := by
    intro _
    infer_instance
  tfae_finish

/-- Three-way equivalence for soft $\pi g\widehat{D}$-normality (`Theorem 3.13`), with disjoint
covering closed shrinkings in the second condition. -/
theorem isSoftlyPiGDHatNormal_three_tfae :
    List.TFAE [IsSoftlyPiGDHatNormal X,
      ∀ ⦃U V : Set X⦄, IsPiOpen U → IsRegularOpen V → U ∪ V = Set.univ →
        ∃ G H : Set X, IsPiGDHatClosed G ∧ IsPiGDHatClosed H ∧
          Disjoint G H ∧ G ⊆ U ∧ H ⊆ V ∧ G ∪ H = Set.univ,
      ∀ ⦃A B : Set X⦄, IsPiClosed A → IsRegularOpen B → A ⊆ B →
        ∃ V : Set X, IsPiGDHatOpen V ∧ A ⊆ V ∧ piGDHatClosure V ⊆ B] := by
  tfae_have 1 → 2 := by
    intro _ U V _ hV hUV
    have hVc : IsRegularClosed Vᶜ :=
      isRegularClosed_iff_isRegularOpen_compl.mpr (by simpa using hV)
    have hV_both := isPiGDHatOpen_and_isPiGDHatClosed_of_isRegularOpen hV
    refine ⟨Vᶜ, V, isPiGDHatClosed_of_isRegularClosed hVc, hV_both.2,
      disjoint_compl_left, fun x hxV ↦ by_contra fun hxU ↦ hxV (by
        have hxUV : x ∈ U ∪ V := hUV ▸ trivial
        exact hxUV.resolve_left hxU),
      subset_rfl, compl_union_self V⟩
  tfae_have 2 → 3 := by
    intro _ A B _ hB hAB
    have hB_both := isPiGDHatOpen_and_isPiGDHatClosed_of_isRegularOpen hB
    exact ⟨B, hB_both.1, hAB, hB_both.2.piGDHatClosure_eq.subset⟩
  tfae_have 3 → 1 := by
    intro _
    infer_instance
  tfae_finish

end Characterizations

/-! ### Urysohn-type sufficiency, continuous open preimages, invariance, and heredity -/

section InvarianceAndHeredity

/-- Preimages of regular closed sets under continuous open maps are regular closed. -/
theorem isRegularClosed_preimage_of_isOpenMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf_open : IsOpenMap f) (hf_cont : Continuous f)
    {B : Set Y} (hB : IsRegularClosed B) : IsRegularClosed (f ⁻¹' B) := by
  rw [isRegularClosed_iff_isRegularOpen_compl, ← preimage_compl]
  exact (isRegularClosed_iff_isRegularOpen_compl.mp hB).preimage hf_open hf_cont

/-- Preimages of $\pi$-open sets under continuous open maps are $\pi$-open. -/
theorem isPiOpen_preimage_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf_open : IsOpenMap f) (hf_cont : Continuous f)
    {U : Set Y} (hU : IsPiOpen U) : IsPiOpen (f ⁻¹' U) := by
  classical
  obtain ⟨S, hS, rfl⟩ := isPiOpen_iff.mp hU
  refine isPiOpen_iff.mpr ⟨S.image (fun W ↦ f ⁻¹' W), fun V hV ↦ ?_, ?_⟩
  · obtain ⟨W, hWS, rfl⟩ := Finset.mem_image.mp hV
    exact (hS W hWS).preimage hf_open hf_cont
  · ext x
    simp

/-- Preimages of $\pi$-closed sets under continuous open maps are $\pi$-closed. -/
theorem isPiClosed_preimage_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf_open : IsOpenMap f) (hf_cont : Continuous f)
    {A : Set Y} (hA : IsPiClosed A) : IsPiClosed (f ⁻¹' A) := by
  rw [isPiClosed_iff, ← preimage_compl]
  exact isPiOpen_preimage_of_isOpenMap hf_open hf_cont (isPiClosed_iff.mp hA)

/-- Urysohn separation of disjoint $(\pi\text{-closed}, \text{regular closed})$ pairs implies soft
normality (`Theorem 3.14` sufficiency). -/
theorem isSoftlyNormal_of_continuousUrysohnPiRegular {X : Type*} [TopologicalSpace X]
    (hX : ContinuousUrysohnPiRegular X) : IsSoftlyNormal X where
  separated A B hA hB hAB := by
    obtain ⟨f, hfA, hfB⟩ := ((continuousUrysohnPiRegular_iff X).mp hX) hA hB hAB
    let U : Set X := (fun x ↦ (f x : ℝ)) ⁻¹' Set.Iio (1 / 2 : ℝ)
    let V : Set X := (fun x ↦ (f x : ℝ)) ⁻¹' Set.Ioi (1 / 2 : ℝ)
    have hf_cont : Continuous (fun x ↦ (f x : ℝ)) := continuous_subtype_val.comp f.continuous
    refine ⟨U, V, isOpen_Iio.preimage hf_cont, isOpen_Ioi.preimage hf_cont,
      fun x hx ↦ ?_, fun x hx ↦ ?_,
      Set.disjoint_left.mpr fun x hxU hxV ↦ absurd (lt_trans hxU hxV) (lt_irrefl _)⟩
    · simp only [U, mem_preimage, mem_Iio, hfA x hx]; norm_num
    · simp only [V, mem_preimage, mem_Ioi, hfB x hx]; norm_num

/-- Urysohn separation of disjoint $(\pi\text{-closed}, \text{regular closed})$ pairs implies soft
$\pi g\widehat{D}$-normality (`Theorem 3.14` sufficiency). -/
theorem isSoftlyPiGDHatNormal_of_continuousUrysohnPiRegular {X : Type*} [TopologicalSpace X]
    (hX : ContinuousUrysohnPiRegular X) : IsSoftlyPiGDHatNormal X :=
  (isSoftlyNormal_of_continuousUrysohnPiRegular hX).isSoftlyPiGDHatNormal

/-- Every normal space satisfies `ContinuousUrysohnPiRegular`. -/
theorem continuousUrysohnPiRegular_of_normalSpace {X : Type*} [TopologicalSpace X]
    [NormalSpace X] : ContinuousUrysohnPiRegular X := by
  rw [continuousUrysohnPiRegular_iff]
  intro A B hA hB hAB
  obtain ⟨f, hfA, hfB, hIcc⟩ := exists_continuous_zero_one_of_isClosed hA.isClosed hB.isClosed hAB
  refine ⟨⟨fun x ↦ ⟨f x, hIcc x⟩, f.continuous.subtype_mk hIcc⟩, ?_, ?_⟩
  · intro x hx
    exact hfA hx
  · intro x hx
    exact hfB hx

/-- Symmetric Urysohn characterization (`Theorem 3.14` sufficiency):
`ContinuousUrysohnPiRegular X` is equivalent to separating any disjoint closed sets `A, B`
where one is $\pi$-closed and the other is regular closed by a continuous function to `[0, 1]`. -/
theorem continuousUrysohnPiRegular_symm_iff {X : Type*} [TopologicalSpace X] :
    ContinuousUrysohnPiRegular X ↔
      ∀ ⦃A B : Set X⦄, IsClosed A → IsClosed B →
        ((IsPiClosed A ∧ IsRegularClosed B) ∨ (IsRegularClosed A ∧ IsPiClosed B)) →
        Disjoint A B →
        ∃ f : C(X, Set.Icc (0 : ℝ) 1),
          (∀ x ∈ A, (f x : ℝ) = 0) ∧ (∀ x ∈ B, (f x : ℝ) = 1) := by
  constructor
  · intro hX A B _ _ hAB hdisj
    rcases hAB with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact (continuousUrysohnPiRegular_iff X).mp hX hA hB hdisj
    · obtain ⟨g, hgB, hgA⟩ := (continuousUrysohnPiRegular_iff X).mp hX hB hA hdisj.symm
      have hIcc : ∀ x : X, 1 - (g x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
        ⟨sub_nonneg.mpr (g x).2.2, sub_le_self 1 (g x).2.1⟩
      refine ⟨⟨fun x ↦ ⟨1 - (g x : ℝ), hIcc x⟩,
        (continuous_const.sub (continuous_subtype_val.comp g.continuous)).subtype_mk hIcc⟩,
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · simp [hgA x hx]
      · simp [hgB x hx]
  · intro h
    rw [continuousUrysohnPiRegular_iff]
    intro A B hA hB hdisj
    exact h hA.isClosed hB.isClosed (Or.inl ⟨hA, hB⟩) hdisj

/-- If `X` is softly $\pi g\widehat{D}$-normal and `f : X → Y` is an injective open continuous
map, then `Set.range f` is softly $\pi g\widehat{D}$-normal (`Theorem 3.15`). -/
theorem isSoftlyPiGDHatNormal_range_of_isOpenMap_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsSoftlyPiGDHatNormal X) {f : X → Y} (hf_open : IsOpenMap f)
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsSoftlyPiGDHatNormal (Set.range f) where
  separated A B hA hB hAB := by
    let e0 : X ≃ Set.range f := Equiv.ofInjective f hf_inj
    have he_inv : Continuous e0.symm := continuous_def.mpr fun U hU ↦ by
      have heq : e0.symm ⁻¹' U = (Subtype.val : Set.range f → Y) ⁻¹' (f '' U) := by
        ext ⟨y, x, rfl⟩
        simp [e0, hf_inj.eq_iff]
      rw [heq]
      exact (hf_open U hU).preimage continuous_subtype_val
    let e : X ≃ₜ Set.range f :=
      { toEquiv := e0
        continuous_toFun := hf_cont.subtype_mk _
        continuous_invFun := he_inv }
    have hAe : IsPiClosed (e ⁻¹' A) := (isPiClosed_preimage_iff e).mpr hA
    have hBe : IsRegularClosed (e ⁻¹' B) := (isRegularClosed_preimage_iff e).mpr hB
    have hABe : Disjoint (e ⁻¹' A) (e ⁻¹' B) := hAB.preimage e
    obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := hX.separated hAe hBe hABe
    refine ⟨e '' U, e '' V, (isPiGDHatOpen_image_iff e).mpr hUo,
      (isPiGDHatOpen_image_iff e).mpr hVo, ?_, ?_, (Set.disjoint_image_iff e.injective).mpr hUV⟩
    · intro y hy
      exact ⟨e.symm y, hAU (by simpa using hy), by simp⟩
    · intro y hy
      exact ⟨e.symm y, hBV (by simpa using hy), by simp⟩

/-- Soft $\pi g\widehat{D}$-normality is invariant under homeomorphisms (`Corollary 3.16`). -/
theorem isSoftlyPiGDHatNormal_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsSoftlyPiGDHatNormal X ↔ IsSoftlyPiGDHatNormal Y := by
  constructor
  · intro hX
    exact ⟨fun A B hA hB hAB ↦ by
      obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ :=
        hX.separated ((isPiClosed_preimage_iff e).mpr hA)
          ((isRegularClosed_preimage_iff e).mpr hB) (hAB.preimage e)
      refine ⟨e '' U, e '' V, (isPiGDHatOpen_image_iff e).mpr hUo,
        (isPiGDHatOpen_image_iff e).mpr hVo, ?_, ?_, (Set.disjoint_image_iff e.injective).mpr hUV⟩
      · intro y hy
        exact ⟨e.symm y, hAU (by simpa using hy), by simp⟩
      · intro y hy
        exact ⟨e.symm y, hBV (by simpa using hy), by simp⟩⟩
  · intro hY
    exact ⟨fun A B hA hB hAB ↦ by
      obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ :=
        hY.separated ((isPiClosed_image_iff e).mpr hA)
          ((isRegularClosed_image_iff e).mpr hB) ((Set.disjoint_image_iff e.injective).mpr hAB)
      refine ⟨e ⁻¹' U, e ⁻¹' V, (isPiGDHatOpen_preimage_iff e).mpr hUo,
        (isPiGDHatOpen_preimage_iff e).mpr hVo, ?_, ?_, hUV.preimage e⟩
      · intro x hx
        exact hAU ⟨x, hx, rfl⟩
      · intro x hx
        exact hBV ⟨x, hx, rfl⟩⟩

/-- Every subspace `M` of a topological space `X` (in particular, every regular closed subspace
`IsRegularClosed M`) is softly $\pi g\widehat{D}$-normal (`Theorem 3.18`). -/
theorem isSoftlyPiGDHatNormal_closedDomain_subtype {X : Type*} [TopologicalSpace X]
    (M : Set X) : IsSoftlyPiGDHatNormal M :=
  inferInstance

end InvarianceAndHeredity

/-! ### Separation theorem (`Theorem 3.21`) -/

section SeparationTheorem

/-- Every $\pi g\widehat{D}$-$T_1$ space is $\pi g\widehat{D}$-$T_2$. -/
theorem isPiGDHatT2_of_isPiGDHatT1 {X : Type*} [TopologicalSpace X] (hX : IsPiGDHatT1 X) :
    IsPiGDHatT2 X where
  separated x y hxy := by
    have hxc : IsPiGDHatOpen ({x}ᶜ : Set X) := by
      rw [isPiGDHatOpen_iff, compl_compl]
      exact hX.piGDHatClosed_singleton x
    by_cases hxo : IsOpen ({x} : Set X)
    · exact ⟨{x}, {x}ᶜ, isPiGDHatOpen_of_isOpen hxo, hxc, rfl, hxy.symm, disjoint_compl_right⟩
    · by_cases hxpi : IsPiClosed ({x} : Set X)
      · rw [isPiClosed_iff] at hxpi
        obtain ⟨S, hS, hSc⟩ := isPiOpen_iff.mp hxpi
        have hyc : y ∈ ⋃ U ∈ S, U := by
          rw [hSc]
          exact hxy.symm
        obtain ⟨U, hUS, hyU⟩ := mem_iUnion₂.mp hyc
        have hUreg : IsRegularOpen U := hS U hUS
        have hUsub : U ⊆ ({x}ᶜ : Set X) := fun z hz ↦ hSc ▸ mem_iUnion₂.mpr ⟨U, hUS, hz⟩
        have hxU : x ∉ U := fun hxmem ↦ hUsub hxmem rfl
        by_cases hxcl : x ∈ closure U
        · have hxcl2 : x ∈ closure ((closure U)ᶜ) := by
            by_contra hxn
            have hxint : x ∈ interior (closure U) := by
              rw [← compl_compl (interior (closure U)), ← closure_compl]
              exact hxn
            rw [hUreg.interior_closure] at hxint
            exact hxU hxint
          let V : Set X := insert x (closure U)ᶜ
          have hVsemi : IsSemiOpen V := by
            rw [isSemiOpen_iff]
            have hsub : (closure U)ᶜ ⊆ interior V :=
              interior_maximal (subset_insert x _) isClosed_closure.isOpen_compl
            rintro z (rfl | hz)
            · exact closure_mono hsub hxcl2
            · exact closure_mono hsub (subset_closure hz)
          have hdisj : Disjoint V U := by
            rw [Set.disjoint_left]
            rintro z (rfl | hz) hzU
            · exact hxU hzU
            · exact hz (subset_closure hzU)
          exact ⟨V, U, isPiGDHatOpen_of_isBetaOpen (isBetaOpen_of_isSemiOpen hVsemi),
            isPiGDHatOpen_of_isOpen hUreg.isOpen, Or.inl rfl, hyU, hdisj⟩
        · exact ⟨(closure U)ᶜ, U, isPiGDHatOpen_of_isOpen isClosed_closure.isOpen_compl,
            isPiGDHatOpen_of_isOpen hUreg.isOpen, hxcl, hyU,
            Set.disjoint_left.mpr fun z hzc hzU ↦ hzc (subset_closure hzU)⟩
      · have hxo_gd : IsPiGDHatOpen ({x} : Set X) := by
          rw [isPiGDHatOpen_iff, isPiGDHatClosed_iff]
          intro U _ hsub
          have hUuniv : U = Set.univ := by
            ext z
            simp only [mem_univ, iff_true]
            by_cases hzx : z = x
            · subst hzx
              by_contra hxn
              have hUc : U = ({z}ᶜ : Set X) :=
                Subset.antisymm (fun w hw hwz ↦ hxn (hwz ▸ hw)) hsub
              exact hxpi (by rwa [isPiClosed_iff, ← hUc])
            · exact hsub hzx
          rw [hUuniv]
          exact subset_univ _
        exact ⟨{x}, {x}ᶜ, hxo_gd, hxc, rfl, hxy.symm, disjoint_compl_right⟩

/-- Every $\pi g\widehat{D}$-$T_3$ space is $\pi g\widehat{D}$-$T_2$ (`Theorem 3.21`). -/
theorem isPiGDHatT2_of_isPiGDHatT3 {X : Type*} [TopologicalSpace X] (hX : IsPiGDHatT3 X) :
    IsPiGDHatT2 X :=
  isPiGDHatT2_of_isPiGDHatT1 hX.toIsPiGDHatT1

end SeparationTheorem

end Papers.arxiv_2506_08431
