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

public import Papers.arxiv_2506_08431.Defs

/-!
# Generalized Closed Sets and $\pi g\widehat{D}$-Closed Subsets (`arXiv:2506.08431v1`, Section 2)

Formalization of the Section 2 subset hierarchies, closure and interior APIs, homeomorphism
transport, and inclusion theorems (Remark 2.6, Propositions 2.9 and 2.12, and $g\alpha$-closed
implications) from Neeraj Kumar Tomar, Fahed Zulfeqarr, and M. C. Sharma,
*Softly $\pi g\widehat{D}$-Normal Spaces* (`arXiv:2506.08431v1`), built on
`Papers.«arxiv-2506.08431».Defs` and canonical `PaperLib.Topology.GeneralizedOpen.*` carriers.

Homeomorphism transport includes `isPreclosed_preimage_iff`, `isSemiClosed_preimage_iff`,
`isAlphaClosed_preimage_iff`, `isBetaClosed_preimage_iff`, and `isWOpen_preimage_iff`.

All declarations live strictly in `namespace Papers.arxiv_2506_08431` and rely only on standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2506_08431

open Set TopologicalSpace

/-! ### Private auxiliary helpers -/

section Helpers

private lemma compl_sInter_subset_of_mono {X : Type*} (F : Set (Set X))
    (op : Set X → Set X) (hop : Monotone op) (hF : ∀ S ∈ F, Sᶜ ⊆ op Sᶜ) :
    (⋂₀ F)ᶜ ⊆ op (⋂₀ F)ᶜ := by
  intro x hx
  rw [mem_compl_iff, mem_sInter] at hx
  push Not at hx
  obtain ⟨S, hSF, hxS⟩ := hx
  exact hop (compl_subset_compl.mpr (sInter_subset_of_mem hSF)) (hF S hSF hxS)

private lemma sInter_eq_self_of_mem {X : Type*} (P : Set X → Prop) {A : Set X} (hA : P A) :
    ⋂₀ {F : Set X | P F ∧ A ⊆ F} = A :=
  Subset.antisymm (sInter_subset_of_mem (t := A) ⟨hA, subset_rfl⟩) (subset_sInter fun _ hF ↦ hF.2)

private lemma closure_op_preimage_helper {X Y : Type*} (e : X ≃ Y)
    (PX : Set X → Prop) (PY : Set Y → Prop)
    (hP : ∀ F : Set Y, PX (e ⁻¹' F) ↔ PY F) (A : Set Y) :
    ⋂₀ {F : Set X | PX F ∧ e ⁻¹' A ⊆ F} = e ⁻¹' ⋂₀ {F : Set Y | PY F ∧ A ⊆ F} := by
  ext x
  simp only [mem_sInter, mem_ofPred_eq, mem_preimage]
  refine ⟨fun hx F hF ↦ hx (e ⁻¹' F) ⟨(hP F).mpr hF.1, preimage_mono hF.2⟩, fun hx G hG ↦ ?_⟩
  have heq : e ⁻¹' (e.symm ⁻¹' G) = G := by ext z; simp
  have hx' := hx (e.symm ⁻¹' G)
    ⟨(hP _).mp (by rw [heq]; exact hG.1), fun y hy ↦ hG.2 (by simpa using hy)⟩
  simpa using hx'

private lemma homeomorph_pred_preimage_helper {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (PX : Set X → Prop) (PY : Set Y → Prop) (UX : Set X → Prop) (UY : Set Y → Prop)
    (opX : Set X → Set X) (opY : Set Y → Set Y)
    (hU : ∀ U : Set Y, UX (e ⁻¹' U) ↔ UY U) (hop : ∀ A : Set Y, opX (e ⁻¹' A) = e ⁻¹' opY A)
    (hPX : ∀ A : Set X, PX A ↔ ∀ U : Set X, UX U → A ⊆ U → opX A ⊆ U)
    (hPY : ∀ A : Set Y, PY A ↔ ∀ U : Set Y, UY U → A ⊆ U → opY A ⊆ U) {A : Set Y} :
    PX (e ⁻¹' A) ↔ PY A := by
  rw [hPX, hPY]
  refine ⟨fun h U hUY hAU ↦ ?_, fun h U hUX hAU ↦ ?_⟩
  · have hsub := h (e ⁻¹' U) ((hU U).mpr hUY) (preimage_mono hAU)
    rw [hop] at hsub
    intro y hy
    simpa using hsub (a := e.symm y) (by simpa using hy)
  · have heq : e ⁻¹' (e.symm ⁻¹' U) = U := by ext z; simp
    have hsub := h (e.symm ⁻¹' U) ((hU _).mp (by rwa [heq])) (fun y hy ↦ hAU (by simpa using hy))
    rw [hop]
    intro x hx
    simpa using hsub hx

private lemma homeomorph_basic_preimage_helper {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (opX : Set X → Set X) (opY : Set Y → Set Y) (hop : ∀ A : Set Y, opX (e ⁻¹' A) = e ⁻¹' opY A)
    {A : Set Y} : (e ⁻¹' A ⊆ opX (e ⁻¹' A)) ↔ (A ⊆ opY A) := by
  rw [hop]
  exact ⟨fun h y hy ↦ by simpa using h (a := e.symm y) (by simpa using hy), fun h _ hx ↦ h hx⟩

end Helpers

/-! ### Complement and bridge lemmas for canonical carriers -/

section CanonicalBridges

variable {X : Type*} [TopologicalSpace X]

/-- A subset $A \subseteq X$ is regular closed if and only if $A^c$ is regular open. -/
theorem isRegularClosed_iff_isRegularOpen_compl {A : Set X} :
    IsRegularClosed A ↔ IsRegularOpen Aᶜ := by
  rw [isRegularClosed_iff, isRegularOpen_iff, closure_compl, interior_compl]
  exact ⟨fun h ↦ by rw [h], fun h ↦ compl_injective h⟩

/-- Every regular closed set is semi-open. -/
theorem isSemiOpen_of_isRegularClosed {A : Set X} (hA : IsRegularClosed A) : IsSemiOpen A :=
  hA.symm.subset

/-- Every regular open set is semi-closed. -/
theorem isSemiClosed_of_isRegularOpen {A : Set X} (hA : IsRegularOpen A) : IsSemiClosed A :=
  isSemiOpen_of_isRegularClosed (isRegularClosed_iff_isRegularOpen_compl.mpr (by simpa using hA))

/-- Every $\alpha$-open set is preopen. -/
theorem isPreopen_of_isAlphaOpen {A : Set X} (hA : IsAlphaOpen A) : IsPreopen A :=
  hA.trans (interior_mono (closure_mono interior_subset))

/-- Every $\alpha$-closed set is preclosed. -/
theorem isPreclosed_of_isAlphaClosed {A : Set X} (hA : IsAlphaClosed A) : IsPreclosed A :=
  isPreopen_of_isAlphaOpen hA

/-- Every semi-open set is $\beta$-open (semi-preopen). -/
theorem isBetaOpen_of_isSemiOpen {A : Set X} (hA : IsSemiOpen A) : IsBetaOpen A :=
  hA.trans (closure_mono (interior_mono subset_closure))

/-- Every semi-closed set is $\beta$-closed (semi-preclosed). -/
theorem isBetaClosed_of_isSemiClosed {A : Set X} (hA : IsSemiClosed A) : IsBetaClosed A :=
  isBetaOpen_of_isSemiOpen hA

/-- Every $\alpha$-open set is $\beta$-open (semi-preopen). -/
theorem isBetaOpen_of_isAlphaOpen {A : Set X} (hA : IsAlphaOpen A) : IsBetaOpen A :=
  (isPreopen_of_isAlphaOpen hA).isBetaOpen

/-- Every $\alpha$-closed set is $\beta$-closed (semi-preclosed). -/
theorem isBetaClosed_of_isAlphaClosed {A : Set X} (hA : IsAlphaClosed A) : IsBetaClosed A :=
  isBetaOpen_of_isAlphaOpen hA

/-- A subset $A \subseteq X$ is $\alpha$-closed iff
$\overline{\mathrm{int}(\overline{A})} \subseteq A$. -/
lemma isAlphaClosed_iff_closure_interior_closure_subset {A : Set X} :
    IsAlphaClosed A ↔ closure (interior (closure A)) ⊆ A := by
  rw [isAlphaClosed_iff, isAlphaOpen_iff, interior_compl, closure_compl, interior_compl,
    compl_subset_compl]

/-- Arbitrary intersections of $\alpha$-closed sets are $\alpha$-closed. -/
theorem isAlphaClosed_sInter {F : Set (Set X)} (hF : ∀ S ∈ F, IsAlphaClosed S) :
    IsAlphaClosed (⋂₀ F) :=
  compl_sInter_subset_of_mono F (fun S ↦ interior (closure (interior S)))
    (fun _ _ h ↦ interior_mono (closure_mono (interior_mono h))) hF

/-- `A` is contained in its $\alpha$-closure. -/
lemma subset_alphaClosure (A : Set X) : A ⊆ alphaClosure A := by
  rw [alphaClosure_def]; exact subset_sInter fun _ hF ↦ hF.2

/-- `alphaClosure` is monotone. -/
lemma alphaClosure_mono : Monotone (alphaClosure (X := X)) := fun _ _ h ↦ by
  rw [alphaClosure_def, alphaClosure_def]
  exact sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- `alphaClosure A` is $\alpha$-closed. -/
lemma isAlphaClosed_alphaClosure (A : Set X) : IsAlphaClosed (alphaClosure A) := by
  rw [alphaClosure_def]; exact isAlphaClosed_sInter fun _ hF ↦ hF.1

/-- A set is $\alpha$-closed if and only if it equals its $\alpha$-closure. -/
lemma isAlphaClosed_iff_alphaClosure_eq {A : Set X} : IsAlphaClosed A ↔ alphaClosure A = A :=
  ⟨fun hA ↦ by rw [alphaClosure_def]; exact sInter_eq_self_of_mem IsAlphaClosed hA,
    fun h ↦ h ▸ isAlphaClosed_alphaClosure A⟩

/-- The $\alpha$-closure of `A` is contained in the closure of `A`. -/
lemma alphaClosure_subset_closure (A : Set X) : alphaClosure A ⊆ closure A := by
  rw [alphaClosure_def]
  exact sInter_subset_of_mem ⟨isClosed_closure.isAlphaClosed, subset_closure⟩

/-- The preclosure of `A` is contained in the $\alpha$-closure of `A`. -/
lemma preClosure_subset_alphaClosure (A : Set X) : preClosure A ⊆ alphaClosure A := by
  rw [preClosure_def, alphaClosure_def]
  exact sInter_subset_sInter fun _ hF ↦ ⟨isPreclosed_of_isAlphaClosed hF.1, hF.2⟩

/-- The $\beta$-closure of `A` is contained in the semi-closure of `A`. -/
lemma betaClosure_subset_semiClosure (A : Set X) : betaClosure A ⊆ semiClosure A := by
  rw [betaClosure_def, semiClosure_def]
  exact sInter_subset_sInter fun _ hF ↦ ⟨isBetaClosed_of_isSemiClosed hF.1, hF.2⟩

/-- The semi-closure of `A` is contained in the closure of `A`. -/
lemma semiClosure_subset_closure (A : Set X) : semiClosure A ⊆ closure A :=
  semiClosure_minimal subset_closure isClosed_closure.isSemiClosed

end CanonicalBridges

/-! ### $\pi$-open and $\pi$-closed sets API -/

section PiOpenClosed

variable {X : Type*} [TopologicalSpace X]

/-- Every regular open set is $\pi$-open. -/
theorem isPiOpen_of_isRegularOpen {A : Set X} (hA : IsRegularOpen A) : IsPiOpen A :=
  isPiOpen_iff.mpr ⟨{A}, fun _ hU ↦ (Finset.mem_singleton.mp hU) ▸ hA, by simp⟩

/-- Every $\pi$-open set is open. -/
theorem IsPiOpen.isOpen {A : Set X} (hA : IsPiOpen A) : IsOpen A := by
  obtain ⟨S, hS, rfl⟩ := isPiOpen_iff.mp hA
  exact isOpen_biUnion fun U hU ↦ (hS U hU).isOpen

/-- Every regular closed set is $\pi$-closed. -/
theorem isPiClosed_of_isRegularClosed {A : Set X} (hA : IsRegularClosed A) : IsPiClosed A :=
  isPiClosed_iff.mpr (isPiOpen_of_isRegularOpen (isRegularClosed_iff_isRegularOpen_compl.mp hA))

/-- Every $\pi$-closed set is closed. -/
theorem IsPiClosed.isClosed {A : Set X} (hA : IsPiClosed A) : IsClosed A :=
  isOpen_compl_iff.mp (isPiClosed_iff.mp hA).isOpen

/-- The empty set is $\pi$-open. -/
theorem isPiOpen_empty : IsPiOpen (∅ : Set X) :=
  isPiOpen_iff.mpr ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩

/-- The whole space `Set.univ` is $\pi$-open. -/
theorem isPiOpen_univ : IsPiOpen (Set.univ : Set X) :=
  isPiOpen_of_isRegularOpen isRegularOpen_univ

/-- The union of two $\pi$-open sets is $\pi$-open. -/
theorem IsPiOpen.union {A B : Set X} (hA : IsPiOpen A) (hB : IsPiOpen B) : IsPiOpen (A ∪ B) := by
  classical
  obtain ⟨S, hS, rfl⟩ := isPiOpen_iff.mp hA
  obtain ⟨T, hT, rfl⟩ := isPiOpen_iff.mp hB
  refine isPiOpen_iff.mpr ⟨S ∪ T, fun U hU ↦ ?_, by ext x; simp [or_and_right, exists_or]⟩
  exact (Finset.mem_union.mp hU).elim (hS U) (hT U)

/-- The intersection of two $\pi$-closed sets is $\pi$-closed. -/
theorem IsPiClosed.inter {A B : Set X} (hA : IsPiClosed A) (hB : IsPiClosed B) :
    IsPiClosed (A ∩ B) := by
  rw [isPiClosed_iff, compl_inter]
  exact (isPiClosed_iff.mp hA).union (isPiClosed_iff.mp hB)

/-- The empty set is $\pi$-closed. -/
theorem isPiClosed_empty : IsPiClosed (∅ : Set X) := by
  rw [isPiClosed_iff, compl_empty]; exact isPiOpen_univ

/-- The whole space `Set.univ` is $\pi$-closed. -/
theorem isPiClosed_univ : IsPiClosed (Set.univ : Set X) := by
  rw [isPiClosed_iff, compl_univ]; exact isPiOpen_empty

/-- A subset $A$ is $\pi$-closed iff it is a finite intersection of regular closed sets. -/
theorem isPiClosed_iff_exists_finset_isRegularClosed {A : Set X} :
    IsPiClosed A ↔ ∃ S : Finset (Set X), (∀ F ∈ S, IsRegularClosed F) ∧ ⋂ F ∈ S, F = A := by
  classical
  rw [isPiClosed_iff, isPiOpen_iff]
  constructor
  · rintro ⟨T, hT, hTA⟩
    refine ⟨T.image compl, fun F hF ↦ ?_, ?_⟩
    · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hF
      exact isRegularClosed_iff_isRegularOpen_compl.mpr (by simpa using hT U hU)
    · apply compl_injective
      rw [← hTA, compl_iInter₂]
      ext x
      simp only [mem_iUnion, Finset.mem_image, mem_compl_iff]
      exact ⟨by rintro ⟨_, ⟨F, hFT, rfl⟩, hx⟩; exact ⟨F, hFT, by simpa using hx⟩,
        by rintro ⟨F, hFT, hx⟩; exact ⟨Fᶜ, ⟨F, hFT, rfl⟩, by simpa using hx⟩⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.image compl, fun U hU ↦ ?_, by ext x; simp⟩
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hU
    exact isRegularClosed_iff_isRegularOpen_compl.mp (hS F hF)

end PiOpenClosed

/-! ### `dHatClosure`, `piGDHatClosure`, and `piGDHatInterior` API -/

section ClosureInteriorAPI

variable {X : Type*} [TopologicalSpace X]

/-- `A` is contained in `dHatClosure A`. -/
lemma subset_dHatClosure (A : Set X) : A ⊆ dHatClosure A := by
  rw [dHatClosure_def]; exact subset_sInter fun _ hF ↦ hF.2

/-- `dHatClosure` is monotone. -/
lemma dHatClosure_mono : Monotone (dHatClosure (X := X)) := fun _ _ h ↦ by
  rw [dHatClosure_def, dHatClosure_def]
  exact sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- If `A` is $\widehat{D}$-closed, then `dHatClosure A = A`. -/
lemma IsDHatClosed.dHatClosure_eq {A : Set X} (hA : IsDHatClosed A) : dHatClosure A = A := by
  rw [dHatClosure_def]; exact sInter_eq_self_of_mem IsDHatClosed hA

/-- If `F` is $\widehat{D}$-closed and `A ⊆ F`, then `dHatClosure A ⊆ F`. -/
lemma dHatClosure_subset_of_isDHatClosed {A F : Set X} (hF : IsDHatClosed F) (hAF : A ⊆ F) :
    dHatClosure A ⊆ F := by
  rw [dHatClosure_def]; exact sInter_subset_of_mem ⟨hF, hAF⟩

/-- Complement duality for `IsPiGDHatClosed` in terms of `IsPiGDHatOpen`. -/
lemma isPiGDHatClosed_iff_isPiGDHatOpen_compl {A : Set X} :
    IsPiGDHatClosed A ↔ IsPiGDHatOpen Aᶜ := by
  rw [isPiGDHatOpen_iff, compl_compl]

/-- `A` is contained in `piGDHatClosure A`. -/
lemma subset_piGDHatClosure (A : Set X) : A ⊆ piGDHatClosure A := by
  rw [piGDHatClosure_def]; exact subset_sInter fun _ hF ↦ hF.2

/-- `piGDHatClosure` is monotone. -/
lemma piGDHatClosure_mono : Monotone (piGDHatClosure (X := X)) := fun _ _ h ↦ by
  rw [piGDHatClosure_def, piGDHatClosure_def]
  exact sInter_subset_sInter fun _ hF ↦ ⟨hF.1, h.trans hF.2⟩

/-- If `F` is $\pi g\widehat{D}$-closed and `A ⊆ F`, then `piGDHatClosure A ⊆ F`. -/
lemma piGDHatClosure_subset_of_isPiGDHatClosed {A F : Set X}
    (hF : IsPiGDHatClosed F) (hAF : A ⊆ F) : piGDHatClosure A ⊆ F := by
  rw [piGDHatClosure_def]; exact sInter_subset_of_mem ⟨hF, hAF⟩

/-- If `A` is $\pi g\widehat{D}$-closed, then `piGDHatClosure A = A`. -/
lemma IsPiGDHatClosed.piGDHatClosure_eq {A : Set X} (hA : IsPiGDHatClosed A) :
    piGDHatClosure A = A :=
  (piGDHatClosure_subset_of_isPiGDHatClosed hA subset_rfl).antisymm (subset_piGDHatClosure A)

/-- `piGDHatInterior A` is contained in `A`. -/
lemma piGDHatInterior_subset (A : Set X) : piGDHatInterior A ⊆ A := by
  rw [piGDHatInterior_def]; exact sUnion_subset fun _ hU ↦ hU.2

/-- `piGDHatInterior` is monotone. -/
lemma piGDHatInterior_mono : Monotone (piGDHatInterior (X := X)) := fun _ _ h ↦ by
  rw [piGDHatInterior_def, piGDHatInterior_def]
  exact sUnion_subset_sUnion fun _ hU ↦ ⟨hU.1, hU.2.trans h⟩

/-- If `U` is $\pi g\widehat{D}$-open and `U ⊆ A`, then `U ⊆ piGDHatInterior A`. -/
lemma subset_piGDHatInterior_of_isPiGDHatOpen {U A : Set X}
    (hU : IsPiGDHatOpen U) (hUA : U ⊆ A) : U ⊆ piGDHatInterior A := by
  rw [piGDHatInterior_def]; exact subset_sUnion_of_mem ⟨hU, hUA⟩

/-- If `A` is $\pi g\widehat{D}$-open, then `piGDHatInterior A = A`. -/
lemma IsPiGDHatOpen.piGDHatInterior_eq {A : Set X} (hA : IsPiGDHatOpen A) :
    piGDHatInterior A = A :=
  (piGDHatInterior_subset A).antisymm (subset_piGDHatInterior_of_isPiGDHatOpen hA subset_rfl)

/-- Complement duality between `piGDHatInterior` and `piGDHatClosure`. -/
lemma piGDHatInterior_compl (A : Set X) : piGDHatInterior Aᶜ = (piGDHatClosure A)ᶜ := by
  ext x
  simp only [piGDHatInterior_def, piGDHatClosure_def, mem_sUnion, mem_compl_iff, mem_sInter,
    mem_ofPred_eq, not_forall]
  refine ⟨by rintro ⟨U, ⟨hU, hUA⟩, hxU⟩; exact ⟨Uᶜ, ⟨isPiGDHatOpen_iff.mp hU,
      subset_compl_comm.mp hUA⟩, fun hxUc ↦ hxUc hxU⟩, ?_⟩
  rintro ⟨F, hFA, hxF⟩
  exact ⟨Fᶜ, ⟨by rw [isPiGDHatOpen_iff, compl_compl]; exact hFA.1,
    subset_compl_comm.mp (by simpa using hFA.2)⟩, hxF⟩

/-- Complement duality between `piGDHatClosure` and `piGDHatInterior`. -/
lemma piGDHatClosure_compl (A : Set X) : piGDHatClosure Aᶜ = (piGDHatInterior A)ᶜ := by
  have h := piGDHatInterior_compl Aᶜ
  rw [compl_compl] at h
  exact compl_injective (by rw [compl_compl]; exact h.symm)

/-- If `U` is disjoint from a $\pi g\widehat{D}$-open set `V`, then `piGDHatClosure U ⊆ Vᶜ`. -/
lemma piGDHatClosure_subset_compl_of_disjoint_isPiGDHatOpen {U V : Set X}
    (hV : IsPiGDHatOpen V) (hUV : Disjoint U V) : piGDHatClosure U ⊆ Vᶜ :=
  piGDHatClosure_subset_of_isPiGDHatClosed (isPiGDHatOpen_iff.mp hV) hUV.subset_compl_right

/-- If `U` and `V` are disjoint and `V` is $\pi g\widehat{D}$-open, then `piGDHatClosure U` is
disjoint from `V`. -/
lemma disjoint_piGDHatClosure_of_disjoint_isPiGDHatOpen {U V : Set X}
    (hV : IsPiGDHatOpen V) (hUV : Disjoint U V) : Disjoint (piGDHatClosure U) V :=
  Set.disjoint_iff_inter_eq_empty.mpr <| by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun hxU hxV ↦ piGDHatClosure_subset_compl_of_disjoint_isPiGDHatOpen hV hUV hxU hxV

end ClosureInteriorAPI

/-! ### Homeomorphism transport -/

section HomeomorphTransport

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Preimages under a homeomorphism preserve and reflect preopen sets. -/
theorem isPreopen_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsPreopen (e ⁻¹' A) ↔ IsPreopen A :=
  homeomorph_basic_preimage_helper e (fun s ↦ interior (closure s))
    (fun s ↦ interior (closure s)) fun B ↦ by
      rw [← e.preimage_closure, ← e.preimage_interior]

/-- Preimages under a homeomorphism preserve and reflect preclosed sets. -/
theorem isPreclosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsPreclosed (e ⁻¹' A) ↔ IsPreclosed A := by
  simp only [isPreclosed_iff, ← preimage_compl, isPreopen_preimage_iff]

/-- Preimages under a homeomorphism preserve and reflect semi-open sets. -/
theorem isSemiOpen_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsSemiOpen (e ⁻¹' A) ↔ IsSemiOpen A :=
  homeomorph_basic_preimage_helper e (fun s ↦ closure (interior s))
    (fun s ↦ closure (interior s)) fun B ↦ by
      rw [← e.preimage_interior, ← e.preimage_closure]

/-- Preimages under a homeomorphism preserve and reflect semi-closed sets. -/
theorem isSemiClosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsSemiClosed (e ⁻¹' A) ↔ IsSemiClosed A := by
  simp only [isSemiClosed_iff, ← preimage_compl, isSemiOpen_preimage_iff]

/-- Preimages under a homeomorphism preserve and reflect $\alpha$-open sets. -/
theorem isAlphaOpen_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsAlphaOpen (e ⁻¹' A) ↔ IsAlphaOpen A :=
  homeomorph_basic_preimage_helper e (fun s ↦ interior (closure (interior s)))
    (fun s ↦ interior (closure (interior s))) fun B ↦ by
      rw [← e.preimage_interior, ← e.preimage_closure, ← e.preimage_interior]

/-- Preimages under a homeomorphism preserve and reflect $\alpha$-closed sets. -/
theorem isAlphaClosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsAlphaClosed (e ⁻¹' A) ↔ IsAlphaClosed A := by
  simp only [isAlphaClosed_iff, ← preimage_compl, isAlphaOpen_preimage_iff]

/-- Preimages under a homeomorphism preserve and reflect $\beta$-open sets. -/
theorem isBetaOpen_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsBetaOpen (e ⁻¹' A) ↔ IsBetaOpen A :=
  homeomorph_basic_preimage_helper e (fun s ↦ closure (interior (closure s)))
    (fun s ↦ closure (interior (closure s))) fun B ↦ by
      rw [← e.preimage_closure, ← e.preimage_interior, ← e.preimage_closure]

/-- Preimages under a homeomorphism preserve and reflect $\beta$-closed sets. -/
theorem isBetaClosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsBetaClosed (e ⁻¹' A) ↔ IsBetaClosed A := by
  simp only [isBetaClosed_iff, ← preimage_compl, isBetaOpen_preimage_iff]

private lemma isPiOpen_preimage (e : X ≃ₜ Y) {A : Set Y} (hA : IsPiOpen A) :
    IsPiOpen (e ⁻¹' A) := by
  classical
  obtain ⟨S, hS, rfl⟩ := isPiOpen_iff.mp hA
  refine isPiOpen_iff.mpr ⟨S.image (fun U ↦ e ⁻¹' U), fun V hV ↦ ?_, ?_⟩
  · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hV
    exact e.isRegularOpen_preimage.mpr (hS U hU)
  · ext x
    simp only [mem_iUnion, Finset.mem_image, mem_preimage]
    exact ⟨by rintro ⟨_, ⟨U, hU, rfl⟩, hx⟩; exact ⟨U, hU, hx⟩,
      by rintro ⟨U, hU, hx⟩; exact ⟨e ⁻¹' U, ⟨U, hU, rfl⟩, hx⟩⟩

/-- Preimages under a homeomorphism preserve and reflect $\pi$-open sets. -/
theorem isPiOpen_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsPiOpen (e ⁻¹' A) ↔ IsPiOpen A :=
  ⟨fun h ↦ by simpa [preimage_preimage] using isPiOpen_preimage e.symm h,
    isPiOpen_preimage e⟩

/-- Preimages under a homeomorphism preserve and reflect $\pi$-closed sets. -/
theorem isPiClosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsPiClosed (e ⁻¹' A) ↔ IsPiClosed A := by
  simp only [isPiClosed_iff, ← preimage_compl, isPiOpen_preimage_iff]

/-- Images under a homeomorphism preserve and reflect $\pi$-closed sets. -/
theorem isPiClosed_image_iff (e : X ≃ₜ Y) {A : Set X} :
    IsPiClosed (e '' A) ↔ IsPiClosed A := by
  rw [e.image_eq_preimage_symm]; exact isPiClosed_preimage_iff e.symm

/-- Preimages under a homeomorphism commute with `preClosure`. -/
lemma preClosure_preimage (e : X ≃ₜ Y) (A : Set Y) :
    preClosure (e ⁻¹' A) = e ⁻¹' preClosure A := by
  rw [preClosure_def, preClosure_def]
  exact closure_op_preimage_helper e.toEquiv IsPreclosed IsPreclosed
    (fun _ ↦ isPreclosed_preimage_iff e) A

/-- Preimages under a homeomorphism commute with `betaClosure`. -/
lemma betaClosure_preimage (e : X ≃ₜ Y) (A : Set Y) :
    betaClosure (e ⁻¹' A) = e ⁻¹' betaClosure A := by
  rw [betaClosure_def, betaClosure_def]
  exact closure_op_preimage_helper e.toEquiv IsBetaClosed IsBetaClosed
    (fun _ ↦ isBetaClosed_preimage_iff e) A

/-- Preimages under a homeomorphism preserve and reflect $w$-closed sets. -/
theorem isWClosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsWClosed (e ⁻¹' A) ↔ IsWClosed A :=
  homeomorph_pred_preimage_helper e IsWClosed IsWClosed IsSemiOpen IsSemiOpen closure closure
    (fun _ ↦ isSemiOpen_preimage_iff e) (fun _ ↦ (e.preimage_closure _).symm)
    (fun _ ↦ isWClosed_iff.trans ⟨fun h U hU hA ↦ h U hA hU, fun h U hA hU ↦ h U hU hA⟩)
    (fun _ ↦ isWClosed_iff.trans ⟨fun h U hU hA ↦ h U hA hU, fun h U hA hU ↦ h U hU hA⟩)

/-- Preimages under a homeomorphism preserve and reflect $w$-open sets. -/
theorem isWOpen_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsWOpen (e ⁻¹' A) ↔ IsWOpen A := by
  simp only [isWOpen_iff, ← preimage_compl, isWClosed_preimage_iff]

private lemma isDClosed_preimage (e : X ≃ₜ Y) {A : Set Y} (hA : IsDClosed A) :
    IsDClosed (e ⁻¹' A) := by
  rw [isDClosed_iff] at hA ⊢
  intro U hUX hAU
  have heq : e ⁻¹' (e.symm ⁻¹' U) = U := by ext z; simp
  have hsub := hA (e.symm ⁻¹' U) ((isWOpen_preimage_iff e).mp (by rwa [heq]))
    (fun y hy ↦ hAU (by simpa using hy))
  rw [preClosure_preimage]
  intro x hx
  have hmem : e x ∈ interior (e.symm ⁻¹' U) := hsub hx
  rw [← e.symm.preimage_interior] at hmem
  simpa using hmem

/-- Preimages under a homeomorphism preserve and reflect $D$-closed sets. -/
theorem isDClosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsDClosed (e ⁻¹' A) ↔ IsDClosed A :=
  ⟨fun h ↦ by simpa [preimage_preimage] using isDClosed_preimage e.symm h,
    isDClosed_preimage e⟩

/-- Preimages under a homeomorphism preserve and reflect $D$-open sets. -/
theorem isDOpen_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsDOpen (e ⁻¹' A) ↔ IsDOpen A := by
  simp only [isDOpen_iff, ← preimage_compl, isDClosed_preimage_iff]

/-- Preimages under a homeomorphism preserve and reflect $\widehat{D}$-closed sets. -/
theorem isDHatClosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsDHatClosed (e ⁻¹' A) ↔ IsDHatClosed A :=
  homeomorph_pred_preimage_helper e IsDHatClosed IsDHatClosed IsDOpen IsDOpen
    betaClosure betaClosure (fun _ ↦ isDOpen_preimage_iff e) (betaClosure_preimage e)
    (fun _ ↦ isDHatClosed_iff) (fun _ ↦ isDHatClosed_iff)

/-- Preimages under a homeomorphism commute with `dHatClosure`. -/
lemma dHatClosure_preimage (e : X ≃ₜ Y) (A : Set Y) :
    dHatClosure (e ⁻¹' A) = e ⁻¹' dHatClosure A := by
  rw [dHatClosure_def, dHatClosure_def]
  exact closure_op_preimage_helper e.toEquiv IsDHatClosed IsDHatClosed
    (fun _ ↦ isDHatClosed_preimage_iff e) A

/-- Preimages under a homeomorphism preserve and reflect $g\widehat{D}$-closed sets. -/
theorem isGDHatClosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsGDHatClosed (e ⁻¹' A) ↔ IsGDHatClosed A :=
  homeomorph_pred_preimage_helper e IsGDHatClosed IsGDHatClosed IsOpen IsOpen
    dHatClosure dHatClosure (fun _ ↦ e.isOpen_preimage) (dHatClosure_preimage e)
    (fun _ ↦ isGDHatClosed_iff) (fun _ ↦ isGDHatClosed_iff)

/-- Preimages under a homeomorphism preserve and reflect $\pi g\widehat{D}$-closed sets. -/
theorem isPiGDHatClosed_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsPiGDHatClosed (e ⁻¹' A) ↔ IsPiGDHatClosed A :=
  homeomorph_pred_preimage_helper e IsPiGDHatClosed IsPiGDHatClosed IsPiOpen IsPiOpen
    dHatClosure dHatClosure (fun _ ↦ isPiOpen_preimage_iff e) (dHatClosure_preimage e)
    (fun _ ↦ isPiGDHatClosed_iff) (fun _ ↦ isPiGDHatClosed_iff)

/-- Preimages under a homeomorphism preserve and reflect $\pi g\widehat{D}$-open sets. -/
theorem isPiGDHatOpen_preimage_iff (e : X ≃ₜ Y) {A : Set Y} :
    IsPiGDHatOpen (e ⁻¹' A) ↔ IsPiGDHatOpen A := by
  simp only [isPiGDHatOpen_iff, ← preimage_compl, isPiGDHatClosed_preimage_iff]

/-- Images under a homeomorphism preserve and reflect $\pi g\widehat{D}$-open sets. -/
theorem isPiGDHatOpen_image_iff (e : X ≃ₜ Y) {A : Set X} :
    IsPiGDHatOpen (e '' A) ↔ IsPiGDHatOpen A := by
  rw [e.image_eq_preimage_symm]; exact isPiGDHatOpen_preimage_iff e.symm

/-- Images under a homeomorphism preserve and reflect $\pi g\widehat{D}$-closed sets. -/
theorem isPiGDHatClosed_image_iff (e : X ≃ₜ Y) {A : Set X} :
    IsPiGDHatClosed (e '' A) ↔ IsPiGDHatClosed A := by
  rw [e.image_eq_preimage_symm]; exact isPiGDHatClosed_preimage_iff e.symm

end HomeomorphTransport

/-! ### Inclusion diagram (`Remark 2.6`), Section 2 propositions, and $g\alpha$-closed lattice -/

section Implications

variable {X : Type*} [TopologicalSpace X]

/-- Every closed set is $g$-closed. -/
theorem isGClosed_of_isClosed {A : Set X} (hA : IsClosed A) : IsGClosed A :=
  hA.isGClosed

/-- Every $g$-closed set is $\pi g$-closed. -/
theorem isPiGClosed_of_isGClosed {A : Set X} (hA : IsGClosed A) : IsPiGClosed A :=
  isPiGClosed_iff.mpr fun U hU hAU ↦ hA U hAU hU.isOpen

/-- Every $g$-closed set is $\alpha g$-closed. -/
theorem isAlphaGClosed_of_isGClosed {A : Set X} (hA : IsGClosed A) : IsAlphaGClosed A :=
  isAlphaGClosed_iff.mpr fun U hU hAU ↦ (alphaClosure_subset_closure A).trans (hA U hAU hU)

/-- Every $\pi g$-closed set is $\pi g\alpha$-closed. -/
theorem IsPiGClosed.isPiGAlphaClosed {A : Set X} (hA : IsPiGClosed A) : IsPiGAlphaClosed A :=
  isPiGAlphaClosed_iff.mpr fun U hU hAU ↦
    (alphaClosure_subset_closure A).trans (isPiGClosed_iff.mp hA U hU hAU)

/-- Every $\alpha$-closed set is $\alpha g$-closed. -/
theorem isAlphaGClosed_of_isAlphaClosed {A : Set X} (hA : IsAlphaClosed A) : IsAlphaGClosed A :=
  isAlphaGClosed_iff.mpr fun _ _ hAU ↦ (isAlphaClosed_iff_alphaClosure_eq.mp hA).symm ▸ hAU

/-- Every $\alpha g$-closed set is $\pi g\alpha$-closed. -/
theorem IsAlphaGClosed.isPiGAlphaClosed {A : Set X} (hA : IsAlphaGClosed A) :
    IsPiGAlphaClosed A :=
  isPiGAlphaClosed_iff.mpr fun U hU hAU ↦ isAlphaGClosed_iff.mp hA U hU.isOpen hAU

/-- Every $\beta$-closed (semi-preclosed) set is $\widehat{D}$-closed. -/
theorem isDHatClosed_of_isBetaClosed {A : Set X} (hA : IsBetaClosed A) : IsDHatClosed A :=
  isDHatClosed_iff.mpr fun _ _ hAU ↦ hA.betaClosure_eq.subset.trans hAU

/-- Every $\alpha$-closed set is $\widehat{D}$-closed. -/
theorem isDHatClosed_of_isAlphaClosed {A : Set X} (hA : IsAlphaClosed A) : IsDHatClosed A :=
  isDHatClosed_of_isBetaClosed (isBetaClosed_of_isAlphaClosed hA)

/-- Every $\widehat{D}$-closed set is $g\widehat{D}$-closed. -/
theorem IsDHatClosed.isGDHatClosed {A : Set X} (hA : IsDHatClosed A) : IsGDHatClosed A :=
  isGDHatClosed_iff.mpr fun _ _ hAU ↦ hA.dHatClosure_eq.symm ▸ hAU

/-- Every $g\widehat{D}$-closed set is $\pi g\widehat{D}$-closed. -/
theorem IsGDHatClosed.isPiGDHatClosed {A : Set X} (hA : IsGDHatClosed A) : IsPiGDHatClosed A :=
  isPiGDHatClosed_iff.mpr fun U hU hAU ↦ isGDHatClosed_iff.mp hA U hU.isOpen hAU

/-- For every subset `A`, `dHatClosure A ⊆ alphaClosure A`. -/
lemma dHatClosure_subset_alphaClosure (A : Set X) : dHatClosure A ⊆ alphaClosure A :=
  dHatClosure_subset_of_isDHatClosed (isDHatClosed_of_isAlphaClosed (isAlphaClosed_alphaClosure A))
    (subset_alphaClosure A)

/-- Every $\alpha g$-closed set is $g\widehat{D}$-closed. -/
theorem IsAlphaGClosed.isGDHatClosed {A : Set X} (hA : IsAlphaGClosed A) : IsGDHatClosed A :=
  isGDHatClosed_iff.mpr fun U hU hAU ↦
    (dHatClosure_subset_alphaClosure A).trans (isAlphaGClosed_iff.mp hA U hU hAU)

/-- Every $\pi g\alpha$-closed set is $\pi g\widehat{D}$-closed. -/
theorem IsPiGAlphaClosed.isPiGDHatClosed {A : Set X} (hA : IsPiGAlphaClosed A) :
    IsPiGDHatClosed A :=
  isPiGDHatClosed_iff.mpr fun U hU hAU ↦
    (dHatClosure_subset_alphaClosure A).trans (isPiGAlphaClosed_iff.mp hA U hU hAU)

/-- Every $\beta$-closed (semi-preclosed) set is $\pi g\widehat{D}$-closed. -/
theorem isPiGDHatClosed_of_isBetaClosed {A : Set X} (hA : IsBetaClosed A) :
    IsPiGDHatClosed A :=
  (isDHatClosed_of_isBetaClosed hA).isGDHatClosed.isPiGDHatClosed

/-- Every $\beta$-open (semi-preopen) set is $\pi g\widehat{D}$-open. -/
theorem isPiGDHatOpen_of_isBetaOpen {A : Set X} (hA : IsBetaOpen A) : IsPiGDHatOpen A :=
  isPiGDHatOpen_iff.mpr (isPiGDHatClosed_of_isBetaClosed (isBetaClosed_compl_iff.mpr hA))

/-- Every closed set is $\pi g\widehat{D}$-closed. -/
theorem isPiGDHatClosed_of_isClosed {A : Set X} (hA : IsClosed A) : IsPiGDHatClosed A :=
  isPiGDHatClosed_of_isBetaClosed hA.isBetaClosed

/-- Every $\alpha$-closed set is $\pi g\widehat{D}$-closed. -/
theorem isPiGDHatClosed_of_isAlphaClosed {A : Set X} (hA : IsAlphaClosed A) :
    IsPiGDHatClosed A :=
  isPiGDHatClosed_of_isBetaClosed (isBetaClosed_of_isAlphaClosed hA)

/-- Every preclosed set is $\pi g\widehat{D}$-closed. -/
theorem isPiGDHatClosed_of_isPreclosed {A : Set X} (hA : IsPreclosed A) : IsPiGDHatClosed A :=
  isPiGDHatClosed_of_isBetaClosed hA.isBetaClosed

/-- Every semi-closed set is $\pi g\widehat{D}$-closed. -/
theorem isPiGDHatClosed_of_isSemiClosed {A : Set X} (hA : IsSemiClosed A) : IsPiGDHatClosed A :=
  isPiGDHatClosed_of_isBetaClosed (isBetaClosed_of_isSemiClosed hA)

/-- Every open set is $\pi g\widehat{D}$-open. -/
theorem isPiGDHatOpen_of_isOpen {A : Set X} (hA : IsOpen A) : IsPiGDHatOpen A :=
  isPiGDHatOpen_of_isBetaOpen hA.isBetaOpen

/-- Every regular open set is both $\pi g\widehat{D}$-open and $\pi g\widehat{D}$-closed. -/
theorem isPiGDHatOpen_and_isPiGDHatClosed_of_isRegularOpen {A : Set X} (hA : IsRegularOpen A) :
    IsPiGDHatOpen A ∧ IsPiGDHatClosed A :=
  ⟨isPiGDHatOpen_of_isOpen hA.isOpen,
    isPiGDHatClosed_of_isSemiClosed (isSemiClosed_of_isRegularOpen hA)⟩

/-- Every regular closed set is both $\pi g\widehat{D}$-open and $\pi g\widehat{D}$-closed. -/
theorem isPiGDHatOpen_and_isPiGDHatClosed_of_isRegularClosed {A : Set X}
    (hA : IsRegularClosed A) : IsPiGDHatOpen A ∧ IsPiGDHatClosed A :=
  ⟨isPiGDHatOpen_of_isBetaOpen (isBetaOpen_of_isSemiOpen (isSemiOpen_of_isRegularClosed hA)),
    isPiGDHatClosed_of_isClosed hA.isClosed⟩

/-- Every regular closed set is $\pi g\widehat{D}$-open. -/
theorem isPiGDHatOpen_of_isRegularClosed {A : Set X} (hA : IsRegularClosed A) :
    IsPiGDHatOpen A :=
  (isPiGDHatOpen_and_isPiGDHatClosed_of_isRegularClosed hA).1

/-- Every regular closed set is $\pi g\widehat{D}$-closed. -/
theorem isPiGDHatClosed_of_isRegularClosed {A : Set X} (hA : IsRegularClosed A) :
    IsPiGDHatClosed A :=
  (isPiGDHatOpen_and_isPiGDHatClosed_of_isRegularClosed hA).2

/-- Every $w$-closed set is preclosed. -/
theorem isPreclosed_of_isWClosed {A : Set X} (hA : IsWClosed A) : IsPreclosed A := by
  rw [isPreclosed_iff_closure_interior_subset]
  let U : Set X := A ∪ (closure (interior A))ᶜ
  have hU_semi : U ⊆ closure (interior U) := by
    have hcov : interior A ∪ (closure (interior A))ᶜ ⊆ interior U :=
      interior_maximal (union_subset (interior_subset.trans subset_union_left)
        subset_union_right) (isOpen_interior.union isClosed_closure.isOpen_compl)
    have hcl : closure (interior A ∪ (closure (interior A))ᶜ) = univ := by
      rw [closure_union]
      exact eq_univ_of_forall fun x ↦
        (em (x ∈ closure (interior A))).imp_right fun hx ↦ subset_closure hx
    exact (subset_univ U).trans (hcl ▸ closure_mono hcov)
  intro x hx
  rcases hA U subset_union_left hU_semi (closure_mono interior_subset hx) with hxA | hxn
  · exact hxA
  · exact False.elim (hxn hx)

/-- Every $w$-closed set is $\pi g\widehat{D}$-closed. -/
theorem isPiGDHatClosed_of_isWClosed {A : Set X} (hA : IsWClosed A) : IsPiGDHatClosed A :=
  isPiGDHatClosed_of_isPreclosed (isPreclosed_of_isWClosed hA)

/-- Every $\alpha$-closed set is $g\alpha$-closed. -/
theorem isGAlphaClosed_of_isAlphaClosed {A : Set X} (hA : IsAlphaClosed A) : IsGAlphaClosed A :=
  isGAlphaClosed_iff.mpr fun _ _ hAU ↦ (isAlphaClosed_iff_alphaClosure_eq.mp hA).symm ▸ hAU

/-- Every $g\alpha$-closed set is $\alpha g$-closed. -/
theorem IsGAlphaClosed.isAlphaGClosed {A : Set X} (hA : IsGAlphaClosed A) : IsAlphaGClosed A :=
  isAlphaGClosed_iff.mpr fun U hU hAU ↦ isGAlphaClosed_iff.mp hA U hU.isAlphaOpen hAU

/-- Every $g\alpha$-closed set is $\pi g\alpha$-closed. -/
theorem IsGAlphaClosed.isPiGAlphaClosed {A : Set X} (hA : IsGAlphaClosed A) :
    IsPiGAlphaClosed A :=
  hA.isAlphaGClosed.isPiGAlphaClosed

end Implications

end Papers.arxiv_2506_08431
